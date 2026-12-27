import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s24048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214255640) (lf 90117) (lf 90117)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 120960574963860) (lf 909835981749305414) (lf 120960574963860) (lf 120960574963860)) (lf 3326217)) (node (node (lf 112160656171146) (lf 8855392004271011168284) (lf 112160656171146) (lf 112160656171146)) (node (lf 16711622839) (lf 765686708812726280) (lf 16711622839) (lf 16711622839)) (lf 1117012018962530504) (lf 3350935)) (node (node (lf 30238650327059) (lf 954875276826345516) (lf 30238650327059) (lf 30238650327059)) (node (lf 14161633475) (lf 909828289194442764) (lf 14161633475) (lf 14161633475)) (lf 17248821471) (lf 3408249)) (node (node (lf 14966579351) (lf 8265096213702441074752) (lf 14966579351) (lf 14966579351)) (node (lf 59928820162573) (lf 101166210383910) (lf 59928820162573) (lf 59928820162573)) (lf 679987) (lf 963870384875814966))) (node (node (node (lf 1597587) (lf 13690830872) (lf 1597587) (lf 1597587)) (node (lf 91882494582086001678942224) (lf 792710508485935116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 135804250415255) (lf 3326229)) (node (node (lf 1433735) (lf 918834384642424872) (lf 1433735) (lf 1433735)) (node (lf 102816283967642) (lf 7969849198544423469064) (lf 102816283967642) (lf 102816283967642)) (lf 990912328639266970) (lf 3293511)) (node (node (lf 48929945329673) (lf 8855301946572114755638) (lf 48929945329673) (lf 48929945329673)) (node (lf 113812943986883) (lf 891794094777991188) (lf 113812943986883) (lf 113812943986883)) (lf 135805189808295) (lf 9060024331)) (node (node (lf 3422871587) (lf 7896161336625625464904) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 8191327237512327004198) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 900805692213231644) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 6272523563778688778248) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3490077)) (node (node (lf 1187977) (lf 1080976068271767592) (lf 1187977) (lf 1187977)) (node (lf 106115691405487) (lf 8781623031379431981064) (lf 106115691405487) (lf 106115691405487)) (lf 14832853149) (lf 3424597)) (node (node (lf 8043492070650799079562) (lf 9150566945342316298294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 855785094336987158) (lf 40136939708425) (lf 40136939708425)) (lf 15973564586) (lf 819740903148535836)) (node (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 972874282441408560) (lf 62128917192781) (lf 62128917192781)) (lf 1007707) (lf 14630871130))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 135802505339063) (lf 828744803935240200) (lf 135802505339063) (lf 135802505339063)) (lf 66526426767385) (lf 3391789)) (node (node (lf 7748434236364146507923) (lf 12214255660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 6493929530858903093260) (lf 106115691389105) (lf 106115691389105)) (lf 123710025195727) (lf 3514795)) (node (node (lf 990878240020267148) (lf 112162668904506) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175256455500754599946) (lf 828753601236353050) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1080995317645164718) (lf 109960491499564)) (node (node (lf 11068532865973856059404) (lf 119860995244116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134467) (lf 972886383511928902) (lf 14430134467) (lf 14430134467)) (lf 1157561459784024256) (lf 109955994943512)))) (node (node (node (node (lf 155659) (lf 1080969471201902616) (lf 155659) (lf 155659)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 8191327255104513048646) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 647199) (lf 119857237147676) (lf 647199) (lf 647199)) (node (lf 1531963) (lf 7305703361494888349704) (lf 1531963) (lf 1531963)) (lf 52232909840411) (lf 3473729)) (node (node (lf 84023517546404981246148614) (lf 1008922871206674476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 46734412161093) (lf 972854491232206860) (lf 46734412161093) (lf 46734412161093)) (lf 6913024035) (lf 3506553)) (node (node (lf 15101075615) (lf 119859653066816) (lf 15101075615) (lf 15101075615)) (node (lf 100344827939109294114897932) (lf 972878685722574886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1728691) (lf 1080963975187660854))) (node (node (node (lf 4630585349) (lf 14227767320) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607889) (lf 792714906532446228) (lf 132504104607889) (lf 132504104607889)) (lf 135804653068439) (lf 3277079)) (node (node (lf 1695919) (lf 918839882200645672) (lf 1695919) (lf 1695919)) (node (lf 4362575917) (lf 74772159954952) (lf 4362575917) (lf 4362575917)) (lf 6241869909) (lf 3244363)) (node (node (lf 50031738724379) (lf 7822320307239519846454) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023060679) (lf 909808493958610964) (lf 127008023060679) (lf 127008023060679)) (lf 1892553) (lf 9060024344)) (node (node (lf 56627600613411) (lf 8265105225299742343240) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 972878685991010346) (lf 7449731143) (lf 7449731143)) (lf 1117028512710705334) (lf 13422911560))) (node (node (node (lf 22541666230281) (lf 1008892084880736284) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515669) (lf 7305541231908302716936) (lf 1515669) (lf 1515669)) (lf 66526426882121) (lf 3260711)) (node (node (lf 1543675923) (lf 981901273039798312) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (lf 14832804045) (lf 3424599)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 999900282413105174) (lf 48933703852101) (lf 48933703852101)) (lf 1639371844329504812) (lf 100064618266664)) (node (node (lf 162730942472200) (lf 8043744298613848326220) (lf 162730942472200) (lf 162730942472200)) (node (lf 101553901283135817486237712) (lf 972874282441506864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1007677) (lf 1080990363466727526))) (node (node (node (lf 1269899) (lf 9150449837458353291292) (lf 1269899) (lf 1269899)) (node (lf 105015642841239) (lf 7969669054559328321544) (lf 105015642841239) (lf 105015642841239)) (lf 119311441764553) (lf 3178801)) (node (node (lf 46731190542357) (lf 12482723884) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526449) (lf 675616915288408076) (lf 12953526449) (lf 12953526449)) (lf 1008928926708973726) (lf 3211631)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (node (lf 14698520779) (lf 7969786158045244817434) (lf 14698520779) (lf 14698520779)) (lf 1657386792662171696) (lf 117656804573228)) (node (node (lf 3288719399) (lf 9150666041026793046100) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 118759604551760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3318163) (lf 105557411594264)))) (node (node (node (node (lf 548883) (lf 954873077803057176) (lf 548883) (lf 548883)) (node (lf 26941189365801) (lf 131956831289446) (lf 26941189365801) (lf 26941189365801)) (lf 103367511432038939215151126) (lf 3244303)) (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (node (lf 94905178115550791936065562) (lf 101164197117960) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610379350219) (lf 3178821)) (node (node (lf 819742003734659206) (lf 14630469676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953868503918762827780) (lf 6494001592850987663380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 13208400242012121219110) (lf 3375485)) (node (node (lf 15101075601) (lf 131954281152576) (lf 15101075601) (lf 15101075601)) (node (lf 120960038027404) (lf 891803990382641190) (lf 120960038027404) (lf 120960038027404)) (lf 2023543) (lf 900822189384204346))) (node (node (node (lf 1105927) (lf 1117015860944044056) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880016) (lf 101166881923120) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 9076798002144061571222) (lf 3162395)) (node (node (lf 3288473613) (lf 954873077803057192) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 891787498379329544) (lf 35738356244535) (lf 35738356244535)) (lf 6510321741) (lf 3490125)) (node (node (lf 85232590957989897410068490) (lf 109963377180726) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7896134315035445444742) (lf 7010456384819777716246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974473) (lf 116557292929048)) (node (node (lf 88858040197222780681601030) (lf 8265123239698251857992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 909828291610361904) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583256) (lf 1117009264881107028))) (node (node (node (lf 79791760605864921497911300) (lf 918820090991181852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437260579116744491030) (lf 6493920521460625080328) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 66526963769429) (lf 3408169)) (node (node (lf 10403094675) (lf 1117012562409111592) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 666609715228344332) (lf 864796144299262110) (lf 864796144299262110)) (lf 1826911) (lf 3440987)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (node (lf 14564270279) (lf 909809593067536406) (lf 14564270279) (lf 14564270279)) (lf 1648379043718479918) (lf 123154362794024)) (node (node (lf 102266259726474) (lf 123158993305676) (lf 102266259726474) (lf 102266259726474)) (node (lf 6107603027) (lf 104465953325118) (lf 6107603027) (lf 6107603027)) (lf 2105565) (lf 16107044875))) (node (node (node (lf 42334217805837) (lf 8043681221830785957916) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 7969687068957837836296) (lf 135801968320663) (lf 135801968320663)) (lf 136903762043081) (lf 3359031)) (node (node (lf 10182981044251920580612) (lf 1080969471201902636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 747674509326467084) (lf 1597507) (lf 1597507)) (lf 1843297) (lf 3342703)) (node (node (lf 1302683) (lf 7822320312737077985344) (lf 1302683) (lf 1302683)) (node (lf 8043708269824413548682) (lf 972878684917268506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 141303419363505) (lf 131948911886347)) (node (node (lf 4228243499) (lf 9150593984532266614870) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 1071978769453793374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795) (lf 123151745122328)))) (node (node (node (node (lf 1204359) (lf 1080973869248479256) (lf 1204359) (lf 1204359)) (node (lf 26941055115281) (lf 666609718919331852) (lf 26941055115281) (lf 26941055115281)) (lf 135804653084887) (lf 3178773)) (node (node (lf 1302667) (lf 112155286667304) (lf 1302667) (lf 1302667)) (node (lf 102816351084699) (lf 999900281473581064) (lf 102816351084699) (lf 102816351084699)) (lf 120410684874907) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 1117024657037197356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98530627489893313900199942) (lf 855785094202769428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781959) (lf 3473789)) (node (node (lf 1008911880251736208) (lf 8043699260418551283784) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5436465227) (lf 7969885243834116915238) (lf 5436465227) (lf 5436465227)) (lf 7986798647) (lf 12886007872))) (node (node (node (lf 581639) (lf 16643981336) (lf 581639) (lf 581639)) (node (lf 1499315) (lf 122058139672670) (lf 1499315) (lf 1499315)) (lf 1777753) (lf 3293467)) (node (node (lf 5436219409) (lf 1080973869248479272) (lf 5436219409) (lf 5436219409)) (node (lf 96111964126363120197550110) (lf 7969903241739952013320) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6241755165) (lf 3293521)) (node (node (lf 120409073885339) (lf 9150539923744552026166) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466157489704943750) (lf 8191102048734865047574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040681643) (lf 131950455947288)) (node (node (lf 100067236438150) (lf 8855473093253559795784) (lf 100067236438150) (lf 100067236438150)) (node (lf 53331750412361) (lf 1071957878195994672) (lf 53331750412361) (lf 53331750412361)) (lf 17249018041) (lf 14362402902))) (node (node (node (lf 109960827576454) (lf 10469343260) (lf 109960827576454) (lf 109960827576454)) (node (lf 101717107957927) (lf 7305577260705321746440) (lf 101717107957927) (lf 101717107957927)) (lf 66526426865689) (lf 3162411)) (node (node (lf 12013723795) (lf 15435874344) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047702576) (lf 7969660049559096819724) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 105784551419033653416149022) (lf 3342687)) (node (node (lf 121506572230805) (lf 105565599039546) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760746303624) (lf 909809593470238742) (lf 118760746303624) (lf 118760746303624)) (lf 16175194319) (lf 327691)) (node (node (lf 11068316686594672508940) (lf 136353133035596) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698586323) (lf 111063023042628) (lf 14698586323) (lf 14698586323)) (lf 17249018049) (lf 900805692213133336))) (node (node (node (lf 112710479126669) (lf 7822338307344378200092) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076626847213796245654) (lf 747672310303211528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136904298930377) (lf 3391803)) (node (node (lf 116558702747794) (lf 954873077803057196) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033746499) (lf 7453277316283856453644) (lf 5033746499) (lf 5033746499)) (lf 1585320401323098192) (lf 3482023)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 828755801064947750) (lf 42336231399437) (lf 42336231399437)) (lf 974931) (lf 360459)) (node (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 8191327250706466537534) (lf 121510599237781) (lf 121510599237781)) (lf 3211529) (lf 918834384642424856))))) (node (node (node (node (node (lf 155653) (lf 900822184887795736) (lf 155653) (lf 155653)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 120960776315028) (lf 8191264204709729747014) (lf 120960776315028) (lf 120960776315028)) (lf 3178765)) (node (node (lf 253969) (lf 116558702215196) (lf 253969) (lf 253969)) (node (lf 136902151184567) (lf 7969759126551875895304) (lf 136902151184567) (lf 136902151184567)) (lf 1117015867454570696) (lf 3375425)) (node (node (lf 47832447049751) (lf 1117004865827602476) (lf 47832447049751) (lf 47832447049751)) (node (lf 115462278529219) (lf 101164465651724) (lf 115462278529219) (lf 115462278529219)) (lf 15101305049) (lf 3424633)) (node (node (lf 14966841503) (lf 9150539929242110165056) (lf 14966841503) (lf 14966841503)) (node (lf 59928551661581) (lf 891813892429758502) (lf 59928551661581) (lf 59928551661581)) (lf 111830139851395718072385586) (lf 981884783385329718))) (node (node (node (lf 106662426919046) (lf 963886874261880856) (lf 106662426919046) (lf 106662426919046)) (node (lf 91882494649641645491191824) (lf 855760903269236748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122609976631495) (lf 3162391)) (node (node (lf 1695879) (lf 12214255656) (lf 1695879) (lf 1695879)) (node (lf 4362575931) (lf 8191210127429340741640) (lf 4362575931) (lf 4362575931)) (lf 999919527894007962) (lf 3342663)) (node (node (lf 1261056275853262868) (lf 9150449851752004452406) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 118210990497987) (lf 909808493555908628) (lf 118210990497987) (lf 118210990497987)) (lf 1108016365720617126) (lf 100064618266635)) (node (node (lf 6644097059) (lf 8265096218100487585864) (lf 6644097059) (lf 6644097059)) (node (lf 6375989323) (lf 828759099868315690) (lf 6375989323) (lf 6375989323)) (lf 16577781975) (lf 1035937874518523976))) (node (node (node (lf 1122313) (lf 918820090991149084) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 6493884492663606050824) (lf 12550824083) (lf 12550824083)) (lf 53332287348809) (lf 3391779)) (node (node (lf 11879456905) (lf 1117004865827602472) (lf 11879456905) (lf 11879456905)) (node (lf 106115691405471) (lf 5534689831825006821388) (lf 106115691405471) (lf 106115691405471)) (lf 15101305045) (lf 3473749)) (node (node (lf 8043618172539944263818) (lf 119858981978166) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 48933703852103) (lf 891813891356016662) (lf 48933703852103) (lf 48933703852103)) (lf 7584194637) (lf 1116978478555529244)) (node (node (lf 162730942472230) (lf 8265096220299510841420) (lf 162730942472230) (lf 162730942472230)) (node (lf 53331750395921) (lf 891809488611885104) (lf 53331750395921) (lf 53331750395921)) (lf 1007675) (lf 1035951068658057312))) (node (node (node (lf 352267) (lf 7379562406379015110684) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 675614715459846152) (lf 101717107859607) (lf 101717107859607)) (lf 103971162662587912732344344) (lf 3440941)) (node (node (lf 1220629) (lf 918836583665713196) (lf 1220629) (lf 1220629)) (node (lf 12953575609) (lf 828744804203675660) (lf 12953575609) (lf 12953575609)) (lf 123710025162959) (lf 3457383)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 7969741122048971030554) (lf 13893214411) (lf 13893214411)) (lf 1974385) (lf 112155286667275)) (node (node (lf 11068532865974057410572) (lf 9150593983432754987092) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14430134419) (lf 999907981276201030) (lf 14430134419) (lf 14430134419)) (lf 3162371) (lf 117653515862040)))) (node (node (node (node (lf 286731) (lf 1116998268757737496) (lf 286731) (lf 286731)) (node (lf 16040452263) (lf 9150666047623862812768) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 999910174259544138) (lf 48934106488855) (lf 48934106488855)) (lf 3326221)) (node (node (lf 647215) (lf 9150593952646429409308) (lf 647215) (lf 647215)) (node (lf 34638576050203) (lf 792708306576998408) (lf 34638576050203) (lf 34638576050203)) (lf 104576584825608357357961290) (lf 3506497)) (node (node (lf 84023517546408279848181766) (lf 1117009263874179116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734143692805) (lf 6493929535256949604372) (lf 46734143692805) (lf 46734143692805)) (lf 1892455) (lf 3539321)) (node (node (lf 12953297041) (lf 9150593972437638709312) (lf 12953297041) (lf 12953297041)) (node (lf 121509793849485) (lf 999900283486847014) (lf 121509793849485) (lf 121509793849485)) (lf 16510501042) (lf 1116992772206690358))) (node (node (node (lf 1409392645) (lf 1008923970718318616) (lf 1409392645) (lf 1409392645)) (node (lf 105564995960976) (lf 792724802137096230) (lf 105564995960976) (lf 105564995960976)) (lf 135804116066455) (lf 3293463)) (node (node (lf 7600842271574581133446) (lf 1116998268757737512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575901) (lf 972852292208853000) (lf 4362575901) (lf 4362575901)) (lf 6241869901) (lf 3342667)) (node (node (lf 50031738740763) (lf 7896107283534492270646) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393151171) (lf 972858889278717972) (lf 118211393151171) (lf 118211393151171)) (lf 16712081639) (lf 100064618266648)) (node (node (lf 30239724216359) (lf 8855401035659521736776) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 8191327239711350259754) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 13691314252))) (node (node (node (lf 40134926082057) (lf 1116978477548240924) (lf 40134926082057) (lf 40134926082057)) (node (lf 12349489300) (lf 7453115184498247565320) (lf 12349489300) (lf 12349489300)) (lf 48934106505241) (lf 3309863)) (node (node (lf 1812111379) (lf 1117009263874179112) (lf 1812111379) (lf 1812111379)) (node (lf 7084410014100092207262) (lf 6493920523659648335884) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14832803997) (lf 3277145)) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 1071957876451164182) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 109960223064104)) (node (node (lf 1400875) (lf 9150548943038434689100) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 8191327243009885143088) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 893021) (lf 15436144742))) (node (node (node (lf 1400971) (lf 105563585773596) (lf 1400971) (lf 1400971)) (node (lf 105015642742935) (lf 8191029983444245594120) (lf 105015642742935) (lf 105015642742935)) (lf 136903762043093) (lf 3211569)) (node (node (lf 46730922074117) (lf 900825483422728236) (lf 46730922074117) (lf 46730922074117)) (node (lf 17248559289) (lf 6272586616372495335436) (lf 17248559289) (lf 17248559289)) (lf 1008928926708908190) (lf 3244399)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (node (lf 13893198019) (lf 8191147086930162090010) (lf 13893198019) (lf 13893198019)) (lf 1657386792527724592) (lf 119852807585803)) (node (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 122058139484240) (lf 1744981) (lf 1744981)) (lf 3350935) (lf 109955994976280)))) (node (node (node (node (lf 548899) (lf 963880277192015896) (lf 548899) (lf 548899)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (lf 119311441748167) (lf 3260687)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 105015911276715) (lf 891813890416492552) (lf 105015911276715) (lf 105015911276715)) (lf 122610379350171) (lf 3195205)) (node (node (lf 963857191810515078) (lf 1117015860944044076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1630279) (lf 828753600833699860) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3391869)) (node (node (lf 105563720745104) (lf 136352327729216) (lf 105563720745104) (lf 105563720745104)) (node (lf 120960038027404) (lf 91264834371622) (lf 120960038027404) (lf 120960038027404)) (lf 8121147495) (lf 918836587893719098))) (node (node (node (lf 73735) (lf 15033171992) (lf 73735) (lf 73735)) (node (lf 131954281685136) (lf 855780694075883568) (lf 131954281685136) (lf 131954281685136)) (lf 9076770979996205891734) (lf 3195163)) (node (node (lf 5435957261) (lf 963880277192015912) (lf 5435957261) (lf 5435957261)) (node (lf 35738356211759) (lf 7969885227341442498568) (lf 35738356211759) (lf 35738356211759)) (lf 6510321693) (lf 3178833)) (node (node (lf 102815008792731) (lf 7822338321638029361206) (lf 102815008792731) (lf 102815008792731)) (node (lf 8486430125394151096454) (lf 8191048005539336503318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2040009) (lf 117656804573208)) (node (node (lf 88859811084653856798556166) (lf 119860189937736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 101166881570864) (lf 14966972615) (lf 14966972615)) (lf 206716307144792) (lf 14228185172))) (node (node (node (lf 79791760605869320014209030) (lf 954848888547016732) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437512784544503578662) (lf 828743704423596040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332287332377) (lf 3424553)) (node (node (lf 12013707411) (lf 14630469672) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 7305577262904345001996) (lf 864796144030826654) (lf 864796144030826654)) (lf 53332690034775) (lf 3162463)) (node (node (lf 10537361549) (lf 7379562422871689527354) (lf 10537361549) (lf 10537361549)) (node (lf 119310502125705) (lf 82468741349398) (lf 119310502125705) (lf 119310502125705)) (lf 13503521126143398363182) (lf 131950455947304)) (node (node (lf 26941055131661) (lf 126457528238156) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 972881985465417790) (lf 5704933443) (lf 5704933443)) (lf 2097372) (lf 16644104312))) (node (node (node (lf 80999653353768227677749252) (lf 8265042150715703230492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010591510958326464662) (lf 828753600028393480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622493385) (lf 3408183)) (node (node (lf 10537312403) (lf 1116998268757737516) (lf 10537312403) (lf 10537312403)) (node (lf 4765294659) (lf 7969741114352389636108) (lf 4765294659) (lf 4765294659)) (lf 53332690018385) (lf 3408241)) (node (node (lf 1302679) (lf 8265042170506912530496) (lf 1302679) (lf 1302679)) (node (lf 1679437) (lf 999900282681540634) (lf 1679437) (lf 1679437)) (lf 17248952497) (lf 136348502523948)) (node (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 972881979022803006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567) (lf 131948911886360)))) (node (node (node (node (lf 1597575) (lf 1117002666804314136) (lf 1597575) (lf 1597575)) (node (lf 62125695672361) (lf 693631316683603980) (lf 62125695672361) (lf 62125695672361)) (lf 122610110881943) (lf 3195157)) (node (node (lf 1433739) (lf 131948911886376) (lf 1433739) (lf 1433739)) (node (lf 104466155454634) (lf 855758700554993672) (lf 104466155454634) (lf 104466155454634)) (lf 999920078253867210) (lf 3211591)) (node (node (lf 13745439023113) (lf 16107044908) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217785703672605851654) (lf 101165002522644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 3506557)) (node (node (lf 123158188507280) (lf 8265060189303468556360) (lf 123158188507280) (lf 123158188507280)) (node (lf 5436465223) (lf 8191246172719034187814) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 12885426187))) (node (node (node (lf 1122439) (lf 85764860084252) (lf 1122439) (lf 1122439)) (node (lf 1532083) (lf 118755510911056) (lf 1532083) (lf 1532083)) (lf 53332287348821) (lf 3326235)) (node (node (lf 9731940489) (lf 1117002666804314152) (lf 9731940489) (lf 9731940489)) (node (lf 11732417495893935505438) (lf 972852292208951304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305051) (lf 3342673)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 828759098526138390) (lf 1646665) (lf 1646665)) (lf 1949898) (lf 136348502523928)) (node (node (lf 126455515504774) (lf 126457259802696) (lf 126455515504774) (lf 126455515504774)) (node (lf 62127843434569) (lf 7969849220534656024624) (lf 62127843434569) (lf 62127843434569)) (lf 141303956054201) (lf 14362001419))) (node (node (node (lf 13422895238) (lf 7527091322972686172188) (lf 13422895238) (lf 13422895238)) (node (lf 101717107957911) (lf 666607517010395144) (lf 101717107957911) (lf 101717107957911)) (lf 66526963769417) (lf 3195179)) (node (node (lf 14161207443) (lf 1117024657037197352) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028284) (lf 8191020978444014092300) (lf 175926223028284) (lf 175926223028284)) (lf 12913153249393488019486) (lf 3408225)) (node (node (lf 10537312397) (lf 7527172404258653405242) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 972859988790345750) (lf 1663051) (lf 1663051)) (lf 16175194287) (lf 1138728)) (node (node (lf 11068532865974057410602) (lf 8265105231896812109908) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14295916739) (lf 12348686404) (lf 14295916739) (lf 14295916739)) (lf 17248952545) (lf 10469212184))) (node (node (node (lf 85771571798154) (lf 8265060165114212745244) (lf 85771571798154) (lf 85771571798154)) (node (lf 9076653869361651826838) (lf 7969741112153366380552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9150593986187843240136) (lf 3162431)) (node (node (lf 30238650343447) (lf 1008916274136809516) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570617411) (lf 792710505600253964) (lf 5570617411) (lf 5570617411)) (lf 123710025212121) (lf 3359091)) (node (node (lf 12819095707) (lf 8855355995265201438784) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140421) (lf 7969759143044550311974) (lf 51132727140421) (lf 51132727140421)) (lf 974899) (lf 900819990092513334)) (node (node (lf 11879702699) (lf 9150593986731289870426) (lf 11879702699) (lf 11879702699)) (node (lf 120960776315090) (lf 108857020432452) (lf 120960776315090) (lf 120960776315090)) (lf 3227913) (lf 954863182198259736))))) (node (node (node (node (node (lf 286725) (lf 1008908577555300376) (lf 286725) (lf 286725)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 972886377069412422) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (node (lf 16711688377) (lf 828759097586614280) (lf 16711688377) (lf 16711688377)) (lf 1117015867454554312) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 13690830892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 42336097181763) (lf 972878683977744396) (lf 42336097181763) (lf 42336097181763)) (lf 17248821465) (lf 3449251)) (node (node (lf 12953313437) (lf 116561118134336) (lf 12953313437) (lf 12953313437)) (node (lf 100344827939109294114947140) (lf 909828290939273254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023635) (lf 1008906381149601846))) (node (node (node (lf 872488965) (lf 1008922871206674456) (lf 872488965) (lf 872488965)) (node (lf 91882494649641645491159056) (lf 891789700288266252) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 118211661586583) (lf 3211543)) (node (node (lf 1433759) (lf 12482723880) (lf 1433759) (lf 1433759)) (node (lf 4094124077) (lf 891787497708224520) (lf 4094124077) (lf 4094124077)) (lf 1810525) (lf 3162443)) (node (node (lf 1261056275853246472) (lf 105565330604086) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 127007083520195) (lf 81369229721620) (lf 127007083520195) (lf 127007083520195)) (lf 1974503) (lf 117656804573195)) (node (node (lf 10699552943005631823907) (lf 9150539933640156676168) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 7449731147) (lf 7969786166841337839658) (lf 7449731147) (lf 7449731147)) (lf 16577781943) (lf 1117002667811340360))) (node (node (node (lf 22541129293829) (lf 954848888546983964) (lf 22541129293829) (lf 22541129293829)) (node (lf 1515699) (lf 7010393326728413020168) (lf 1515699) (lf 1515699)) (lf 66526963769431) (lf 3162407)) (node (node (lf 1450129) (lf 13690830888) (lf 1450129) (lf 1450129)) (node (lf 106115691372719) (lf 5682263784414951669772) (lf 106115691372719) (lf 106115691372719)) (lf 15101305037) (lf 3490133)) (node (node (lf 8043618171440365453450) (lf 8486511180285328752694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 101165136740374) (lf 44535120453641) (lf 44535120453641)) (lf 7584194605) (lf 10470088732)) (node (node (lf 162730472685576) (lf 9150539935839179931724) (lf 162730472685576) (lf 162730472685576)) (node (lf 62128917192777) (lf 7969885249331675054128) (lf 62128917192777) (lf 62128917192777)) (lf 1007725) (lf 1080987064931844192))) (node (node (node (lf 614411) (lf 7822284264148849655836) (lf 614411) (lf 614411)) (node (lf 135802102669463) (lf 7305586267904576503816) (lf 135802102669463) (lf 135802102669463)) (lf 103972048137830297584074776) (lf 3457325)) (node (node (lf 46730922074131) (lf 1080966172666970156) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953575601) (lf 675616914483101708) (lf 12953575601) (lf 12953575601)) (lf 1008928926708973774) (lf 3178861)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 828759098794573850) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849) (lf 116557292929068)) (node (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 111063023091786) (lf 14698569923) (lf 14698569923)) (lf 3187075) (lf 131948911853592)))) (node (node (node (node (lf 548875) (lf 12885426200) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 999917870841004112) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 123155772080156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94905178124558541550665770) (lf 7969786148149640167432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 104576584825608357357961242) (lf 3522881)) (node (node (lf 84023517546408279781031942) (lf 14227767340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926090784102505085681668) (lf 828744804740546580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 65428391780423) (lf 3187075)) (node (node (lf 15100780689) (lf 123158187999296) (lf 15100780689) (lf 15100780689)) (node (lf 14765629642) (lf 1071957877524906022) (lf 14765629642) (lf 14765629642)) (lf 991349) (lf 12214919222))) (node (node (node (lf 4630618117) (lf 1117010363385823256) (lf 4630618117) (lf 4630618117)) (node (lf 131954281685166) (lf 91267720151078) (lf 131954281685166) (lf 131954281685166)) (lf 9076798002144061571270) (lf 3326231)) (node (node (lf 1187857) (lf 12885426216) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 999873890375729160) (lf 4094009373) (lf 4094009373)) (lf 6241869853) (lf 3391821)) (node (node (lf 85231410240267290920763402) (lf 8855337975369133785142) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 8191327227616722354196) (lf 127008023044291) (lf 127008023044291)) (lf 16711999689) (lf 109960223064088)) (node (node (lf 56628540153895) (lf 9150548940839411433544) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 855785096081817648) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583256) (lf 963886877550231636))) (node (node (node (lf 79790579942186610048679940) (lf 10469310492) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1499191) (lf 630578719991365640) (lf 1499191) (lf 1499191)) (lf 66526426882073) (lf 3326247)) (node (node (lf 1812127763) (lf 14227767336) (lf 1812127763) (lf 1812127763)) (node (lf 864796144299327662) (lf 828743704692031500) (lf 864796144299327662) (lf 864796144299327662)) (lf 14832738461) (lf 3359067)) (node (node (lf 10478164998020038606868) (lf 9150666024534118629430) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166948361) (lf 8191210135125922136086) (lf 48933166948361) (lf 48933166948361)) (lf 62129856897071) (lf 116553870016523)) (node (node (lf 10994520702000933650442) (lf 119860458373196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 104465953226814) (lf 1728595) (lf 1728595)) (lf 761917) (lf 15435874315))) (node (node (node (lf 1663115) (lf 7527172387765978988572) (lf 1663115) (lf 1663115)) (node (lf 135802505322663) (lf 828747002958528520) (lf 135802505322663) (lf 135802505322663)) (lf 123709622509769) (lf 3244337)) (node (node (lf 10182728842672787832836) (lf 918839882200645676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17248559281) (lf 6494001588452941152268) (lf 17248559281) (lf 17248559281)) (lf 1008928926440472734) (lf 3285391)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 909828290133966874) (lf 14698537163) (lf 14698537163)) (lf 17248952559) (lf 123151745122315)) (node (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 999917876880851032) (lf 51133264076821) (lf 51133264076821)) (lf 3449251) (lf 116553870049304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894675969933336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 119311441748119) (lf 3293455)) (node (node (lf 1433745) (lf 102258474057768) (lf 1433745) (lf 1433745)) (node (lf 105015911276699) (lf 101164197216264) (lf 105015911276699) (lf 105015911276699)) (lf 122610245066907) (lf 3227973)) (node (node (lf 963870385950048390) (lf 15033172012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687899719) (lf 7969741118750436147220) (lf 56630687899719) (lf 56630687899719)) (lf 16040911047) (lf 3416479)) (node (node (lf 123155906789520) (lf 7822338331533634011208) (lf 123155906789520) (lf 123155906789520)) (node (lf 14765629580) (lf 972868784883269670) (lf 14765629580) (lf 14765629580)) (lf 8121147479) (lf 12483354682))) (node (node (node (lf 188423) (lf 15435874328) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 972874284790382640) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061472918) (lf 3244315)) (node (node (lf 3288473609) (lf 981894675969933352) (lf 3288473609) (lf 3288473609)) (node (lf 35738356211743) (lf 8191246156226359771144) (lf 35738356211743) (lf 35738356211743)) (lf 6241820749) (lf 3211601)) (node (node (lf 102814874558611) (lf 7896161326730020814902) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486466154191170060422) (lf 828753600967917590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712081609) (lf 123154362794008)) (node (node (lf 88859811120685952419553286) (lf 9150593976835685220424) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714439) (lf 972878686393663536) (lf 16040714439) (lf 16040714439)) (lf 16712130777) (lf 1008923973335646294))) (node (node (node (lf 9664798854) (lf 1080949679992438812) (lf 9664798854) (lf 9664798854)) (node (lf 11437512784544503578646) (lf 7010429355525432049672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66526426865737) (lf 3457321)) (node (node (lf 14161191059) (lf 1117015860944044072) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 7453151215494289850380) (lf 860289795624386718) (lf 860289795624386718)) (lf 53332690001951) (lf 3277151)) (node (node (lf 14832345243) (lf 7527136375461634375738) (lf 14832345243) (lf 14832345243)) (node (lf 13490512009) (lf 972859988790247446) (lf 13490512009) (lf 13490512009)) (lf 1648378493358686254) (lf 327687)) (node (node (lf 59926672416811) (lf 9150666036628746534988) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 999903583229689918) (lf 6107619411) (lf 6107619411)) (lf 17249018097) (lf 16643981323))) (node (node (node (lf 81000833945388945089052676) (lf 9150485866255372320796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 747672309497905160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136904298930389) (lf 3522871)) (node (node (lf 14295408787) (lf 12885426220) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 828755799320117260) (lf 5033730115) (lf 5033730115)) (lf 12986944728738600517712) (lf 3441009)) (node (node (lf 1564831) (lf 8486403099391829803072) (lf 1564831) (lf 1564831)) (node (lf 44535388921925) (lf 8191210137324945391642) (lf 44535388921925) (lf 44535388921925)) (lf 140753663541424) (lf 360455)) (node (node (lf 4228243495) (lf 9150666042126304673878) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 7969885257028256448574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3383707) (lf 136347495268376)))) (node (node (node (node (lf 1204363) (lf 13422362648) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 747674512212148236) (lf 62126769446957) (lf 62126769446957)) (lf 135804250415303) (lf 3227925)) (node (node (lf 1695883) (lf 136347495268392) (lf 1695883) (lf 1695883)) (node (lf 104466155454618) (lf 7305766411889671651336) (lf 104466155454618) (lf 104466155454618)) (lf 999920078253867162) (lf 3227975)) (node (node (lf 48929945346069) (lf 16643981356) (lf 48929945346069) (lf 48929945346069)) (node (lf 98531217821735768226848774) (lf 972878684514615316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 135805726941383) (lf 3539325)) (node (node (lf 123158188490896) (lf 9150503904843137646664) (lf 123158188490896) (lf 123158188490896)) (node (lf 6376005711) (lf 7969903258232626429990) (lf 6376005711) (lf 6376005711)) (lf 16712130791) (lf 918844284475113544))) (node (node (node (lf 1237127) (lf 837755296490520604) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 5460866824533992112136) (lf 1466515) (lf 1466515)) (lf 48934106603593) (lf 3391773)) (node (node (lf 1187981) (lf 13422362664) (lf 1187981) (lf 1187981)) (node (lf 11732412989545260630046) (lf 999873890375827464) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832853205) (lf 3375445)) (node (node (lf 120409073868947) (lf 9150548930943806783542) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 7969786155846221561878) (lf 44535120453701) (lf 44535120453701)) (lf 1949866) (lf 1105944)) (node (node (lf 126456052375686) (lf 9150666034429723279432) (lf 126456052375686) (lf 126456052375686)) (node (lf 53331750395977) (lf 891809487940780080) (lf 53331750395977) (lf 53331750395977)) (lf 16711884985) (lf 1117012563415990362))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 7969660047360073564168) (lf 105015777091751) (lf 105015777091751)) (lf 53332287234073) (lf 3244331)) (node (node (lf 12013756563) (lf 16107044904) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 8781316788803793485836) (lf 175926223028272) (lf 175926223028272)) (lf 12913148743045081579550) (lf 3440993)) (node (node (lf 14832345237) (lf 8265042167208377647162) (lf 14832345237) (lf 14832345237)) (node (lf 99739700883462732043010058) (lf 999881586957221910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055) (lf 100064618266668)) (node (node (lf 11068532859376786292748) (lf 8855401042256591503444) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 118759604551748) (lf 14295916691) (lf 14295916691)) (lf 17248952513) (lf 2953117720))) (node (node (node (lf 112159850864778) (lf 112160655638556) (lf 112159850864778) (lf 112159850864778)) (node (lf 9076653868811560468630) (lf 8191102041038283653128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008925627905638600) (lf 3277119)) (node (node (lf 47830836387863) (lf 1117002666804314156) (lf 47830836387863) (lf 47830836387863)) (node (lf 13624729795) (lf 7969786150348663422988) (lf 13624729795) (lf 13624729795)) (lf 15101321437) (lf 3252619)) (node (node (lf 14966579355) (lf 9150503900445091135552) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162629) (lf 828759099599880230) (lf 59928820162629) (lf 59928820162629)) (lf 1007699) (lf 918834388602028086)) (node (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 972886377069330500) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260681) (lf 963870381587218456))))) (node (node (node (node (node (lf 548869) (lf 12482723864) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 9150621011627589025888) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 999907975236288582) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 253963) (lf 9150566931048665137180) (lf 253963) (lf 253963)) (node (lf 136352328261814) (lf 792708305771692040) (lf 136352328261814) (lf 136352328261814)) (lf 1794139) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 963886874261880876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734143692867) (lf 999900281742016524) (lf 46734143692867) (lf 46734143692867)) (lf 1153045214564942040) (lf 3473785)) (node (node (lf 15100797085) (lf 117660629778496) (lf 15100797085) (lf 15100797085)) (node (lf 100344827939109294114947084) (lf 101166210482214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023603) (lf 1035927978913873974))) (node (node (node (lf 1409359877) (lf 1117009263874179096) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607919) (lf 1071933685383413772) (lf 132504104607919) (lf 132504104607919)) (lf 122609976533143) (lf 3227927)) (node (node (lf 1695903) (lf 900825483422728232) (lf 1695903) (lf 1695903)) (node (lf 4094124061) (lf 909801896486141960) (lf 4094124061) (lf 4094124061)) (lf 6510321755) (lf 3195211)) (node (node (lf 1269787) (lf 7527172402059630149686) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 891794095449096212) (lf 127007486189767) (lf 127007486189767)) (lf 2040039) (lf 1105931)) (node (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 101166478917674) (lf 6375989319) (lf 6375989319)) (lf 16577650871) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 981870486713860124) (lf 22541666164741) (lf 22541666164741)) (node (lf 1466517) (lf 630578719186059272) (lf 1466517) (lf 1466517)) (lf 53332287348761) (lf 3227943)) (node (node (lf 1204243) (lf 963886874261880872) (lf 1204243) (lf 1204243)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (lf 15101304989) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 9150593966940080570422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166964745) (lf 972878684648833046) (lf 48933166964745) (lf 48933166964745)) (lf 7315497005) (lf 10469212171)) (node (node (lf 1333091880732508168) (lf 116561923440716) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 101553310987325458780586000) (lf 7969903263730184568880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007709) (lf 15033491552))) (node (node (node (lf 1155211) (lf 8855301932278463594524) (lf 1155211) (lf 1155211)) (node (lf 105015642841255) (lf 675614716265152520) (lf 105015642841255) (lf 105015642841255)) (lf 123709622509781) (lf 3522861)) (node (node (lf 46731190509587) (lf 1116994970222805036) (lf 46731190509587) (lf 46731190509587)) (node (lf 17248559295) (lf 7453160222693544607756) (lf 17248559295) (lf 17248559295)) (lf 8265145767599913156766) (lf 3162479)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (node (lf 13758980291) (lf 7305703371390492999706) (lf 13758980291) (lf 13758980291)) (lf 1657386792662171728) (lf 116553870049291)) (node (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 972888582535184458) (lf 14698569875) (lf 14698569875)) (lf 3195139) (lf 327704)))) (node (node (node (node (lf 286739) (lf 918844280247222296) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 65426780905495) (lf 3211535)) (node (node (lf 1187979) (lf 126454307012636) (lf 1187979) (lf 1187979)) (node (lf 94905178124558541550665754) (lf 855785093397463048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 104576584816600607743361050) (lf 3547567)) (node (node (lf 118209782145171) (lf 14362001452) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953832472922519257092) (lf 7969669061156398088212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 61029808136231) (lf 3219847)) (node (node (lf 15101075613) (lf 126456722931776) (lf 15101075613) (lf 15101075613)) (node (lf 13758972044) (lf 7969849215037097885734) (lf 13758972044) (lf 13758972044)) (lf 958549) (lf 12214255627))) (node (node (node (lf 4630683653) (lf 14630469656) (lf 4630683653) (lf 4630683653)) (node (lf 131953275027600) (lf 101166881873968) (lf 131953275027600) (lf 131953275027600)) (lf 8191327264458147414166) (lf 3490073)) (node (node (lf 1140957193) (lf 918844280247222312) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 7453376393276635529224) (lf 1564735) (lf 1564735)) (lf 6510321749) (lf 3457357)) (node (node (lf 85232590831888008332066826) (lf 9150485880549023481910) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 6493947550754970746902) (lf 127008023109831) (lf 127008023109831)) (lf 2040049) (lf 112159246352408)) (node (node (lf 56628540137507) (lf 117661166649416) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 891813893100847152) (lf 14966972619) (lf 14966972619)) (lf 206716307161204) (lf 1008922873824018516))) (node (node (node (lf 79791760533807327459983364) (lf 900805692213264412) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 7969624018563054534664) (lf 34638307581975) (lf 34638307581975)) (lf 53332287332425) (lf 3375401)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299327646) (lf 7010429357724455305228) (lf 864796144299327646) (lf 864796144299327646)) (lf 8265136760400524181660) (lf 3391835)) (node (node (lf 10478164998020038606860) (lf 131953610063926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852041) (lf 891795194289618966) (lf 48933703852041) (lf 48933703852041)) (lf 13503521126143398363182) (lf 117656804573224)) (node (node (lf 12550791339) (lf 9150593979034708475980) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 891817192172601406) (lf 5839167571) (lf 5839167571)) (lf 14020074998952721350716) (lf 16107233392))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 7305604282303086018568) (lf 135802505322647) (lf 135802505322647)) (lf 136904298930391) (lf 3309873)) (node (node (lf 83418980732527781374738436) (lf 954868679756480556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027620231119024) (lf 828753600296828940) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1004422578034032798) (lf 3309935)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 101165405175834) (lf 14698504387) (lf 14698504387)) (lf 16175194289) (lf 131950455947308)) (node (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1071975470918910040) (lf 48933972254741) (lf 48933972254741)) (lf 3482023) (lf 117653515894808)))) (node (node (node (node (lf 1138823) (lf 1008916274136809496) (lf 1138823) (lf 1138823)) (node (lf 35737416605737) (lf 666609718516678668) (lf 35737416605737) (lf 35737416605737)) (lf 122610110881991) (lf 3326223)) (node (node (lf 1695889) (lf 105557411594280) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 972878683709308936) (lf 105015911211163) (lf 105015911211163)) (lf 122610245001371) (lf 3342661)) (node (node (lf 963870386419851398) (lf 15435874348) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 56630687883331) (lf 7969786154746709934100) (lf 56630687883331) (lf 56630687883331)) (lf 16040911015) (lf 3441021)) (node (node (lf 123158188507292) (lf 7896125307828606435400) (lf 123158188507292) (lf 123158188507292)) (node (lf 1695823) (lf 891803991053746214) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 900825487919087680))) (node (node (node (lf 319495) (lf 16107044888) (lf 319495) (lf 319495)) (node (lf 3691405347) (lf 104465953628222) (lf 3691405347) (lf 3691405347)) (lf 9076798001593970114710) (lf 3277083)) (node (node (lf 5435957257) (lf 1008916274136809512) (lf 5435957257) (lf 5435957257)) (node (lf 34638576148527) (lf 909801896888844296) (lf 34638576148527) (lf 34638576148527)) (lf 6241820701) (lf 3244369)) (node (node (lf 120407060603027) (lf 8486457137089800208438) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466157489772093574) (lf 7969741119849947774998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136355549855944) (lf 126452897726488)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 999900284157935664) (lf 16040845519) (lf 16040845519)) (lf 16712130745) (lf 1035945571099918422))) (node (node (node (lf 109960827576454) (lf 1116978477548273692) (lf 109960827576454) (lf 109960827576454)) (node (lf 11437512784544503480342) (lf 666607516205088776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 48933972287513) (lf 3522857)) (node (node (lf 10403111059) (lf 15033172008) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 666609716033650700) (lf 1581121) (lf 1581121)) (lf 12913153249393756520526) (lf 3318163)) (node (node (lf 86322065875085) (lf 8855301948771138011194) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270217) (lf 891795194960723990) (lf 14564270217) (lf 14564270217)) (lf 16175194343) (lf 1105960)) (node (node (lf 33538393350157) (lf 131955086458956) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 108863999754308) (lf 14430150867) (lf 14430150867)) (lf 17249018081) (lf 16644137080))) (node (node (node (lf 81000834017446539126980612) (lf 109961632350236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 7305658325498614562824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136903762026697) (lf 3359035)) (node (node (lf 14295474325) (lf 918844280247222316) (lf 14295474325) (lf 14295474325)) (node (lf 6644342851) (lf 828759097855049740) (lf 6644342851) (lf 6644342851)) (lf 1585320401457348696) (lf 3457393)) (node (node (lf 1826975) (lf 9150485886046581620800) (lf 1826975) (lf 1826975)) (node (lf 44535388921869) (lf 8191327230915257237530) (lf 44535388921869) (lf 44535388921869)) (lf 1007735) (lf 1105964)) (node (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 972881979022901310) (lf 119311307530389) (lf 119311307530389)) (lf 3178761) (lf 360472)))) (node (node (node (node (lf 1597579) (lf 963882476215304216) (lf 1597579) (lf 1597579)) (node (lf 62126769446953) (lf 792710508083281932) (lf 62126769446953) (lf 62126769446953)) (lf 119311441649815) (lf 3277077)) (node (node (lf 1302663) (lf 360488) (lf 1302663) (lf 1302663)) (node (lf 104466155389082) (lf 855758701360300040) (lf 104466155389082) (lf 104466155389082)) (lf 999920078253801626) (lf 3260743)) (node (node (lf 48929945346057) (lf 7379562420672666271798) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217821735768159698950) (lf 7969849205141493235732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143297191) (lf 3383707)) (node (node (lf 2886000675) (lf 112163608428616) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 972868784883367974) (lf 7449747535) (lf 7449747535)) (lf 16712130775) (lf 963880280480464968))) (node (node (node (lf 1368199) (lf 864776894657396764) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 5682227753418909384712) (lf 12550856883) (lf 12550856883)) (lf 66526426882133) (lf 3440925)) (node (node (lf 11879456909) (lf 1008918473160097832) (lf 11879456909) (lf 11879456909)) (node (lf 106115691405495) (lf 8191327221019652587528) (lf 106115691405495) (lf 106115691405495)) (lf 14832853197) (lf 3391829)) (node (node (lf 6862900449933387776138) (lf 117659958689846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964805) (lf 8191147084731138834454) (lf 48933166964805) (lf 48933166964805)) (lf 1654954) (lf 85764859985931)) (node (node (lf 1035927981531652230) (lf 131954818023496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843418185) (lf 96762392510512) (lf 62127843418185) (lf 62127843418185)) (lf 1153058410315055288) (lf 14630838362))) (node (node (node (lf 106507) (lf 9150422815860589019164) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 6493929528659879837704) (lf 105015777091735) (lf 105015777091735)) (lf 66526963769369) (lf 3260715)) (node (node (lf 14161240211) (lf 16643981352) (lf 14161240211) (lf 14161240211)) (node (lf 175926223011888) (lf 6124994649384040972300) (lf 175926223011888) (lf 175926223011888)) (lf 123710025195735) (lf 3490145)) (node (node (lf 14832345229) (lf 109963645616186) (lf 14832345229) (lf 14832345229)) (node (lf 12175202411205714526218) (lf 8191327228716233981974) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911023) (lf 109960223064108)) (node (node (lf 90673421238059478307651596) (lf 9150548947436481200212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 108863999836230) (lf 14698602707) (lf 14698602707)) (lf 17248821441) (lf 105557411561496))) (node (node (node (lf 918820095555379338) (lf 8265096193911231774748) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12953526455) (lf 7305676339897124077576) (lf 12953526455) (lf 12953526455)) (lf 1117015867454570708) (lf 3309887)) (node (node (lf 47832447000599) (lf 13422362668) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 101164465553420) (lf 14161600707) (lf 14161600707)) (lf 15101321433) (lf 3375481)) (node (node (lf 12819095703) (lf 112163071557696) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 855785095410728998) (lf 44535388872717) (lf 44535388872717)) (lf 811091) (lf 954863185621057590)) (node (node (lf 12819243183) (lf 9150621008329054142554) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708308) (lf 118753162035268) (lf 118761551708308) (lf 118761551708308)) (lf 3293449) (lf 1116992771199516696))))))
set_option maxRecDepth 524288 in
private def p24048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ee01f81ba837f00fc0df41d180d60742199c0410665044601e8110822f00f408b4119807a046203fc06700fd045601e8114822700f40894c1b80d2306a0a0c069028104fe034813e828b01a40a2433580820cd219bc041066d0cc60208330988b0bf46224d3d82e6192601e86488ccb1be43324cbd816a32f269dc5df183934e601e8173022118de0318167051618dc0964cc3807a330a66ec167006e093c66e4d378a0634d628285d29a6705dc27f81949a6313fc0cb433980820ce2697c17709dd18de31b81cc9a5b13ac276865f87be128231bc65f0c6d19fe36b867e9a57174417746ab8d021aaa694c6030c631c343184d278416347601f8d1c8cb705cc05546138cb6073202cc03b00b10236309808c9a4b00ec6614d2386aa01624e4c40d13911916322807699c70804671461f8dda187a690c3451a3f15941e44d1d8a2e06ea68dc2d7033534660318cc09a2f1a642fb4d15806601942f48cf68cd300cc3344d13880a13ba688c2f906c132ae655808c991707bc64546a78e1e1a9a687c06b03f602aa306c033011a183438685f700a200146754d0d818a0652656c08d195a041a685c03f03fa02aa684c34b078d34060b380611a01341e27883ca9a0b03140554d03849e192a680c0cd19ff093c6604cfd89e2066a67dc02500ed19a60e082250cd2322a67bc39900660be467b4cf9806633de1a2831a8c2318440464cf58d660f22679c0bd0155184630885fb00a1185e30b808c99e317ec35b4cef843608744564ced8c1a0232675cc8d036532c607b8400992f17ec33648078562201a325c03319621b5c32581b1001e001464b4cb1806617fc3158cb0995732ac0da467d8dda19f264dc015011a326c2f34ce9819e092a673c03d0302106c089463982ce018431c46958dfa1a52672c56f185d0af614582bc8d471a043514ce38ade08c231cc2b9025a19fc36b86388c8b1914046460f8c1e0232670ccd105bd337e2fd860699bb033408246cf807e1b3a66dc1c30caa1c1a66cc2a919af085c16f45ed8bda194a33cc7150cf1197e376865e99ab09fc13b4cd38d761a04305407b80ce02fc03d4cd18e061a1a667c5af199b173c38087150e25195637c86549997024c04f80548b6316341e88459095216c2367c1fd03711a0e38a86ce8cef19dc38f86828e071c1438146158c2a0232664c0e304951afe38a86be8beb0b642fa8676994b02f4652461b8c361c3c2fc4c8f807a05fc6474cc78182064a32dc08d1936196a32cc70d0cb133160cf850f036d191e37e86468bf71bf42fd4cbd806e070465e4cc381760152660c035011a32b40864cbf814e0b5265ec027009918163878604996b1c3c32d4cab9956191a653c03719691916306870d0c0517ae033807a8bd31a8c04685eb0c2d1796322864b0bca17a42fb86a1194d32ee308808c994f329c0284cb9811a0c6c308869d8dfa1a7265bc64b0dae1a8265ac19f036532ce0ad8192996301340018104995f082401f825d037132a6654808c8c4f1bf43134cad8c4e32ae37e86109953184c62881048cdf17a43374ca7800e0c6a652c06702b601ea311c70d0c453226026808d191217da651c6ed0c6d325664a8644994305940824c9f8e1a1912319c70f0c651a663868698993b02343198c9b8e1e183a64cc2e505a1050e03481428c93033c08846298c521bb43244c97820a01343118c958e1a17da649c70f0c3532462f4864a991f097c0884c8d8c9602342f48614828f01a40a34c8b833e06c20a3c0d7028d3226386860c990f025416a4c85807e08240dc46f7807e08240dd45ef8bde1bda167c069028d0b3616780a50599320e05382d08ceb13241fd45f38be619d22f8c46b0b7d16c61f986c50b6217c43844c81896613da341c68305b531fe03c839498fb164c2d64c7b8472092a63cc5a1050216fa63bc5a10bb20a0c2df45f58bea1a0a63ac2db04aa31ce34186718e3e19c22f6c5ed0d0d31c625f85d28d9b03fc12a463f8c7e1b0638286c08c5f17c431746bd8d7a1c7c3664c6f8d9a1c7c37f4c6d818a08aa363c71f0d8d31ae1148227015531a62cd844701fe1042633c20503a1319625f8c6386d20e32630c5ad09ea317e38187050db93176213842301c1316e01d80c300a9016e01d835700b510d617e84348cd3191438686688cf7024c04b84ea85770ecc0c0842709cd088e0f58223057619a4386867a98b3025c62bc0a70329315602083330b460cc202bc03b0182015a629c69f18a31bb43144c4f80820eb4626c333189714642c54c4982ee13aa623c09d0146008a622c041075a0cc2621c59f09c931060608173032530fe1db80aa872313141c84c3d82ee139a61dc0c1187305cc0ca4c37818230d601d80548da71c343694c33819e03e20cec4c50729065e0ce8093032d30c601d80c300b130be06282e9046130b61008560886b01b41d68370885f10d42c2842e985705dc0c981950bbe13a627e85d289cb13a405384e498530f841f18022984f173c16c87130e2a1a12612c59708be16c2611c4cd0ba530860ed8c1f8b9e199437c8718983b13142e94c1b81be050260cc58d0b2e16c2433c2ab055a23c242ac8670552215260bc3db182b0f74011428d8b8608d415882a30519304e25385c109a60f542454c11843a15140ed4c0f835a070a2d6c58d0b59273e1df83c5139d) (q (ReplayFast.packedGroup 6 0x386e10181ba9c33031470b81fd0a4a08ba70bc1fd037538561d987188db7304c22284d30d061b6c27b4e1380c6079c30a4e1189fe13b2707c0c505d208aa706c50f0639382e0fa816f1975382608f810a9c0f13cc26d40bf817e01f2702c17b052e04fa701c0c51c0305d40554dff818a37f60bb80aa9bf72f741a58be89bf30ed419b4df783f607426f0c1751bc137d60108dd9182e03e26f9c2a905b515ee01e857a9b530f7c6d44df186ee0dd45684de99bd20a1a6f7c2a9043a309a6f6c5691bd717bc3834de982ea066c2eb81931bcf131c2e94de595b2047c561461b81da186c027457b808210ba12bc0bd15ad0946128857b04ad378e1bb807496ab0d3c1a58b54825b0594066812c9bc307fc1654d23805e348a6efc06b040a02aa6edc34d07de376c0274ddd819203345624ddb8c3603ba656c035195937662d2858a9baf15941124dd5882e374e1d983368e230eb43884dd182f60a5c10282ca84670a5c633422d846602541164dcf82ba174a6e6c2bf047e0a6a6e5c3cf08760fca6e4c5d90ba5371e26185d29b8b130c6c74dc389860fea6e0c63d0db536fe10282d29b7b0f641fd471185fa0cca2eac5d50ba51b1636287109b77175c2e943fd897a0f641fe4db987b210026dbc5a7086d36d61eb83fe9b67177c2834db187ae0ff26d3cda707e536be2ed85d29b5b13046d44dab8db613d26d4c1390939369e36287090b591b0636083f29b4b08141684da38d261ad26d0c5dd0ba5367e36d86dd0d7e1c0c1f985790b5936761e08543070d364e2598d929b370f6424d4cf3895233ca668ccd105b5061e0c68187015536663818c189b2f08740ef4ccd999a16b26cac23b0535364e030805f0556053a6c8c7030b59363e2ef85d299e70f442474b75806e1a8434e8c911976002c0d94b4d80ce33ca599c4bf09412cc6598816516992cc65998b3102da2dd2599c16b02ce05bc5994b4d82d2059c5a64d8d8c0a1a6a68bc0b7015e02d457d44958636345c0284423876605c42118d89092a06342734d8b80520d0418d8d17009d362624a8c1a9b0f037411d813e9b0b05e40884d8382d6093c0824d8181a205c40a8813e9aff02cc016837f00ed302e09f814301be126a1abc35700b121560f7819f0516093c42a4c03830613b2600cc03073a0e9c6004c0398160e6c6014d7d8042034c06a83391af714742c54d7980ce05826bbc25b04ca35d617f858a9ae7018c0f886130c2e004c6b8c6a30631184e03181f10516184a65accb50399325664a81b285db0bb42e9485590aa07326b7c3d109150d4e1a980589adb0a2416a4d6b807a05fc0554d69804a0d2c1bf804f19be01d26b3c181022131ce63982d89acb08042b7822e8cb700f432d4d63814a064a6b0c4c90ba5357e14581670259357612682d29ab70b44169823f0541356616180aa987f060c61f467588d20f5c33a4d5785e60c626aac5590155354e20281129aa3044c01083309a9f12d42e74d4d876e348261fc20d187d35066a080ec9a970dfc03a4d498b7a0a1a6a3c09501260b426a2c6e10c2e17dc3518051000e0c626a1c1071a83188c30c4d3f881a043267ac6e119e9348e1f780ee9a4308342b04d158dae1542688c41b022d342611d82a09a031014285833899f70a240964cf98bf60142627c0b5069e313a676ccb70221215642a865c99d70bcc18d4cc58d1a173a65bc0d9049532ae0b486e0989f15941cf83c8989b0834169427b829609ea31bc63702251ac6358871098230f4418483f090cf0d4419b48558c8e322a31bc5a704e909ee065863684e709cc2c3827a8e3f32dc18d464580be191238ec03719d51c6e01b8caa8e33010462647178172348238ac3a11a2919a60f486688bcb00e42f2471385fa313a31bc1f10c6d1c3e05b8d088e1b0194688470583ea340237ec03919891bee0208d228df30e6c67c46f180be33ea028c03300a10136019804c809f00cc02740538066014a245c5c1091504b6030812c836300dc0d8407780be01da097c061025d04c60308130863700e418d407380be01ca1afc06506bd0c6601c8318863f00e418f431d80720c720dbc037036d06ce01b81b2836b00dc0da410d806a0432083c035020d042601a8108821700d40854105806a04121aec06506b901d602f807487eb163c1fa43f38b1e0fca0e6c06303990d8603283608b5f16342d7448f8b82123a246c5c109190a462e18290851f170c14745b38b1a16ca1f8c58f07e11bbe43388548ddb0aa46084055807a0152364c7050d91194e38286528dcf1c5437d41a58e2a0692356c7150d59198638a86608c7b1c5431e461d8dfa1872370c70d19d9178e38685e28d4b1c34373468f8e1a1a92346c68f0d19199e34786668caf1a3c32b46df8dc21b7a362c6e10d891ac637086b08c831b8432046e38df21b8a357c6f90d5d160e38f85828d031a0437846d98d021b6235dc6810d751a5e34086968daf1b5c37746d58dda1b52365c6ed0d95005638780148d271c3c34945cf8e3a173a388c71b0b9d1bee38985ce8dcb1c442e746438e32173a2f3c7170b9d160e37d85828a931b942a441a58c86069200ac5e70029178e2f1801485730a2c0b381f10571322e01b8c8a9943033401a8ca08be3167c2f84c6780d6319a1b8c06d06e10206033808080fb019c03e41b9807e06e20dec03f0379) (ReplayFast.packedGroup 6 0x68c05c83bb19821c1402f8a6f02a629221ddc03b0082028c04f839d07720e641dd8ab5155e1f14275849114ad0ff6020803b01de2acc01e8a650a0a03246f381a3807e010401d8a77007a299404f8091003234cc0c98ab505d20b8c0b68a89153a2ac40f480b9049e0e743828cc114de1c8c39281a3027d03be01d804101de0fbc55240ef8076010401e8a65023a038c1fe80ef149202442f5803b008200f4532811d0872038c3988733099636c2077c03b008200f453280c901de29bc0b28d431cdd03be015803b008200f453280c9007e29dc050809f00320504167814901de186430e86230c0e360c0838a9d01060a5c0398a7f03a6383c54443fd8872010401e83fd0f5a10bc26884df05061ebc22d87b08f6f00ec0208ab10f6e2acc1a48aa49cdf00ac0a580ee8f6f34dc01d80411526101401d80410676027c04887b7156639bc2414b21890a2d7424147519642010401d875115263026548833d1529301e01e803b14c6299e19e8a668ea32c84124803b0ea2296a5ebca7714ea0cf453c4a579b5e295a590cb21069639cc5eb824918112f5e590834b180d2c86739804117ae09245904c078082301a739c34506822c941a2834104922f6a736c4d30f71136e31686d909b534a66948e6d152534a61a38d289ce316542d64003816a07040f486e1195a17dc001804c9cdb0d3c5ef4d8b833e1c72653c1ef194d34a61a18a949963191c0d94b1f814202441184ab7956e0de452647a389522c7a0d1c5a70f4506860d181a10b05303634f869d18a232ec0048106981301045934a5794ae174a603cbdf17d70d045ed4b9b82361cf25aec3d7154713242004a7d86d214ea52fc49709d5296617585d294af177473f4749899632c239cc4bd0ba51cd63a78a928507027c1418e7c8e5f03fc396c1ad16691cae25784f6892b004c002849485070a1414147298052013c238c30f0d2617e21e2c34b169d0a0e3a4872b0506028c04f803f0e6a0f1423885350a5a1ce41e0872f0e522e2c63284e68e531d243c28728878b1cb429783c48e931e143a4475180821d443a9c34506962c823a8c04100761d2e52c833d14ad1d26141874b0e911d3e1a2834b17ad1d2e3a7874b0ea11d2639585bd05061d24202875314be00fc5c04a5f816e027c0488041007e00f41a58029166a2e0c08d839b05e62c4c18c819502b61a6c0a48aef0c0a352a528c5f70d320c623a9c03f007629ca3a4c72b0b7a00fc01d8a731ce2028c04f84e7090e1cac01f85bd050600f459a80b7013e024401f874902362e040238b13032a05440ad814916c22bbc6a580cd02ca34a4097472b8ea61cac528872c8e5739fc63b872b007e14b452887291cf22e82528ce7f050a39ca3a9c72b050639e4020803b157e0d1460443c58e6a0f1439c474b8a6614bc3a583c50ea51f261e783f08e57010401f87851cfe176414285bf1c4639cc73c859d0f6e1ccc394872b08162e6a3c2c5a1050239a23a7c5270a5e1d3c3c283c50f1206b43e4477b85e6362a3a7c5270a661dea141c2830e9e39b4051809f008200f42768e7709d51f0e52f811d14a11ede3db87c30f6a11743cf47c3888e112c3d047b78e6a1cb422187328f0b1e140d687c28e9f028c04f859f09d90a0e7368c0d007a0a0c5ae47378d260c32395c03f007a2ce42968729088e1e143e181ad0ea11ca639487370e550a0e02082830816301a141c03d1cda01042178beb14fa1d3c73f82830f020b8c551474f9cda2fac53e803d008210bc73f82830e661d3c3c0804b035a1e7c29687b69cff027c73ec091033529f601e8041085e00fc01d8ba114fa2ce408f873297d739b473c8bea9cf71edc3c081ad0e9d39e6051809f008200f427684eb0b3e39de1ef84329ce7028c04f8091007a39cc73c811f1cee2d2273cc0a3013e02445f68e778336176471184ec9ce7028c04f80910076066c2ec8e2309da2a62736ce731cd939d60db8629021939ce051809f09d602440cd81950bb239aa551c03d007629ac1278aa29ce3027c048803f171639be142819a9cdb16f45f54737835a1cda735c4c10ba51e8e11f827c8e931ca43a780ff0e911dee3bd81ad0f4539a601f803d047209e2733c5fd0d3e0d1418c8007009d17962f281b29ccb05e420f81129cc70bcc19f83189cc307dc0d94e5f878e33e667c86b69cbb1a543544e5b876a0cca72cc51b0375395e05380970335395624481309ca70b8c14d4e51817a054c2f54e4f892e10d2726c1ef036d392e05d80589c930f5c723c5a70b1539162d3842c9c8729cc5c083411705325664a80509c832cec5be824f175938fe25b80e91c4d38f61df85669c7711c47114ae980da01a4260849e95cb38ec574837515c938ee1bb837916a538e62c4824a88df11bc7114e3781f2092a71ac37f07e938ce23983fa9c63019c03484cb01ee0582717c4c308ce36c2716c5530dae185232fc09d013201b4034865f09da127a667c58d199d38ae036806b0a7d38a62298b1f87a20fca52aca55023e093c58a4a5594aa047c58f46cd8b361b32713c3cf08820fca339c3d9094109562cb82548be719e4339425584aa16b42f9870a9c4b067c2f1465f80da01a432f4cdf804a013c66f86f098eb0a8c2cb8235056231d2711c59f0b7d388604d808f045d387e2f786428d831b042f346c58d8a0fc270ec70b0b5d))) (q (ReplayFast.packedGroup 6 0x12726acc5950b2627ca5a9c309089e2ffa5a7c2c11ab126962638d8e88af20bc22b89b2920f3b0c763482390461154414c4591039208e4d3846110511126224890708aa118441149078892269c22c8812889310fc22489a68fdf241c21f84590fdd241e483844d0fd910f64d2843d08ae11044d749a593be209c22589a4887b206c21e882c94c72d4c5318345169d10b62198d6708591d7e077875e9e5b30dc1ac4f2b812a024c1694f299dba16b2793c0ff168d379e2ed8de69e4b025c2774f2382720a72790c459106510461ea84109e3f19843424f1d87c23b2a662c3e11bb120ae66983c68b37116421f882a8823166c07f8410891b0aa46628df28823134c208848c9e270a0478941c98096072278dc08d0daa136278cc9fd0952279278bc4af094e278278ac4cd0ba93c4e07b824a9e1f046c59e4ef984763bce77985e48a2306b428846c986420c0a208c6c9082119ce26581390ce53bde1df83848ccf3bdc4d084471021173e77c89a90882205a0edc2170b9e309c33382af1e1e076a788c2af1e1f072c6ca4f0d843e23aa785c45f1e013c261e0821b0ad53ade1548eb70b9d3c1e1de84f89e0b086c2b44f0386960722780c3c1043639ba77fc2af0bc93bf63628ccc9df70a0463d4ef9887a115c4154ef7888611744114ef587aa134c6344ef382ea36fe1508dbf05391b0e10e85688bc7178c348830e8d5f113c18483bd07e20e1435786c29de30c2453b4eef82c23bb605e807c8d8b15e43624eeb932a12c44d14ee993a20c244db4ee788a2115422c88169dcb15146664ee393ca116c4d34edf93ca117c41449818436076a4b8c97113013a7610b82d892e3116c4b84e8f875e13b200bc069002e3b5a4f1c9e31d1e3a7476f46bd89521af2770cec10535278e4f18ee31dc1278e4ed89e30892268a771c43f08aa26a2770c9b5087a27c276fc9df0886269276ec5970b26252a76dc11304e53b66609817505393b5e14e829f00d63b0276ac06900d60a7a769c45f088a116c4094ed19da2113423089a89da3205c224882a9d9f025c2734ec18486008a6bcc0691af136ae0548097045d304e0b080bd033527ee2698dab18251b462e08ec0870f0f0403883868d931b24368488b87aa122a443c88713f612b44454887894e12cc4434ccd8b1a3332766c071029d3b2e2d1858a909312e44244ec99d92274425c888c9d9312c4259887c9d8f278425589c69d8b08fc2d0858a98ff133463f4ec3895212d44e64ec187a21b1275fc0bd0bd53af60388b069d7713142834eb98b4a09e275bc68d19b13ad60628d6304551b162c786c49d67168c194842c9d63164c2d749c38602162a43dc23f057e0a7243cc87b138621e4258887e938712cc25c89c290f712d425784b710f53abe1d885749d5b0f9c09e849c9c8b39142174c5f89ee317c2d64c6f98de123a755c0ef0f4d3aa607787a49d4f05ec1684dab8d0636aa752c3e100453a8e67085ac9d4305e406b81409d3f1b9c38085b29d1b114c7464e9d888a116c4d04e9b8046090c74cc3e30b151af61e88cf30d7a0fc274bc0b919e937ee6fd8a969d2b03a42d84e93814a066a748cc5f0b6533466688c188c7f05c4055414d8c7e0532747c44f08a210ec4d64e8d889e10ec4094e8b888a208a72fc0b71cbd184e0b386128bd30e9c2f44e67816e399a6ebc0b91bad382e01b8e0a9c0f0e7470342bd83e20af26bec3b51af91c5e1cf87168e2b02dc38a4669816a19a20d1c037034538a62548e289cab05a472a4e0d875238326a5c0b31a95380e0ff8e029c2305dc7084d69816635a2744c3a10e191bf60f986fc9c67130c7194e8189823a02647c399191d297e0be8a5e94df05f45374ce584023392743c1730225399606b8e64989b060c6264dcb895e372a6d4c4c11b51361606b8d848187030c37d46f1815e1bc2612c58d184911be2eb846e9b1305f46c44e8584060742741c50f09293a0609c849e9cff0edc73cc207015513d61e084f49cef1c0c2d74e459c8a34f2739c46907f539be2b58deb0b6539862c482789bd30b8c6f445e584760a7224ac4950bc939361db818309d5383e0cf8e4c9b47169c2d28334817702ec03f4d4387b21272659c5dd0ae9323e17a837506b9302615082d4980f145472d4b9b82e602f46594a5f875e297a55ec0d7191d2abe1b3853a8f6b0d241bf802d01660e6c17987b51cc61a6c34e86930d6e0c3422983c68f6b0d241bf802d01661104223830d1b460f1a3d7c441088e11344f145e980c200e420381690bd2398a3a8c7510f5e11143d6475188a210fc3da43c58a1e3982077c3c501de00f46038341068a2d4a399c33d15790f163a883c50e6634dc2de833b0906038c19d809f012216f424283d7080229fe265819481e3041c3128c9301e129de25483d107e11ede38084a907a21eda537c4970281295e1268dd08f8b0b8416947b78d7e0fc2399c751173603bc01d8733067f0d0c19f8aa88e6700ec0778aab067a2aea398c58904f90f16077803b078a3022392c33d15211c8e0b6840d020d0f16077834517d503be077875117360f121fec21d05520b7a1e2c041007a0f145ab43bb8a06174a077c04100761d4454987b701dd068e031819f002903be020803b01de2acc01e8a6501920ff45588e7f0076010401e8a6505c62a740b5803f14ee0ba454481e9049e) (q (ReplayFast.packedGroup 6 0x163c25b86e684f7067c13d4deb9bd615aa7cac1c1166d3e4e0668106981705ec14b8c0a9f23009402748f78a8a150c47b492b8b2e1654495428f846a0a3a7c7c181022d2bae031806115d53e3634b860a9f17080c0dc4f89819e332c0884f5b81ae3d6a7c3c0c103353e161d682fd06711c7600680130e393e0e1d5855496670da45994f81819e0452489c20b037d242e0bf811692130e641e443f5896e03a41fa47f181ee31ea3f6c9090fe211443f647f59216244c22987f49213117c22c89089e2708e4789439589920e527bfcc1707f53df61b7849a9ef709fc63d4e9f8b1a12e41558e9e9ef300f476b80d700453dde0b8813e9a3f02e468f4c9982ea32620abc1570281184601986109eeb05b42048c009cc70e9c7314f738736102c7314ddb87420be418c4a6f81ae29ba69fc0271bb52dae17385d296cf05b469f4b2f96ce2cbc2068b6a9a8712f46a14f71816a01427b7c5fd009d3db62c4829c9ec32f842068b469ebb161c14e4f538b4e1ee27a7c35b0a7513d625884f498bf12bc2288c5e9bd737ac2d74f47846a0ac41294e678b4a39a236dc39b1ccd129e25386da9baf07b46eb42bd82ce0af21d1c4d107453b0e2608ec29b7b12f46de4f07819e3a1a6b9c1671ae532a601a8ca894ab046c52a4c0d806a303238fc50f0e3e0f12775c34b0052013a774c4ab0bcd3aa610f8c269d3308f41254e93840237fa58ecb1d152e046c5a34e8d9ebe08ba1c9c06700da0e4a328c10f086619442184d5b8b0a161c070401780d201ac04c809b1ab6005a73eceeb095e12d44cd4db1812a3a4a60ac241059d123e24789929823008c09a8ed68f430f84181479f82a23bca368c2391bb1006e00d84390da2305407b8db11bce304475480ef0f4211143cf4c159bce262c00d49fb84ca162a4b3c55b1ebe15d21c2c31513f1006e6f3801a8523129c4fd41618b82170c4b3401b870a006c368829101ee05840b88e7d18231b4407b8d791307260c60a840093070f6c20047b78aae14f21c2c7b70036283c3688291072a27b42c7891d13260aa44e089d91306151c1c285d306b615b429d46b18b463a62357c06900d60a821c2c3bd095e1abc1c2857d0d612ea65d48bb503a62c125a9c08f0132066a4e8ce8d13ca12d44e847b78a4a2d4c00d8eab0da2174c2c682910ada16cc29e87010e121c2c03586bf0dbe1a347a983951e2e1edc7748c110b860a8c7a78e9f1e8e23fa5a9c2910da23da400d8eab0ba615b424285b30a7a14ec380870b00d61afc346802306de0d9c77487b716a63c1c7ae4f539ec23d4c0114f6b83060a727b4c13501e60582783c70b0d1a1c2436f8cd911ae3c1c4624f67895e13e2783ce8d1e0d3d96047809b04553d8e062819a9ec303cc09b81609d8704dc7614e4787be391a7abc0a91ead3d7e0fd82010a791b4626584c713163d7c00d84cd0996130425285250da13d7e26684c709961304252801b0a4a16cc38087090e161afc36f868d0f6e3ba47a788ff1ebb336445e46d18f6e260c3684f5b82f2044a7acc2a311d11b4648e89d913da1b445024f57812e08aa6a5c02d1a95006e2ee85d31eae06140c584cd09823d6471585dd1e7e3abc1b8801b1966156c0554f599e063d5e0aa815d1e6b3c64792c23b04953abe2ac8eaf0a753c6617185e49e0737dc2b7853c973b2afc5d081c117952ae65ce8ab903822f1a600c0c9020d0a4614885dd1e69260e4c189d896a724344828b5311fd0e8e1d18c009823258c4b3895f1822258276cc30106e10a4614884cb01ee100420183d71bce120a74ec27904ea05fc0894e4b9c963d52148c15305213a3e1548f1885230a4411d8de702b6057c76c4e4b9e823a92609c2a91d3925ce54b8bb503822e22148cde705211af60498f248cf33a3c250465187660cca148c2911e7e0da403e80950982174c0e8856d0a79123e4b782b112a1113e2c68e9e852325cc29280671e7e0d6c3888f57099a308c2b685730a7a072c0e880a1014a008c0798291089e3c5c4c4898513260f442d987010d061944247429181e6262c78b82910ca3049c60942919c9601bc14886510e0216cc48e8a0511be27b44e086bd042e3c0c5e142918d060a444b18cf312cd0a4634186790cc20a8c1488581091e244478c88d29eaf01f404b83709e7f3cfc29d4f558472391a1b2c36507193d4e1b7853a9ea32afc5d58bcb0cd22e8231bc63704e53bb6242842e92e73bb4266836707191ede4b987b69e9f3c1c7a6c90519b223125e1ca8b177e0d045e14ee993fa27947748a768da30aa42a386d092b30a9415489589e97008c79e8f4a9e73169479c858a9e9703cc1254f49804e013a7a3c547133d3b4e45188a5056222b2768ced31da13c6610b81d89e2f3c5c78c4f4584f23d0e06d858a9e83169c74c4f3f8a7e156c0e84f3d847a008a79dc25b0b153ce612080229dcf082c0dd4003806e000a771c4b11e0d3a3625784b1138d39b63e38e6d0f7d262e7468ee71dc5260e4e0830913d925ce4bc897f061226124b8c58904e9113e4b889771306113c4c5497192e2115422889729d1b27044f6844f141d1ede4c9898f130a26243db8c7c8ccf3a343334f378b52162a79ac15f0ba53cbe2d08f2e9e67131c6dd4f3181a603542c54f2f848209d2763c0d90865184e0cf861296a70ef45a94a0791aa06b45034ec387ce) (ReplayFast.packedGroup 6 0x30be019804109e610e41ce8705001232ec37085fb0d663bac3878c2f1bca0dcc03682fd075a10d42438f1b080a0ce47ea811707ce3ce27eac03309e61c140048f1b08123dc60898ac29c170e7c56a8b29185e0bd47ec4ddd873e07e465d425b959e05bc56d80c504b5339601b8ac900c62b3c2fb85fb0dc2382c56d8acd04b72b3c0b58ac302ce2b1406b80091fce0ba412d811303360a6c26f82ce999707047b849fb8482036c4fd4c2f8e0a2b545948399078d19f600487c483e707cc0b78acf201607fc63641f3875207cc0318ccb0cfa143c617467d80c607cc1d48ccb00721c1430a8c910c2e1a8c1a280090cfa0c7456184051c2e2b1c7ea8116999700e438286151922185c35183450012142c37c867d063a004c5618405022e09340db9010985f385c56340099996002456b886786962b42004cad700120e7481c42bd9dd62b42004cad70e0a002415e8ac702c630dc0b9817102ea28f45618ac51bba2b3c03081f5049e183465481c1159a219c5658ce515b91c1605b8ff880131c145698009147a0d5404980588013142c3828ad315ae0af4563803702c6029c617800906661c441788ad515a201946f88029197640de34a830e985f0af456381f502ea2b3a004d03b15a230bc56b82bd158e00dc0b180291dd640dc2fb81ad0c461b840308009158a04140bc8ac2a0771c141a88ad28e0b1c1481d503f867a355a618cc3114791c1656b839b057a2b1c61b817102ee05d451e8ac515b62b3c05b840d0e090a36151828ca06f30bc15e8ac7006e058c6448061158a05e40bd8d03159d0af681f8c37206e2b7456182bd147940fe052903d959a098c0dc503b82e62b0a81cc17715b540de0528d1c9997332c51e486790ce30be0b98de490cf406c019817302e205dc0ba8ac3158a2b6c56782bd159a2b1c617903703f201840b180a70c2e1c143408405081a154c569850b10cd0af65668035057a40de05b8ad68cfb103418e42bd82ea2b3c0fc817715b60eac0b88ac500c2058c052808d0c2e19f43408c2f0aa6142c0df8e1b049a0af45644c2f814a158c6178acb206b159456b5033801a2b2418f850b1c3540c62858e16a05f09340dc502d986a28f2815c3b5067140a6062865aa04f0e6417a835e9c0f381c56b5025841a301c1da801f015538b62858ad704062b2403181fd1596082c56e803503ca02e41cf85651c59003e0b58035049e39d465d8cc10c8e003c0db4e758012002c73a502384123fec5634e978aca3a5a7a1c0d91e85341e68384eca0430444561501f880a103408c501d884e2b6a80dc39f15ad40660c185391f8b3f142775017958e32bc5665015868a2b5a0f8c06303e232ea809c39b07320e7c5698ad515ba14547c25011959a098c56341818302044a807c095012e1582806c1e503d207b45638d1d15b9402e1708acc82330464561500985d22b32803c0b700a1384e19e8ad08dd73fec56380b90dae0ea401c86eb0a16386c0dd8ac90412384c567816b158606f4802c26315991bae1a286eaa00707ec115500184ba2b326c5c0631b153ffe6e88ac49ffb2b5c7fdcff51ff330dc51e4ff78a1e0ea434e86470636004c1e24ff5817207dc0e083451d053fce1cd8ad69fe302e456b4fed83d200dc7164abd957a2b3264ac00100163252681cac31bca340a375c39b1fda1bac34e831b1fdf0bcc5684fed83da15941cd854e9fd73f9c5664fe98dae154a7f3cd3901ae2b140b38acf0e3f0b8c7958de8808b0ea4287819f00c607dc01b871f0636070434d86a10d3a2b2c64886fd049a01147f38cba808b01140d180c71a713f9e6c28ac502ce2b3c0628de89fcb143c17983a9063d3f8e289858a97ff3f8c555834517fd3f8e19e834115753f86230845b104925ae07c8c7a9297263c4b582b11295203620e84130b15201e47a88e1056223a23fac801100e20323f6c7ed0fe93f7e215858a9fbb13341c64cf99be22c92594ccf916520de456b4cf986fe0dd456a4909816e33e44844cdf815e337a7edc37512123f6635a8fd78d4e0d7a7eac24d0df924261ba89089fa702dc1a783cb19e2013a606ccad181a004418c498789d6197c055413f81ba04fa4b1c93b12c60ac44c2496592ca24fc158898683c3151c0f04fd18b86257a427c2a90556213a7e7c3d71d953f361e084f89f970f3c21f83f29f930f4407483f29f8f176c6e34def8a8a37ba1c4c07107112c6608d8b189af30264047819b098e35e27e1c09b01323f0a7e2c4ed097612827e1c2d11a1301ac0348d089f830f7c2514fbf804604f476b4fbd855a12cc3734fbb841a14f27dcc3b11a413ede064816d020d3ed624b8c3c9f670b8c6264fb1827221ea7d7c6990d213eb60b58c009f5702dc7754fa9865e10ba7d3c5a504f916662648dc88a2316642884d89853236242c54fa58b860a8c6134ec79d8e10b27d1c27504f205fc7a28e490225099e2c585230412099c0dc4fa1818206527cfc3bf0ad53dfe1a58bc09d270edc7494e8186d23a027b5c17d1ed5397625d84c70281375e2658f7e891b0bd41af8e5d061d0dee2cb85ae8443001c05b80510c021aec2ff866f001a0e7c2b28dd71a3e184411082b506fa0dec2464f9d89961002739c3d71ce53e6e2ab853a92e316144b84e8387523a0a7a3c0af00a117d62cc81ad1e8d0a3614682b10be93e6626484029f2f)))) (q (q (ReplayFast.packedGroup 6 0x414041808902da05940868adb158a2b2c61b80dd01be28f42118ac7038204240da8ad68213043c56180c7080a105c6f28108836b0434565808b0042002419c850b1af606d456e864d0aca1aec68344238412108a082c10f1586031c0824c9d821e2b0c063816b020b041461b8a3d0df70d446f2410d821e2b0c01a808b018e008437d81fd03fe07ec5638acf159205ac031810d1f1e32ea314c6291c1d1bee00c801d00123412211c01d00320024055810f158605b40b28adb158a108c06e85210375183680d8add0a3e06ea086c6270c8e04346808e0e878b3304137c24d0379043e01080d901b60f1456e90011fbe043c1e28add04162b1c1008acb011600dc7f8826f01ae2b14030860d1fe6183a306c10f078a2b7410680d7040e2b145678ac90516082c306466b838240b21e2c26f021e035c562806101b6036404583c5159607f43358c9d0df6312c56946fb958e00dc1d486fa993b043c1e28acb03fa2b1c01b826f01ae2b14030808b0cd6404437dcf8f0c1d19ae06b8ac5021e0f1456581ff159e07ec564828b03fa1836563819f011632d21e2c3c5158e2b3406c80db04c63b2c0de43c5821e02541e281c11ffa28f437d8ad2878b3fc4087860d15b60eac1e2866b147931761aa83328cd73ff456980950df50f16137803701ae2b14030808b19761a7430a8c91001219ac569850f078a1c6c009824d063e101408b466b84de035c56280610116043c05480db01b20084335870d86761c62335c6110c2700a4568460da0363fc47fc826f006e035c5628061011632ec08780a9004200243068ad30a1e3fdc38d8347049a344456c460d884e0ce4198850b08530cec306426f821e02a404a80d7158a036c06c8021003200740b4816715b62b3c61f8c371c06082456e8a3d15962b1c1378ad31fea2b5a087c0d7158a036c06c80210e1a10a4569810f02d22b6c137c42718960ce2087c01d0032002438680ab04ae09bc56e9029159615941cf80ad207a2b1c06b8ac500c23fb42148ad3021e2b5438680d7158a018406c808b0042142c7c28333083e317419d835515b22b6c5688ad7185e28f2214c26f15ba3f9c00e801900121c34055903d158e022c0568c3704ae384c7418a3c821f09bc56e83a5003a0064004870d015602b43098acf207a2b1c01b80d7158a018406c808b018e10a4569866b021e317416a8adb051205a464e8e548cd710a4569826f15ba0e941ad8fe7003a0064004870d015602b43098acf207a2b1c06b8ac501b6022c06380210672142c6b68fc515b510a61378add207a2b1c287900a84df036c06c858b0e1a40e42b085630012035c06c80db0c262b3c80c8ad51fce007400c80ab015a2b1404580c704de381c16a82d305120b5c6358acb044a19ac3198e5515b610a431d50398012035c06c80db0c262b3c80c8ad50a1635ec8058ad2a03314e4703858aa0173f9c00e801900121c3405580ad207a2b1c04583a1186e095c7098495147935b601b806102d21c6c046824d194635b27f3c01d0032002438680ab0c262b3c81e8ac701b603640108fe715a61c641aa8a3d0382402a7f3c01d0032002438680ab0c262b3c81e8ac71fce2b747fe900b95962b3412f82e11e553f9e81e8ac70e1a036c06c8fe30ac215bc56581c11ff1381e1378c088e1b3e3c3098acf0e1a2b3412f8fe68e1b0e5c04b8613159e40f4563803701ae2b14030808b0c2a185c36b86ab0e1a2b7470383ad15a6143c7fe8acb0a9e158c80582309c0f035c562806101160e5c81e8ac7006e185c355853b0e1b0e5c1da83b707622b4c56d870d15a9184e81e8ac7006e035c56280610116059c7038f8f0c260e5c1da83b70762185c5698adb15aa1aac386c4890e19184e70380db01b23f8c7038f8f01ae2b1481e8ac701b6036401090392032184c56a50198042381c81d901915a63e3c06b8ac500c2022c0b3903d158e00dc06c80db2072185c35582f900120d84243858b085213ba81dce071f1e035c56280610116059c81e8ac7006e008406c80db2072185c3558adb20762b54244858b06c20be4569842b205540ee5628613806e14e43098ac8a07340e456d83a71fbf2b4c7ef902aa07340647f98ad2a033109c8154fe5873a2b5a703ce071f1f1c1456b4e0795ba035c5628167207a2b1c01b806101164004808808d19761b5434e8f8f080a381c5698fe515a1381e20280d7158a059c213841f15b6381c56c4f8f81ae2b14030808b02ce40f456380372022185c35586150dae3e3c56d90190a1e2b4c7c28ad515ae12246478ad0a033022c7c14f8f959a27ec7c7501181b2035c1d583a9074a2b6c5698ad518ba3e12800c0091e86168c2d281168a4314842c54ecb80123b2c08b408ba0022b740458517011607940dd5001811607940dc81f9159e40040454fd99caa2b5231dd01907ce13ba045cac703ea2b3c0f48acb003a022c00c8e0281172b1c0f48acb03ea2b3c0f28c9903ee2b741d88ad5076a2b4c17c83b715b607bc56481f5159e022c0638289052e2b142448e550c761aac1b04d6d9ada395238fcde5159a097c38f46d982de3f9c12f8ace89b30cec279839d0e0a1aec36c83c706e610d42438abd09b13f5651e84f3073a1c145688eeb157a17dc30086d30d761364387848706e610d255ec16d02d205bc5618ac5157a2b3a78dc0090225) (q (ReplayFast.packedGroup 6 0x6ea18fc3af1f69068627883c6801b068456383cd041240bc0d08ac7079a08240878ac302da0004569840d01062b1406f80dd0116031c5b3862d0d463e3c660800d063e142c0df826d0b150f36567800115a6031c0878ac3079a2d9c31686a30c4e0684563816d081a00d40458f8f198207c481943cd83422b1c126810f158605b40de8e2d037106860878ac3079a093c0d08ace879b000456983cd15ba143c0878ac302da103404580c71f1e39d466041a183422b2c0008ad3079a2b74287840f001209343e28acc881f0004569810f1586031c0fd81ff15922b3c127862916cd0f360d08acb021e2b0c0b6800115a610340418ac50116031c00482011f1e0c9c660824d049e2b3c17280c5059604d40c941a183423fe215cc0011ffa2b4a0d0cff1021e2b0c0b6800115a6103404581c10342143c56e82b9064f018c0328ac90a722b5215cc10f1586022c0b68acd00022b4c20680c7195a33046f2824d049e2b3c1718d4883432dd438e831e81070684041426f80b628f20d0c1a115ba006400e800904023e3c68281a115ba043c561816500c20004569803501160e5c1d883b70c2e2b5456d8ad70d4609ba041c1a115ba043c561816500c20004569803501162b2c7f883cd0c2e1a8c04183b1076e2b5456d8ad704df0be42068e130631020e565810f158609bc56382b9049e2b3c1268083024e008400c801d00120c9c0878ac30012049c6ad81a115ba2b2c04182b9049a09bc563824f159e103c56d8ff102ca022c0308035079a183c31980c700120b5429c82891fb1103e00e801900420b547608e9b0c760a821e6c10f158609bc56382b9049e2b3c1268acb0106068456e812700022b4c0108019003a00241d08ad50a720c9e16a8ec118110ae60008ad31fe62b2c7f881a115ba043c561816500c20004569808b018e3304202840d08162b6c56c81c9876e3842041cff103422b741378ac7021e2b0c0008ad3041a081c5678ac9049e3fcc04141a184de2b1c0008ad3057206841378ac7021e2b0c0ff8acf049e3e3c0e441a19f1e0004569826f158e068415ccffd159506860878ac304de2b1c0e48acd049e2b3c0d0867c8393000456983a9021e2b0c0b2808b00c200d430b86a30c2a32441378ac70a1e031c654871b036e3ff40098acb06360cec0258c308343000456983a904de2b1c287810f024e2b0c0b28061006a022c0638a171432093412080e1079a3e3c30a86171952330438d8c910d46103c7fe81b70026068418d864f039109be15c826f1fe2385c565426f824e0ae41938429040608245648acf04de020a214c2b903750c9e0008ad3021e006400e8009072e0ea41d38add15b6082c0df80ab048203841f383e30d790ae67c7810f1586142c28b8add006a000456983a902ca022c03080858c2a1b5c2aa408380022b4c0878ac300c20594063808b1982102c56c840d15b600d430a867f0c1e18cc6af82b902920b5c69840018c5628f4000850b010a09340878ac30116008400c801d0df62b1c1278acf159a0c9c041816d02ca03ec56d8ac507660b8c06e80df1ba2380c5648acb033e07040d98c9f0bee1c340294327821e2b0c04286fb158e2b341278acf0c5628f419380010a160934045800918ba10a4336c7c5159510a60878ac3010a2b341278acf05c60004336851d076a022c7f883270a1618ac51e81c11b162b240878ac3010a093c5678c5d049a008400c801d00120b2c6e88e9b158a0cc403084288cdb022c7f883270002142c3158a3d0382362c564810f158602141278acf049a2b7464e8fed0cda018416b8ffe993b40d456e466d9fe23fb4112800b196219b262ec1ff040a2b2c5648ff10382362a37dc51b000118ae1aa80568a432b5c1ce8ada864f000456b8109873e041e28a8adc80032b5c010810906660cec19c810f1586006400e870500022b6c20b8327147a3794083808902d605945678ac51c062b2c5688eeb0c021aec1ee83c906e6393c59443dd8ac615946a68adc857b00a4382890907922b541b98e4e820f0084084833900022b6c20b810f064e28f46f28705080a2b0c063810718a217f415e43278042042462e40018e0a00840848333021e2b0c0b6839d00020d5451e400180420424199833b067210140878ac30116031c1938107195a31440008f6e864f00840848333021e1bea086c29715910426042824d021e2b0c0548097037e2b1c1278acf1bd22b32082cad11dd628f2042c10f1586022c0638021010a0e5c1d983ad15b62b5456b816d00ca1c14660840508122b6408283510669041604283b315b6043c561839702da2b5c38280c701160eb456a80651982102456c8405064e2b342de84830902140c1ee8400810b2b5c01080850666142c198810f01161c140828adb082e2b6461b8a3d0a4204246f2834f159618ac628810d192217f4563804f000a06da290c021010a0cc40828adb082e043c0848c511bca17f430641058e0a008404283330a160cc41f18405021e2b0c04580c702da0e7466080611cea2b1456380dd0a410216087810518a217f461b8a3d010a2b1c0868acb15ae1bec306cff10579043608681fd0c19021661b8a3d020a31442fe862b19220cec0458423193a2b2c042810c993b043c1a88de5057a2b5a0dac1b500a1108e0e08ccb036b00140d841058676043c5618c9d159e) (ReplayFast.packedGroup 6 0x15943758552808b2b2c0228085158e146c70b408595ae2b2c0228041001207cc042839f07322b7456a820100da02aa042c1f3159601140208009010a2b741008e2b015507be567824f20410216565826f03e22b240f78ad70e0a30dc51e803303ea018c04241f583e22b34565825b03fe0b8411541f383e22b240f78c37147a2b3456b870515960114137803301520e5c1d983b515b62b740f986d902da2b0a0f9c0630c2e1a042a78563045d07c65668acb05d2400a022c32715a609bc61b8a3d00122b5c38283450736011456a8cf70d3a1adc0f88ac900d6343c6858ac703e60ce42b18df1079107ce01e8ac3186e28f40f9871503ea0c5a0f9c16b062d07c6569826f186e28f456b804515aa33dc3508c9103e20e9456381ef1c1e07cc38a83c5849a3fac56143a5839601141d241f18396011456a8ad315ae07c456383a59a4e15020f8c1cb04de30dc51e81ef0e2a2b3412d81ff045501165698ad7073630dc51e83450e0a0c9c1378033000200240368d0b158e01148048339159208c46718acd03fe2b74567825b03e21a74323831d0dfa101408cc24d049e046219cc009163e343a0f9c39b186e28f4382803303962b341708acf04b6093c0f886471c1d0116193800900da342c5638ad304de2b340228c6b05c200f45678ac3049e149413f8786808b15bc56e8ad70ae6174c61b8a3d20062b240f98adb159a0e6c1a2870504de002456882f30ef601146f284fb03350c9e8048f5686370d14803431785ca2b3a137cad72012338c56e9031158e143c569850b04de1c4456a8c37147a2b4415cc3a500520d2c594848c84df0cec8188ac72012338c56e81f7001201041a88ad715a209bc68782b915922b6c0318220857300240208d0f186e28f40148ad70e0a40c4563850b073e0ae40368f850156109c0ff8de519ca013a15ccad7001233f4705426f87660eb456d8ad500ca0886568835115b20cec61b8a3d157a30ba0dbd01d158506d60008f1a821f0e6c19e8cea801b2b4c56381e900721c141cb8097000200247fd8add07620edc56a8adb00ca0be4709800d0c2a1b8465d8c910bee1a7418c901f080e093456c81b506ae28f2006c001001205b45618c37001a28f46ed86a10d463244300810f0369042e70b81b707662b2c1108339080a109c5618de50c1a17dc311810a84671c14104820304162b3c5648add02d6018c6ee410b837a06ec1268209021605ac5674221836e2b641a7870505e20bf45688ad507323b9c56e85651fb506de1a88dd4835310e438f41a3838207a47f88001001217ec323805308463794087c24d022104260e081e91fe200cc2858c9502121b82080cad100520d3c0e083dd12122b54045c6010d7617fc33785f70c460d3c21c81c103d23fc400487111f0a101456884d915b6109c5618083159e0f7411282d7011604046ae8e08820302240b282bd1589022e01485f7193e17e41a781c103d23fc40198a17143208141068ac915ba018c645839f0dc2088408081a281072b0c0b58d02802b2b641a38caf037a2b3c1318ac31bca102c0b58c0c801f044c088841508423cea006c0010012354a000c00115a63fcc56b8083001e2b74193800d15b63e3c00a83c5158e0004569810f158600d40458019003a30dc7498e13147a2b2c6a281a90d421a8c6488601084603ec02941a980022b4c70980151fde0c62041c00f15ba0f14563800d15b6006400e8c371d2628f40e08aca801f020c0d48acb15ae00540878ac3078a2b1c7c7808b00022b4c287800f159e0b940628e13046238342b18fe90d4106a60008ad3078a3ff45634083802a0f14563800115a6043c561808b1f1e020c56e850f001e2b3c0ff8acb20462b5a041c015078a2b1c0878ac30116031c1068207159e2b240b5824f1a3100567c7800115a6043c561840b15b210141e28ac7001a2b6c00c801d002a05ac5678c3709fe072451e8add01062b5c7fa8acb1bfe0b9472b40838152384200ac3c5158e00045698015159e020c0ff820d15963ff456e4083880a0f340878ac3078a2b1c0d48acd01fe093400a8acf00022b4c2058ad9006a022c0048cbb0bf606dc041866d038209ba041c3c5158e020c562808b1b1608cc56441b7835a0c54029826e83530004569810f1586102c56c8405001a2b6c15c81c915b900560008ad3021e2b0c2058ad9080a0f1456380350116031c12782b915ba0c9c65d860f195217ec32381b7062a0c5c00a81b504dd00561e28ac7021e2b0c01a80c703520054023826e836f043c561808b018e32a401a8cbb0c8e1a741e28ac700022b4c38d81b700260c6c025826e85730ae41e28ac700022b4c0878ac3006a022c28783cd19761a743238ffd036e2b2c009831b15ae0d1462d8a3c879b003456d8083158a006400e800900ca2b541d784970d7a02aa15cc00d15b6020c562800901520ae40328ad5092e13ba15cc3cd159602541e28ac7021e2b0c01a808b1976191c15c8add040e2b243358c8a879b0f14563800115a6043c5618035011608040fd8add1592143c0318c8d1c1d0f161e683c5021e2b0c1048acf02d638b21e2c00d15b60f341018ac900c6022c0fe8acb1fe2043c561803504122b3c0b586170d56103c05480c70012344c1e2440f81062b140008ad3090e125c7448ad4879b020c56280df0042006400e81b91e72))) (q (q (ReplayFast.packedGroup 6 0x2b6c7f98ad301120004561800d015a30dc51e8acb0382404c32584171bc9001e7f98ad3186e28f41ce839f15b62b7428f810a800b003404a81bb20362b5c56e839b0a3e2b4a001c007202e003c0068c37147a095c0808007186e28f40008ac300062b34171800f001a02b40198c9f000a1b8400a816519162b1456482971a8d0016031806100162b245628a570361000e003800305c62b32001c0451596003c00380011586003404a8c37147a0024042800302ca05b45628adb04ae00142fb8601193e1aec0298ad31fea2b74626824d05a2322c0864053801a0004561825702da2b6c0b28ac5001e001c61b8a3d00a62b4415e8565020e0f72029c00d04ae30dc4338a3c800b003412b80ad186e0412001c0451596003c0008ac3001a02b404b8c37147a00cc3708cbb1912000c2fb8647000a101402981b306760c54285833715a502160008ac3001a02b461b8a3d00c601840438ac9158a295c3254045818a0032007c00d186e28f40e08044800f00340228007011600340568c37147a00cc0008ac3159e05ac04286e10bee003c5684085800e2b3c0008ac3001a02540058ad10116003c2fb8c9f010a093c0d8408b801a025461b8a3d038202160dc8ac6801f003461b8a3d0212095a003cacf000e2b1c0078ad080a313fc18f400f801a003c022c0c51595003e0228061158a019456a80631592003412b80510d32003404a8e1b1cb2003a028cc37147a0d2c00680970d66386c56685170b4a096456e858b1a3e12641b98ed8808b0004561816b001a02b404a8c37147a00cc65d869d15ae2b4472c81bb001f2b4c285810e800f09340008ac3159e05ac00680ad186e28f412b80c515960704568802902120d2c30885f70016327c0d84001801a03140da800115a6107c56c8c37147a001c1a78ad6800f06d40008ad3084e2b6c20f8ad9186e28f4565800f158e070400680ad03461adc56b839d09e60f1c1e58df10aca2b4456a8add021214540454001836a101400385f70d320114565800f158e07a461b8a3d0382327c0008ad707360c6400981b1049a34e2022cc37202a28f2003c0010012044461b8a3d1596003c56381c1036a101400680ad049a001c56d841b15b20d1c3098050800f07a461b8a3d038200341d382571c260c6c21180071ae21932007c00100124014088400d801a2b4c0aa800f07662af456d400f82aa2b5c0068ad30082003c5638045186e28f4004819f158605ac0b2816d159e2b1456d8ddf00d230fc5648add0aca021400a8de50cd213fc68d4085801a2b4c61b8a3d008a003c56381c102aa067c561816b159e00240208ddf1592021409585f7193e322c08187e2833f02140da412b95ae30dc51e8045001e2b1c0e0812a810b30dc51e8045001e2b1c0e08ad7001200345698041033e2b3c6ef8ac9010a142c6538c9f020317dc0954085833e2b3c0aa8ad7001a2b4c61b8a3d008a003c56381c11fe20214561816d15b6105c56c8de5069e04040294085833e2b3c2028ad7010a0034569800f158e01147f88c37147a107c2138ad915b606a41a784f31faa068c56a86b71be20f1a0cfc155001a2b4c0b5816f036d055656b8085001a2b4c0208045001e2b1c0f48c37147a07047f88001001205545648ad100520d2c08486110bee01940058c9f15aa06c41d6824d1bbe07ba0aacad7010a01140078ac703d230dc51e81c11fe200cc0318cbb0bf604ae568810980520d2c803408595ae3f9456d8045001e2b1c0f48ff1186e28f40e080850212020c567800d15a601041cf839915ba2b540368c3e821314840068ad3082e2b4456b8c37147a00a4044800d15a601140078ac703820e641a5900715aa17dc0848f84810b003456980010012044c2138520802b0934000800901f64082006cad7062601140078ac703d230dc51e81c11fe200247fa800d068a0e6c56e84950a160054564806b040e02ac01e8ac3010a1c8401986e1197618446a285f70c8e001402980ff036102160b58155159d00560078ac7186e28f402281c103d20e6c7f88345092a142c7fa8add06260034000819f002a2b3c106808502aa2b0c6b5806900da2b1456a816905f22b6c67381a30cba1aa40e6812b06c10556000800902ca05b45628adb1a9a15b42e981550233124c0a04085801e2b1c0cf8063073630dc51e8345008a07a40e08ff10066000400486e1197635142fb8647080a014c0d880ff1ee100560078ac7033e018c1cd8c37147a0d1402281e903823fc401980010012005465d8d450c8e101408c81b0802b0e6c61b8a3d068a01140078ac703d20704000800902d62b0c00a81b10c9a327c2fb8ccb000e044c2028d70802b05ac1e2400f808a30dc51e808503ca082c56e8ad7073e15940f88ad30dd6003c2858552801f30dc51e80451fe202140f2820b15ba080c5648ad703e22b4c107800f073e018c0048acd002a16f429b8cb30aea14140cd41f1801e2b5c042820b15ba30dc51e851b15a21c4415c8ad4801f02140f2820315922b5c03181f1001e2b4a0f8cc37147a146c110810b15b5003e5688c37147a2b34042820b15ba0cec56b839f015200cc18982f306b2003c0de8263158608cc34e8319080a10347088ada801f30dc51e80330002002428586f9001e1a741198ac2810b2b5c0228c37147a3964569839b0376142c28b8add03da) (ReplayFast.packedGroup 6 0xdd4003431d87520c723bdc5a708661624725464f8b2a193a3a8c39906ee0f1c6698076820716ac081473588e6130c201412b85e61cd2081c12b02051cd601c83a919711c8625184ce8e3f07c42c5422381721594111471d86021b4212dcae504b62b9c1bf8b588e37236c44e821d11551c56015814b1bc513be1db84ee8e1b0e7c2b283ca8e0b19b41ee46fd9836162a258c4b110911bee2e1896e8df32c6454746eb8c4e36346bf46d780d639fa361c06119551b062048158827f05ec14a813e8d5702bc74146a189a626ba312c4b9096a21ba30fc61f0c4a1ffc21f87fc8c4b110422c893c8c3f1fec49a844d127118461cf8e96860b27b42298a0e841f0b347608dbe800b092c11e8c7b1a72187c58d8b0300562d1406483051e4a083c5d980c5000a2e1c350861117a2360c3128c9301da052c5b781710d811a8662d810c841f2c6c581802b168a0c14792820f0d423a140e88c67170e02540528bd1049e1b0c5b7814b0dae1aac0ca86d98bbe0bba36bc0c91a823282361c3050d83361c12546a196062c6c1828f25174e1a840a58b6f1eee037412546ab998e0432350c1d301622c6c0158b45019201cc303861d01da30dc086461f860a3afa30dcf2518f60b32182cc37060917d66298158860b1a8458d8a95004e31ec0a48f25168a043406483050bea03b45b786190c3e188c31885fd0c362e1c66e8cbd17a237845d9461b990a3e2c5e88d5f174d0c1658d802702920324076861f0bfa18743038619006631ec79281531606017c057861500ea1aac5d98bdb1bee1b3c1828ba71c4a2e1a2fac24b047a162463d81491636063c0c28111168a03243618b6f02a62c0c01580ed0c32187c31185fd186e2a5430d86c10c2a2f442fa8fad17d210147ce847c8d871b0c61b8a948d872c6c0648c7b0292009c07686190c3e188c31885fd0d822f4466e8d5f170e3e2c5d346c185ca2ecc65e8c85170d186e5818a95015e2c6c0158149067634e454a8b1b168a0434064861a8d570324058802b01da186430e86230c0e01cc0e98ba71d0a319c5c38d8317a11a861258c7b047a34e2340c23d083e3a1a2fac34d17b517ce12c8522851f0a3c2f985f48cff05f40a14677856219dc147467d878215aa337c3b106e119b62af853a8cd70f5c6e14669942a237c10f8992851f0ac41474667910612cc4f2465d81ba0512327c597127d19361e082908c971514361464789523f2231dc2851af118ae1cf8d1e8c530dd48134627873640fa30ac0af1f21184e0128f468c2307fc64c411d823a3dd2307c4071cc518362348db4802f007c00b45ff897a366a2f1c15b0101080e0a8820282f3017c575414782f2051a2e8c01f1be9173e01c8d72848309047a2438789660e1a2cdc5471e0115ce1548ecc8087010c52a44498a8a3c2a1b2c4bf06c910f6224843c8ae312c46ce43b58a7614fc1da8e78868f3114209871882b305947c9411982fa03440ac8118867f16147304087810e2ffc1a3833e810f021c2b8834d06922ac22b8cbfb069e2a92043c08717f915a639a8bde871b13141c645678bb63aea2aac45f1d2232022a9c4b11f99153e28485e28a830d446034521899639ca0e3c1ad038d147e2ca8c5e836b150c0da44fb9bda16ba0abc58f02ad136622a8ef0892b0ab42a285e688770aac7544087810e3012214c5451301108e15680710972307c0f144158a8e3ef2207c53100350f7629f853b040e15821e7c6670b9e268c412844b13b50f3621980cf085908267c581bf04120a6a1e2cf8b1b2a0a84104817b05a50e961668bac86c30e6c1e44339805a0c347c68074864f1114738431b938226dc22289ae862f0f3c2ca8da685c315c42e942bd8a2e244a15cc2ad054e239a137c12b0ea21cea131caa906ee2a9a12dcae516a109666ba833084af02546b14233856225e2115c0cb1a7d088618d839b14a1082e06a8ea4840703440b8814083fb08f408a41f59aea0cd20f9c4a7110907c61f383e5004507be0e88207155d06de2e182a7199906d61e085668367176c60e41b18ab635520d1c1a30361048e2d981230c5e1c220d8c593140206c40d388d3105e14a44d98461009616cc3838655038906c62c98a010b2a27bc2c88523065a1f042cb89430f7e08e40118597128616547a089ee8347164c50081a30aae280a0d4c2391c95068e2a588d30b2e250c11c859513de39244f0882f08b216cc38385ef034615a410d891083471514488419f847209fc1778e1904e9055e25b80e90d8104ae3d7812b08b2117c4ed415580da0ebc6fe412b8f5e27c43d7845313bd04365a28b1b02362a52085c4d313ed04260b88fa08207040c4188827087620b2083c23f1829041658e8105161a04845304105823e047452941038206166c412410388a23a2a080cee70a79022e05281ba810f2ffc1a58ab2810b05c40ca40838a9614f2029c0f31ddd01161b4853e802b305c7ce400f8ba20e32006c39d02de1b82005c20d1c0100260688156800f12244e4400583fa1b3c7bd822a800715841d8853e800300340628acb201a000400680ad186e28f40018ff315a60024002825720260e741cf800715b62b74563841701062b347d98ace800b002c5658c37147a070456380050005002e0018ff315a6003404b901b15ba14542b78c2c801300340628003049a00145638ad7073a)) (q (ReplayFast.packedGroup 6 0x8a131cfd10f5217044d981f704aa26dc4df83eb038e267c1e0825d890a28ea12ac5c11366095425d85010ba509562e089b3097609547e887a90b8226cc29e82970462127212ac5c1136612ec7e887a90b8226cc11d82310936162c1b685131a4108c600c81f083ef00640f88dac838f12fc1b480451816127a0d5c4970bc903be00c81f11efa008a075c17102a2064a051c25d1f1502861728c6c813f10343754091819e044a01fcf43022500f61318a468033028400c828501de1e9c00c8785007a0064051803f08f2242405080190bb238ec73680a10032176404f80911cd6065201fc0a10032176471d852d007e39ec5c4403d9d5603ac01e873c81d700643c2878c807b03fc00c852d0f961d5c01f803d0e5903961a08b928147028c050843900320a0c268857b01ca17642df858704961f1c04f80910e7a114c223819501ee1eb2072c019050a0282051c0a100320a1421c82dc809307dc355404185e60c3201dc4c3090100c62bb857d1b4d00663ab8eab0e7a00ec00c87810f8e010419387010d7e111420280310092028c23f80e50f061dfc260876481cb00f407f8b470ede1dca051c09f012229fa024c3270e121b7c37f86c7088a134c1ea8c8118d2147c3a084cb0efd00ee00c8405008200c43c087c70142028c04f803f007a00ec39d878b01fe01243de84e709a629ac5a48b3903820ba459f40498f8e1cec2238405097a13043d8847f04621d0a00cc7d3008200c425287810f8e024400c873d0f721e3422f8597184a1c0438486bf0d061b7c07284d10af611a43d980eb0f7e12fc260807f0f5603e4024874481d7117c3238745099a1eac298877708921f3a072c45f094a31846408745099a132c26087ab0f661efc1e88a7706ea122a024c0e909f238d40004041814209fc7348f530fa6028413f8e671ef600c43c087c7088a038c3e58c7d0e021afc6e587b307f20102018c04900621e0404f809112720652020c04100760d62024ca59014100c63c0809f0122065402480310f1a028401f803d04fe0cfc7aa4031809200c405087810146027c137847f09da03947368fb10f19039605088e705d22fb2024c7810f8e0394024824d0fa617343d940498f02039423f826f0062012473640e58e7a00c43c087c701421f4c2cb87b318be13446d487bf0b62038c52c8f248093028401f803b02720b6c78c82e512e500c639e87b30f021f4c01887c7095e117c050878d009213dc6cf80e31ef501260508041007e00f426880490596169c6db82e30e6101260508041007a11fc3dc827f1ec100c63c087c7095e1f4c22f858d0b2e306462f87010e0e1bfc38486bf0caa19c436f84f9073a1e542e18235035603940758031009103ae07d816f04a90396020803b08fe0d62018c727067600c41e88e2914ee160c07280eb038e14a43e541c785ee14242a783c3193501262028727073a1344020803d00621efc26e83df0daa10dc04685a3009202e40e387ca835708d40d582b704a51e0605085df0ba6010401d850306b11df6534824f15411dce01e803b0efa29a23b7c2e901410b7639e80a1007a00ec0828019031e177c6e380f8846300f400c80ff01d203e458740a184621e042de87d304621e042de80a111b60abc21c80ef0f3216cc385868d05ba1dbc3d3475f897636ba376c4bd1b71028605082310eae1e042de843901de1e6429887a50b661c2c3468cd90ebd02863e5875704621e042de84390f321f3c10f80a105ba1a1434386890cc21c0c2f78c7d0ee6192e376864b0107072c04140a18f3208c43c085bd0f9e00f405082870472028c01f82af04fa158429e81cb10de1dcc1fe8f1f0dd921be3ab87810b221e6410f84391d460aa43bb47818e7a08c40508eab0f020924636876f007a00ec54687899e1e2c5a3c0c73d0462028401e824918da1e043c487ff8242047c5854789807a00ec3e147819d561dbe3ab8799042e087c298876e8efb00fc01e8f9516791da61cd83188ecb1ffc3a0475d81ee209a30fc5c11dd108c6118873c8b9b21bc62f42db84763c8a165c041007e00f419f8db6846308c43e985cd05b6093404f809103260b2c0a8879901420b4c2f2898101fe1ee22e6c09f0122066c75580410076173216dc09f0122066c755804100760b6c2e6c46d06b10b6e04f80910596038c0cd893f04621e6401f803d0c3e09cc73482af0b220b6c22c844d0f590b6e2d687010e161afc34682db1be617343b28fcb0ed1187e43787810efe187c2d687010e161afc3468fcb096a1df40d9875d07fa1e22165c09f0122066c755803d007604147928c7b08da1e343cc8231013e028416587d30076260437c80ff12c9260663a8794927f3aac04f8091007a00ec0cd819308e603dc082493981ee38e47ce42318f0a3aac0508535012208c43cc809f007e00f416987cf0f1a1d5c10f8e40926b33243d149138986141a484c4790505239e01f803b1739236e01f803d050e08e47d348858b160a640e8486f8b2a165c3c04867854a0a9c42b48498a7614fc103c20703a1209e2658402904b150c71e47ff896e03a47e547fd862a2eba3fdc3770de118fe034863e8fc71f8c58180b915ed1f8e05880b31765001e0038b3c8f8b0dfc016833d05e6043c7d7830e820f125c083829b059d1ebe48d8787842e2642003cbc517822f2c5e38bc916d2) (ReplayFast.packedGroup 6 0xef44ea410b8216280a392c74f0e4921be0548cbe90c730cc1254853952e0d045f0484f84763c941fbc3f70b15211e5a58b450aca2cea421c883095a278241fc8530972240241ec8470952211241dc1ad145520a625e8e72841f0f4410780228fa7130c73947cf865a121421647cb8b0e1f1e242877a841f04d40ba820e8f7f32147c58d948f7b07045d647b981d212dc0188f968f670a8c15488e28f6323b415289548f5b161c3bd8323067d15f62a384b5061215f23d5c2ab0552214a147c2a3051d07de57481f68e2b02cc38a470d81721c3200ace31002918460f6861084430d14110422b824208aa245ced509151e9e76a8f78870f151c1c347a59c560a4a08acf811d3204523abc8ef055a21922bcc75710d60ab447a454f8b0a153a291c5a3067e0cb42914403983636fa0abcccd0af2165c400893b02ae21721fdc3fb08061e661ed86aa89bf0a9444f42a7854e20f4156889488db11b426f479587b6008a00ac0f70029137e1ef84df1d651e365a0811f151d1e2e2f28d950f0b04cc0e780aa827704ec3c2849f0b123daa3c2c13b09411e0e7b58dbe8f03279c22c88348e831d0441f82a910751dfe4a28451126d1dee2c48ec68eef2524228893a8ee70cfc125476f92b23d6447a47658eca220c25a887c8ecb12dc25c89c6896312c445f84b310851d5e15582a910b11d1622d8cd08e871d0c15182a911c91d0e47882a512ad15f677e83f18afa0fc23a0c2ad0556225a257c4b7095e2232153c2a7054a20ea0c0c0cf030100661ff80190986120a39ecf3101f119461f186508e7725ec2a388f08e630294049822e8e5b15cc457472b8d561002080ce1b02011c9e63f8c348ca3169c328471f8d563dea38cc711071d1bae1eb84368dd33c1c13946dd84723352163c2c7059202aa36bcf5b0bc91b5611c825f19d2044a368c4ed02fa1282131c23f04c60a720a6c2ab0299108e2a384228d5703d4011427d847e0a747ad827c8ce708c4368466b819e09e231fc2411d3918961558f968bff034407c45c986ce003a2e2c5c90b8a21c20e3c1c70c4a26521ecc3a907b117ce0ba8c870329119e233866a8bab12ec6c742b18bc2308a119c2b1123e0ac411989528563257c158893083e307c429d45d19aea1c622e6c4b3199d104609484108b9312b425c89988b8b12ac43645b182e6045a2c1c097014e064a2b9c5730af715ec1bb837515fd15ee5ec837f160100f601e8ab706ea0dfc525457396062f941bc8bda8adb03dc7924551807e09f22a7c5890be5006600c89828a3f006436b451d803218fa27bc0190ef513d600c871e89cf0064725420f8032083a1dac0190769055600c81548417006410541b1803206c225fc0192049002e00c800a802b006400a448b80323efa224c019130d111600c8dd687b3006477043d580323a4a1e8c01918210f0e00c8f4a835300640d443a980322d3a19fc0191e790c9e00c8ec085ef00642e842dd803237fa16dc0191699061e00c818685a700646354299803230a2055c0190155008e00c80228527006460b4283843e09be15582de84c73d6c13b425d850e3c9212ac84f10c60ab447541f1988a148a0e3c4b7096a21b20d5c25f1215055e22c8156827b00642e08fd10f5226cc0d58255038e07c409e826f0a7615b439c41f180323f440d585c113661ea412a81c7097a0f64250836f1d820a8400c85c113663f443d481ab04aa071c25e83d909420db41b78ec10b16315447f899f0ac6170c29c81f11822008c43b8081018e01c450d8a27144628941d481f90aa2059c37486330261095653e856d18e1071e2e089b304aa130443b84bb134e06ac2e3852f1382262c0e3803084ab17044d9825d07ca0f9c12a425d9fa2267c2e089b304ba04f41318fd10b8226cc09c8877024e06ac6d08979134e171c24d84d111fe17546d789b7131615cc6e0872a84bb3f440d58da112f215dc29788bd138216bc385868d11fe3bfc60941f19a86060c25e83d909420db46d081cf052607c472382d283e336bc60141c781d220720d5c0191fa217044d981c703561ea40f8825d06de125c76b425d80320f6425e825d0a7e14ec25081cf1b120edc09e80230ac21474181425d803204e4339836f1dad07c62e089b3035612f414141ab8b8226cc63281ab136e26fc0f889b7133e0f044c5825c835717044d98c650b8226cc25d81ab1b7627020d5c5c113661ea411885c113660b6c26f89af134e10fc4cf84bb1fa2363c4bc84e1038e0b7443b88ff00e206ac4df821d0b8226cc7e885c50b9214fc1ee84a103960a646ec81df1262366433142dd8a0239aa16dc5c1136612ec2e089b305071ea41188fd10b8226cc756849b04c70dbc12ac0190f52008a0e3c1c7030609542e089b31fa20a0c13142cb876e34b2131c25504c5071e12a8fd10b8226cc0e38263936e26fc13181f1933e0f0400c85c113661ea429381f1117a26ec7e88ec5037a24c40d68a2c838f3a040e342639382098c16d82cb04c627042e089b309be26bc226881c8597098c4e082cb05b726dc22f881c859700642e089b30f523f4425d8ead0596269c13785fe8597098c41489c084c709544df8263030613447e889b7138217044d985771b221b7427a899f050712fc1b48a7d008a0edc14b8d2c84c700647e885c113661ea413189a7097a17fc756826f86de))))) (q (q (q (ReplayFast.packedGroup 6 0x225423080c9068a093c05880b315150d161d3839d1561096e29b81bd05c624046598f191ca614740b881410a7202b40638345133e096c01e8365023620721a2c51301ca110c1d181c117860d2c1a28bbc8747157c44a83a302da017c127c599105a07a4660824f0aae2a6a2cccbc3153e07ac67f44618e96296a221c8c5007a0d9408d87e686cb2ca467c8b22822b161c291832d1c9a1baa04fc7e708c2117446a401980ae00640c78019022a027c23e82851271045600c8599013f006404f82850bb216fc2c3824b02ba3722082cb5b16aa29a204fc09f020a3dec29b81151e0e169417386dc822b3dec6e78018820b00643ae818f13c616c471583c3020a3f741b28c45088504162f480190eba063c73e85b1022a278c04f8bdd152e2d1c43e8be90c9a21c408d892b0b5a041438085e30d7e2c147e5837f132d17a600c85b10eba063c49b45b185d6006461185d30bd2027c00c875d031e278c26082490b62193427286a1157e2d7c08d8b2c8c9b203c40c881b102e1f842cd87ea8bd3027c29b8519010d16d64de899d078226d22ccc18f0905027e00c80498a5e006a00cc0491c560a1404f82490031155e54e833d153d006614980188093015c024444790f60afc18dcf5b04e50a462ab81f08093012404f82910bba3f1c241831b0e7214942218411988a0fde6fc853a852314bc024c09f07ee045471582910a6e1e9428c86d906060d9c1b7835b01020af46e285370a32142c3d2848306361b5c043866d0c9a091c7f1812b12e6012215ecf8b057a14f2148c3f71c56027c08a85d90b3224bc29387a50102372439c86d90986316419b830306b6104436b85bf1062310c35085b5120204ac10185610bd222dc45988b9115e22d41e08447052116d63f5880f1d7a1f62208c09f07ee149c71586d90f4a17646e484c318b20cdc181835b0b32129439c892f022a10e42da83f90b16213c32e812b187a00142b4872f0c9a10441e088b710e626a44ae89b111f6086c0948b2e8823249c4cd895b10da265c20889988c9b206440788171026193440a46fd818a35921fbc09f07ee08e429b87a51bb10fde11c8f7b18ee16841fb451394c61c945338a648887139404385128637110c18d46d9867e220a221ced108851b5e71c83fe823f2aac527837f157501262ad86d7023e2d0c571804916951b5e5828be100922fba2adcb89023e2cd22accd2910a508961128a79069a2e4a112c34f069229d204fc057013e089413f82851c56091417182e9090210f465985590ab6155c15e8df90b5213d4043858b1a5e1b5c0e88f1902e21bf236bc56305ae14fc1808ed9004634ec06d86a117f22d7c5d0824f1ea1089604f85dd044a3dec79286d705de05d44b382d48daf08947928f03013d11066fb853c844b027c2ee80f9003a110417781751966155c7738d7d0362064423e80870449110611480f90a5e14944ac80d11e6237dc43d85a88583163c2114003800614f204fc09f058209fc14282490f7e14dc240843d0a1606ac28c8f1902563944043844112aa19b65558abb15661f145274519988a145429d4441827a206c40c87eb0fb220444958545055a12dc66741ab83561b5a160c09f1e4a0b0429b8481087a24a439e87bf0a3204ac4b989568583027c79285271b92040416088ef125203e439e802101a216d419a812b194a021c2208539103a089427e88bd0bd3021c4b9866d15322a145488a6d15261f8c39782150bd119b608f88470e5d08961e78224888304ac1c7881d0ae622bc4ca8997088225ca160cd950a7a0b04001455f955a1ccc55a45138d422fb2095c0c51d19027e4b288bf0a6e142c24086d904fe092412282eb05c610f42e984a5013e07447428095014a07942af866d120207c42f58c2b022e311425d8591010e050c598851312aa293c5558a8d15662b0402f80b10255144e40c87eb0fb2200c40d8545036d027e715853f0a7a2604622855d0a2e144c7f1802309ea036c06f8d2f1db234ec1c588db013e1a845fc8bcb17422ddc5af8bab0382215236cc8bf090214dc4b288ef087a260c29e81d118ce1b6448049838a2e144c4b9873d020a1f9a4c0c53f0a7a0c047f148bf92ca0a142ec82ef02ea22fc63b85bf0b3a21bc16a8d21040a14f245fc5d912ca0a1445f82ee92cb03146fb89599aca14f24abc087117925563c488bc813f2aec5468aab14d2293c5418ab3013e2afa3c4c95303821e224a9cb1502362cda37ec5a911e21bf2026c897129207a402649499efe2f224a2ca7b172a0d2c5cf493f86962e1a49bc9e31bf5027e0e9809e844b25cc45e404d816a07041128c970099239e5ea8b49049e2e2a072c0e517ad236e47380870042236a497c6cf190a0bba496c6cf190a34aa494cf7b0bfe21ea484c02101f1096628c825892030254052819491e3342411d84f491df045411c886291cf3164198808691cb0314471c195014a08ba46dc5191aea311c12c46a193661a844db48bf88fa140c5b540e581ca0d2c1a28b9081cb03945cb4897804e00940004895948e293419e8a4890630cdc043482d950e0cf4544472586960d045ab45698ad21c945f58a94888720c422e8443105920c6418844b13e11cbe4dc8819125a26ac39788b88217042c50648838d56092a43ec81b135a0454793892e90a7214c5ee4871902224a407f89a08e9f) (q (ReplayFast.packedGroup 6 0x67e0bd833e8323074400141839c56139a0bdc3670a7d057633c849c82af0c1441c406785861792021ca0f140a134c4fc40199dba16ba005c0570016063c00580490016055c7bd80190b4e010c3f881a900ce17640cf815d16d5019e71085a70472262c24285371eaa019c043851b084a09e2033c06700d62ea43b041578016063c00580491c56002c02183c300320a640ab823b1e3a162c2cf853682af010c0ab85d90a4e04ac1778c6710de348429e4179848e162a0abce2b0016010c1e18019053224e429b80210b461f3a08ac6f91681002e08a85df0086055c17780190016169c11c8f7b02f209e437b8fcf0e7905e600c823908ce218a0abc0190016169c08a85df05ca067a005c1150bbe010c00c800b02f20bbc0c8818902ae174c28184fd0aea12fc2174179822a002c2ef8043003238ac0c482d302ae138c2e985031f5210bc19580f0801704542ef8043003211bc715818305de06440bc8f25049624bc437800b02f5060e71581790086092c08a80190d9e11bc062822f040205ee291853682f3091c7158115008600640a2846f0a6d04560218019022a17642cf85f102f21cf47bd4179822a14bc02181150bb2006471582990b3e089c2c5411f9c56051208ac019023e04540218179044a17740c182ef02ea05ec388823d097e15d211ec0bd071d08a643382b910bd089629b817b9c5605e40218019065a05ec3b9418382f204540218e2b0306092c03d823d071e0bf40114183822a05e4715817b0e2201ec1c7417b8032168c12d417982f204540218019044a1774638817b05de08a40c1824e84531774726857482f705e40218019049e010c0bc8225048e00641148c2b02f5096e12382990b15093e3e5824a844b38ac29b801902f2010c12782250495093e00c85a30f8d08962d1820b090a0f320d8c2471ae905e608a81790992368429b4179803205e45ae41158032045408fcf7b0362169c39e4115823e010c08a822500321764711880d044f08ec2f988e505dd089608a85d90032010c2cf85f1023e0894177890102ea0b5439e8f24844b00642cf85d90be2388414c858b1b9208f419f84cf0f42124469c8436822b047c29b8227008600642d181150496162411e8224822b045408f8019048e38840a24227823e14dc02181150d9e047c113824b0032388437e8522844f00640bcc2471f9d045608f8537008605e4125823d0b0e162408a822580321214216832d043338ac0114179823e14dc00c85a30e7a045608f81791c5614dc021824b047a00641eb802308021bb4695892d1a7204520bcc2470032047c7e78536823f14bc08f822918ae05e20c1cd3d1dd905ee2428863085d05e608f8227045238ac05581790bba006410c817b02e20b742f28df70532174c127872082f7086408f8227045238ac055817900320ea40c1817b044a3f042678da0844b319c1274219823e38ac0bc8019044e08a40558173090a0b74217417998b2047c021801907ae08a4715822701560864792824b1bee161c112824f00863c940bc424f8f6e1c42112c17305ba10da10cc11f044e08a471580ab02e600642ee821902e20b742f28d4302f210d42e983f9085d0866172811e82f337dc29f411f8032047c2428179036308e472441798086177417785f30086177408f84851e4a0fe42e9411f8bba010c1778175032a023c4808019023e3dec11c85a702f230cc1358fa282f3169c13c8e5909ed047e2ee804305de05d4480811f05a9055e69e8cec823f177402182ef02ea06540478c5912020b6c00c823b1e4a192414c8c85196605e40ab81b1023e0416082822503822a541a48a908363027c396415792e6055a0bcc1750e2614e42178c09092e31220abcdfb0e59047e2b9899d101e117c4cd4105820a047c1a6834f177d047e5458349150d04164a48a8c8087010c0828e2b050a006412281450a6d0416142801a81cb0f5c3a4404385d2010a026cbf706962fca021c0191c560914124804316ba0a1413f8d3b028a2c8429b85dd18e23164659804d187230ac2f58719085d013617181bd13162c842028093015a02f4275838f0e2214e4043842f1b0a05e402688bd11fe070457981d316f5013652e8a7114f62a0c527827b1541010e0218191003206241228e2b050a051429b81b11965010e13f890103720bac17180e510f20a144c5848504920914715801905ae02040a285d30a6e133c2b183df09ea010c09e88bd009a047c21581050f12203c3f5881b0fb2151c1568156820b041453d411f920206e4202842f1b0a30e47ae80ad03a2047c0bc81c116c62e645c78b9f07462dea0bccbc917762f145b483a31749047e08f899e809b124c2488f191e7d010e043894508561c4c021810500960132082c11f14ba1df442d87f901d224ca021c105128a05e4026804302360d944504179823e1df445041458d623c7401140f18e22396c29d40e580320f5c122858b010209fc7e781bd07d6092414284050a6e17747578db50dda203420c842104b63cfc1b88021028a0b8c4808b3103a205e4072881d117a267c47f80f10432046c1a2800084330d1456f81c115c103c6078824f04320d145228a49147e29041d1c39b0b9d0d160388876849f2a1c1bf8a4281e32a2c52681d31501039628980e5049e225c1a2811b019203c21a2c753164a0d04593424f8abe) (ReplayFast.packedGroup 6 0x1acc5bc86c3001a07445b0829716fd0f365c383cd17120d3c0608a7287c303145be43df817a2bba1e6cb8717020f2e1a5805b14e50efe5c38b83067a2e021c1ccdf0703074c165c53916f101de03b807503a605247028b78857f106c59a413793a20f3409b82cb1e2d0a3e78a840e826f27441e684a51e2e04dc32f84188377168414082390ce6162c1ef81ba84af14b40054137826e0f9c59940e18b06095c28e865b01c109962a28def1e2230820f4ca331f4906ce15f8dcd0366169c7bd827f1c361ba20d9cdcd047e0afc13f8e1b04e901361df8904806f176c283804d0a6200dc2958c79001625e42638877097606cc45e8931136626ec147895e8367002c11d863b0806092a01bc531009a00dc4e0404d8676002c01b85db0a0e244c02b83e10d5e15bc69380870cba06a40d98245048e08ec30d804d020a237a0d9c33b010e301c010800b050e131c71b40b18a62002a01bc5db122600dc2988822806f15bc2ed8507098e159c2d584bb122600dc19d80570d5e021c32e8c07086a06a479f867912123c9201bc5310bb6141c26385671a4e020425d89130ac613c400580570b661c0438386bf0caa0e0412482450d920e0c36781b3151a07145278abf016207a401b805f073a0f2c35986c30dc229c40b68ea114d106ce2ed8507098e159c02b86cf01020e0412485ab0976158c2788d170daa070457e8bcb073a0f2c35b86b50bf6181430a87890b0619e4750826503662da236ac5670bb6141c26380811a2e015c3678381049216ac25d856309e22e84579839d07961adc35a85fb0c0a18543c485830cf23a841328b63036706cc38a8ab88d9f2e7c5e481c115750e0e09e88af1162210445a88a71d3e29dc1be838316110e0609e8be9160a25cc4578841114e0e0474f46c980022cb45958a5d162e0e74059889707961adc2fd8ccb162a095c68e46af803e301c04343e1810e19746038e230b3e00841f0843102e635dc08844f9896613e2223c18b01550a6611f86af053217a422342998b4a08fc35782bf04fe162c14c8262888f09fc0d484468d8b1514782456d9e26100c2b646a18502100a331c6530cc51a1e2d78593137513f644b804e82af13f40ab467980160a1a25fc5250a621c4209dc9ff128206b446840498a620122026c04d097e3b4a03cc2cb09820da4740813b00f119de29f85b503a119ae298852907ba025c19285eb071d199e0e584288cbb14546fc465187320dd43874361867a0d82326c64d0fd2087c10b87f281d703ac779464d8436085c404440380160a1c29384028c7712ec1018ef28807002c14384030c9a092431d464d88060264005808f032519260058196836706cc4e1875f06e116e64e183708807002c143852f0806002c1438f330b6e16e412284f50b16308c72b863e8807002c143852f048a002c14385b70b72162c27a85d30806095c0c844038806029c31f84c5032d18fe76c83dc87ff0a4c1ff45178b0a145a1d3cb83074e2e2a30fc423133917ce3f287dd043a1f7a211c87511fa085c211408b8b4208e40458c7a8be314a47c28531057240ac29d45e99c361bdc14d45778aee1cea2efc6fb05aa08fc72345dd8a8a387c78243b5875a0ed2067c5a5019d147e2e188e883773a7437b81bb04ee0294089408b81161bdc3358e9c811709dc13a808b012109ce139851e8b9f0dac364451f9e5e3b6a0aecf5b02b9145e2c4863e84f309e4505874f1379033e75c80cf1d39099e7d7804081ab169411c896b10c6035475c82770a2e146c13343918e3a3e6a03cc3910a7614fc03c851e8b930d9c01144fd89fa3b7a192c3631fb90ae619282b8859713341b48a7d1d0204e409d82ca8487361408882430539171e2e088d28a27163434286870a261b9a25bc83f096a12dc42845b1804219420ffc17f03fd00c62e38030800f10bc00341ff8daa242a050c1ff014103be2d880ee8b6b02a438244ed9ed613b22d8c06900da127a1f8c4b508aa0c241f845578aae24122ccc0b30ea115de2a2854311d915d64128ef70a963d3a1f8c58d07e21c042d685770d890fc635f83f08abf02a4641427382e609ca2abc5470a86246a291c5c311491466462861f11a5144e2bb8e7687e30fc437344fd88a23c8227dc0931d9d13de42588c300e222720eec21b03b911862a2846080a7130409b805289c70a8c33b43a3889e0e8c66744cf8e121b7c2a944bf848a25ca257c5290a3110b6216889b0a8e2302160c8cb11861c6c44e82c11095124e41e84ad096e2322248c07115d90a3e094828e88c3086c27d44438842240c2a18918885b15142a18898870b0e144e0442b8586008a210c5470a8a275208fc523023d082e011820b019e10c218dc31b05390b0e11882c2883305ec01143f9814a18da1e6c4af0ccd0d1642184b706890e8e2c985970efd080668482010d550b562e08a04847b08f4479823d05a907de09c878303ed0d966c28dbf02fe0a7208ccf6b023236fa194c58706521dea1a2c4a911110cb64e584b513bd0c163888f3e83df04e426083e506de12820bdc1ef02f50bbe3d987b085cb27ac2a2890c85ab0aac42b42c386de0c0a15cc2fd06420f7213dc86112c201c44744279939e16d212dc7ab0ead093e3c68bd2847b0ab41548868844f170c4b64225852638ca026c04d1541067e11d833f03de067a100c5c91ac1))) (q (ReplayFast.packedGroup 6 0x54c0af8b1316c2032c07e8a731c8602dc08d8121166a2e240b98107033604fc5c082f301b62e2c0ae8b7f02ce0c6420281170a2e09cc200847e82cf018434d869d0c6632ec6ee812f03ca2e3424482db07622e120aec15f16d5036e0b980da827f05cc0b48b8b01b7339c20d80db02ba1392083c0a102b62c4c07e8a7302422e240af8d3481fb349405040d38142349405080d3194a2c4a06cc00b1735034e5398b810236048459a8b8902e6107c1a88f5b16c2045c28b834b188a35445c283b31716128c24489b281432e0401a80a106760d2c062c05914e50286577837f015a031406c80a101a503660508b7f017a29cc019837f0166017c01a80d90292352c301860b0d1e1aec1e48563045e1cc40f281fb0dc200340b58167171618a459a8b61170a035c0838d8481b302845bf80bd14e600cc1bf80b300be00d475a80d90d6a1acc35d86a701fa04fc11781e50dc200340b58167171618a459a8b6114de2e1209fc189017a02cc02f82d3027e2e340fc86e1001a05ac0b38b8b166a2d842708ea0827f0f541708503006d03f60508b7f14e600cc02f80351a1a058c30b81f91aca2e3206cc70f079213c42b188e281a72dfc034806b00da3b545b08b79071e0a2c3c940c5815a29cc5778b7d01b21a540568a7316fa2bbc06c837f005a0314035806d16f22e141c781d305ea1e740698599061a2e0c2298351171103661bf86070d521adc378862b03a62e345bc8539204e2e12062cb7d14e60dfc016805f0d3a031458980d31706036469e8f070b4e062c20f81b1041503660198b350ab60d4406c8611171a1974123880c81b305b407e8b8b082e26ba069c2f3061d0316071812102362e2459a80c517060d44340841f1d0e008406d8c4b066903160b98627080a31ec08b40c19d0e2cd205ec39f073a2e341ea8b8a815b00d461a408d86fe0ce203bcd2515dd01ce01a8058807f352c5c34035807e2e2c04b8093012a0b6c0628aef16fa01cc58980350c6a01dc0e9813f16f22d840b481d10296032c67d4077806a181c0498095012e0b6c5778b871afe2e0201ac0731626024c04a809705b62bbc0608a73007e2e2c01a83cd0d3a17ec30a811b02422cd45c480d91d0e1a042028b83042a376c03b4073848e00d2012c0250066017c31a8ca30bf618240468613042201ca03bc077170902461bf882b1a9500fe5c0808f012e025404982db15de03045398035079a2e1c056837f01222d8401f8d6902962c4c069802305e21ca201fc09116c2024c04a809705b62bbc5c3837f00be03045398033011e0b745be80bd006a161c1e6803f166a156c0b2861103922e32048c093012a025c16d8aef170e0dfc04782dd16fa030453980bd006a0f3409f86f119be180c048868f09fe13ec18f8487044102465c480910ab504fe01a85870b1202540e9813e817b2e1c2028b8103ce03045398fab0bee1a64311868f0c4e2e0c2138b35017a05645bf8b611f5a2c4c1018487092e08866478b8483cf03045c08b8714e6062c5c181e708362e243da83de83cf10145c08b8714e6062c5c186270d36181401482f3044200d42c38589012e024c04a843305b62bbc1bf83808317105c213855a827f22145bc40bd880a00d41e680970126025416d8aef0c2a17dc31180bd166a05645b0813f052a062c75340bd806a09a406c8d66812304846c28b13047e360201ac3df018229cc05e8b89006a2e1c0498b8103ce156c09087b516262e0c213809083cf2e040f3808f012e00d404a82dd16fa030453980bd17120f345c3861519be17dc30081d30d1e1aec5bc8c4f171a14e43148b84817b016c05e8aef04b22e0c01a8a73066e2e0401283cd05e60d743098381206e181a1c0c08f012e025416e8b7d170e02b4378821b06c21adc34e8e1106ef1014313435d804a11c219bc0bd03ce2bba12cc035012e105c1a882591ba500d65c38097171600d42798b89042a2e0c1a883470cba0cdc2a78c4a868f0d4420e84130ba10b2e1a882fd068d08560498095012e2e1c5c582db15de141c1658b850126025404b8b8705b62bbc0608a73018a2df41ce821503a62de429c8b8d03da159438b8d150d7108560498095012e2e1c16d8aef018229cc0128033018a2df41ce83cd015a1bc4303860b0d3a17ec35d86130792085432284d50c4e2e02165cb87018a2df40498095012e0b6c57780c114e60e741e682f906ee0b2c3fd86070c061a743478ddb09a60d72165cb8706ee0f34056835f0d521a3c2fd86b30c26086c1e44035970e2e2c1ce83cd006a2e0c05e8aef018203145398b7d004a01dc5c28377083216641088e5e80ef030453980c516fa01dc5c3839d079a02b40f383c70d6a18141c086f083cf141c5c34077971a0f8402f8039170e0e741e680ad03da1c3435a86b30c0a1b8400686c3018205b45bf8b6114e62cd401280d700ed00d65c580350c362e141f081ed03ce0b2c5c6461b970e0e7430d86b50d4e2e1c3148b808c370f345c380ad078e160e1ba8b80806b0f7c5c38b8b073a0f34056805f0c362cd401a816d0dc2160a30dcb8717160e740568097012a023c060902914e600cc20c8b8505fa186c3618b61011e18ea03bc50700ed18ee06b80228c370f345c380ad0b071acc1e3850786fe2e0220cca73004a00cc5be805f170e0e741e680ad012a0ddc2cc83c703a6) (q (ReplayFast.packedGroup 6 0x2bbc0158b8b075e125c5c08349005a2c4c1f7802f02fa00d403680ab0072019c59a80c91a46186431086590d321a5c7b98b83086a0dcc186801300e6054c33f407383ca0a240e781cd16f1019e0158b8b02fa125c1d7806d006a035c0a38d67047e0b1c31b402b80822bbc0a9806700822bbc1ad8b8700562e2427984d1005a2c4c05d838b17023e641f7887f1b66159c03a88651102211459a821f00fe2df40618b8280cf0104577835b170e00ac5c484f3073a00b4589814901760dcc5c0802f07de0d2403383c70d6e1a541884067970e010457781490172019a015ca73016e00aa020c02d1626010402acb6102960042020c35b008201cc5c5849700aa2e0c1d78b87002205245378c4900f62cd202ac35b008201cc5c58177006a05541d78a73171201b401682fd00aa2d8424b80110292306c0a0814301ba073c1ec80e080ab02bc0168b13029608ac5c0404180820eb40378b89005a2c4c5c380110292052c5b0817100ea2cd402a8b8b1c9e125c0ce84ea80ab02cc1ce840900a901fe08e8c530c1d01065c18b89005a2c4c01c8b87002205240a58b6100ea2cd403d8a5f171613cc020407b805a2c4c01c84f100822e2c28084e880830e6c0b6804080eb05c45378c411876035c72e8db280e729cc057802b97122e14036802d162629cc0138033007200d45c3834f09e60e740278fd30bee17f434c86230d4a1b2c08e8b3500562e041f7860f08c62e0c2028f850a1614540b98b8d015607947c1402b8da61a641ce84f3170a00b45898039075a0ec45c18b8d080e0c74286876908c611942a685af09ae0bec1f686c318dd00465c3802d162600ac01c8b811a96181c34e861d00220d240394011970e2e046a586070c3a1a7401c802d162600ac0088073971203b40168b130192032c59a8b611cca3d6c1bb8b828023352c303861d01660fbc6918011011901660168b130072101420f8fb71669015602f802d162600e401a80c902da32b40f2851c8083032420684db0e4500fe1a88c44805b2e040168035170e01fc61b8a73007e17ac577403f807200fc5c4834f0c2a180435d80af008213c41e3839f07322e345c2806d070602f45be403f97022e1c07e835117062e1c01a8c3514e60e6c5c0802d008213c401c807f1f5633c4387402d805a056c577402d970200b405780a0805b052402084f1006a00b45c4803f06a601645c38b8306760e6c048403f829200e402a8a72805b052401a802d166a00fc01c80559ad22e1a01fc05514e500b601f8405081610245c18b8b02a22d840668165076600b40a4807300ea180c318812f090e34ba039c37f170d00fe0a480730c1200fa039c03918a20564062404180822e02033c07b16f9010601a808501b22e2c0338b89170e01cc59a8409008200e436080d318a22e0c2fe8fab06aa29ca039c03502e6015403940d9986e00d40bb8b8700e729cc039819481a717d4313407f806a0dcc1bf807f15dd019e5c38b8100ce028661b8a7280cf00e401a8033016e3eac2fb86230c6201cc6998197032a2e2c0b1817302e205d41ce8b3516c2019c5bf8159019a328436182b7100a134c0984073807205240ad80a08083010401c8035170201cc02c8a7308fa10145c38fab0bee1a6431186271706107c59a8159010b2d840a88084814335a45774073971201044c58b8900820f3c0508b81007200d42028e230bb22e1c0398a731f5617dc34c86230c4e2e0c2138b3502ee05640cc80c582a22d82050c035018a2e2c5c480a109e62e1a050c03917122e041a68816808304845398b8700822e2401480a11706034c59a80d907d600e45c08dbd1f5617dc311813f02be10140b3413f80723eac30086bb0bfa1b2c2318651080a04fa090c02900e5034e0208b89170e034c06cc3491701034e0208b89170e00a40508b8301b22e2c27980d281b336f415d40a1805201045c48b8707d60d0c050840502ba0364090415d82ba02842028b87005200d459a80c500721b6c628816782b2080c5b0415d808236f2069c039102d02860208b89170e0d0c01480d3135d00a60208b89170e0fac19d8029170236f40b38b8301a602840ae8aee82cf00e41aa8a731f56180435d815f0ca22e147c284350a2a0dcc5c6839f0e1d05760208dbd170200a419d8b89170e0fac01c815d17060d545398fab0bfa1b2c231815f89e62e2c1d98c3c82bb2e0419d804117122e1c1f580390626189c1ac869f0d96118c2798b8b02ee056c7d040298a4201040148b830cea101419d8b8707d600d403f812195de2e04050c627005a0dfc13340298cea0cec5c383eb007200d41aa8a73170236f429080291f5610d403f85f9170a15cc34980a081a7101c2058b8b03022cd2020cb8707d600d45c0812101a60dcc0208c3514e501061e5803900523eac2fc869300820d445c1413f988a2e12090cb87170203f61e580db80722072069c0d317022e1c01c803508d2207c1bf8aef01ee01fa069cb81170e0fac01c840501b60cec1a88b8305e6034c0568a73005203f47d540d397020dfc06940db97022e1c1f58039006a036c5c18353188a29cc5c2834b0052041e7d5837505ea03f206dcb81170e0cf406d40fd8e6e17e206dc039006a203c1bf807d15dd034e2f18aee81430bd41864039970e00e475f80a08073034c5c1839b0072028401a814902b6) (ReplayFast.packedGroup 6 0x34e45e89bf04363c32068c0d102a203e2065c4770d4103262f68c0e818f04a427140c589860fea061c5850d4216fa060c533001502fe1ed85ce812312e4048408d8552023205ec4a91add02ee21c8104817311643dc40b788aa15f2059c43f062d02be11c87ac815b150c78440a18a8619f2048c547071102362a28d96811308e419440859a121e2a039c23904ea09dc03987a680ff281c4a3407b8b5e1c0438386610bde192a037c4c905261caa033c0a906e100d653e819f04623f8a012c7af11b9003e32685f2800f08ec012824b0cf2342429b8dd909ce06ac003829d1f4e037c6938023060214ea003c02504763424125867909ce14dc6ec8231006a12bc149843d03561694285805700ce002c65782c903e213bc60d82a10a72001c2e387410926065c1c682c1085a113a003c007001e30740cb4007887a120404080070cda07044a9864c806b0094684823b049619e429b8dd909ce169401a830100460f4406f8caf054214e40f84035804a08ec684824b0cf2139c29b80671bb208c41498481087a12bc0d585a500ae002c29f85b50a76349c2ae827d058e0a5c35e81870562021c00388bd11fe086c4df4025804a015c005823b1a1200d4037807b049208c403b88f10b2216bc29b8c4b1fc61c042b4853d0cc226fc12a866680f700941248d090462015c11d8537189615a445e40779a1207bc1e1406f806a009402b80e30476342412482310b1616442d7853718963f8c38085a3085615a453e86bf01ea03cc4d787eb11f2071c7134035801619a402b8067006a202c4bb88ab00960924542403591be08ec0128d09049208c4005866900ce28bc51880570a6e312c7f1842b0ad229f4079861e804b092411d800b004a01bc01a85ff1de500d601280570476342436c87990a6e3c742c5820101021644033800b095e15a409e89bf006a09542e288f7199d01be012823b1a1201bc43180770db101be03d8025047634242f482f70d560352012c05700ce08ec6848289029203dc1e1806f00ee080c0ad829d00f617a41368cc50e3a35d421e848117ce15645f08b71160a2ed454b8b470742059409680af004901ee11d8eb90a6d01de11d807300ea331429b4075847607fc18d4073847617a41358271198a098a037c23b00161e7a033c00b045901660de803880ab16f4542404f93ea3bd44a64037806e11dc41c4037806e00ee2988836806f11cc41984390a5220d463e87070bde1c0433087e7002a1f6c3fb85451e120ab410d81e3104201bc1ca40138bb630740094035806e22ea009c53100ae14c400988bd006a14bc29285310026379c0058255010200dc47f88770d0e1c0c2c6813d133e12e42a385e6806f04f44ce88fd10ea25dc0388217143e108a009c52f0a62004c01b803b1b5d00de01a85310bb614940098eaf106100d6298800b1ebe31b2009c531006e3cfc29281011c5606a4297800b060a3c0c01a82cd00ae0a1c0098559009e08cc0284035859a015c6a48035009e01442b4823280a31ef4547404f859a3b4c5478bcd179e0d0445e4037816208ec71581a91de614c40288e2b0352176c2e984c30976379c750804f085e10d401b853a80a338ac11d81a90016176c2e9852f02320972027c5ff1a923c92020cf6701720b7a01cc1ad002100b62628dba805706f400840278cf610ba008cb8100222e2401a833b005a2c4c0568a73004e00ac5c2803907de041c5c34011806a0d440084035815a29cc5c0893f01b500461df8035029200445778b870082013c05b8050809f00ac5c2804f1706376c3518601006a05240088aef008200b458980391e9201466618a72806b010401a8173005a33b201ac035008205cc0c9802d1ef5013e2028041005a32dc7434041970600d459a804f008210342058b8b171234cc0a48d2500222bba020c02b170a2e0c0208051077e376a028c02b170a0be41d08fd70d35013e53980411c8600b4589802700562e145c182f9074200e45c380b7009e17dc347835e80832e1c0158583170900fe36884e48057004c5c38051007e00e45c0804114e63eac30086bb0bee1a642fd80b7006601440158aef0026043c02a8b351eb605cc5b0806100b205a45c583af1c2101661cd8b8100da00d465d81e501560ec45c6854d03da0d845be8373017d01561cd801300a2015401c8b81008229cc7d585f70c4617ec05b8033006a1c8c5c584ff063e05545b081e500c2059465d4055805a2c4c06380c9018101465c0803900a217dc7d5804114e501462028b8100261a6431186271706105c02c8b8a808301dc015cb81005a2c4c0158405008201445c18b87002202cc1bf862707360cf40a4814b0d3a2d8435b81a102110146020803506a6004a020c02b080a01bc02f8013005a2c4c01c803514e602bc008814b16c201041d682fd082e107c28e8b8b166a0794064816d195a0eac2a08b8c808329cc2028b81002600b458980391706390c27e85f70d32188c6ab8089074e300415f402b805a2c4c02a80131eb62cd40288b8b005a2c4c0648b8100722e1c015803f807e2e0a015c33d07361c8c206862d0d46355a009c02d16262e240208aef00562e041f7802f170e0d241b9801316c2032c01c80350bd6052469186210d2e0c42015c04115de00d403e4013805a00ac5c5849702fa004c0a48f250285004e5c38b890082)))) (q (q (ReplayFast.packedGroup 6 0x1edc1c88f9b0522162c05185e501be12641f48fc70092065a027c01f00c60a04003800b009d007e03182810016007c29b804f809e006c0cb401f80d6018c124805700d2007c40e8281117a08e400585a50b160a4471587a5045a034c33b84f50902035c4e189fb07d101ae11c818280d3349c742853c80c7018c00f81a700fe22f4005806913821a1c38386550386022c47f406980c6007c03489af034e01fc45e800b0a4a034c0e189c10cae165470e4069803e06a445e800b00d201ac6848fc30f221e5c3b08f65042e0222031c00b047201d42d3806304e901d611c807f011a013c75c8075047201fc046804f1d72169413a817f0016157c168820d0a9e3762046cc7b0c9201fc11c80cf003614da045c21712f102265b28ba305162eb203fc01f0f5206a402fc5270115007e00f8d3700be007e00f8057010d017e02f82810016120c24280e5032d017e00f805580ae15a2027c0130a6d007e02782ff05fa007c11c84e71bb20fda027c05f0472013c04b807e809f017c027805500163f0c140823901120b1c1d68007101a3e6c19a408980be002c02a855f047201fe1a3833080bf01540ba804f00aa097c6d1823900be01fc70a843080ff017c00580551f860f8c01140639f8606a202fc04f00aa002c1408331066a02a41688525000d01566d1823900aa0cc419a80a70a36154202ac05f00aa027419785b10045015602a833280bf08e440640558472312c28d84251f4d013e0278335066602740d4404f9b4608e4625851b048225c475c817f084a044a021c3670cd500fe2eb84750186370a016c03f140a00b429989b2807f00b44d9803f0b26017a01fc02d136601fc488804313fa234c01689b30f8216bc2a2821b08c21c1c6f5854b0caa0f040e189cd0a5228040d6850f128608e403d853d0a762abc0c1898906b60d8c38f8103036609fc6fb803e8087010c4c480131406068c03d89108087010c0278942808700b44d987c1044a27847bd80e31a7606a448380b313dd00b6469802d140a010c2d9870b0d1a0cec005898919b22442016c33b001614bc0164043867620bc22b845d089627844fe846713dd00b64888989045a280c01685450552234c10b882f05be1a1402181970552234c10b802d13fa0b7c34586df0d0a151402a89e1026e163c22986e70aa628d44e685bb1845015607b80cb104d010e5188a2f0dce065c49c8136805b234c10b804311a6085c14089430a4e28040d681bd1e6600b4444808109222732021c82f0bae234c23780431402167429685bf1366012c02b8054808727bc28580430472168429981f50ffa26ca021c9ef105e234c4a180ff0072010c59d404f91a609340318a0504ae013c0d68a0080c7002c469891100c6019403fc5311405019610d8cdb06f5018e00588d3035a017e2948a00809f0a1412b802a8087045c05281b8807f2ed45d782cb176100de51880d480530d6429b40279c5600a407a8795004d00a6298860d0a52005414983ff006e1cd40148245032e09fc79b4029802a3c9411487350dda183427280431472221c16a829318f62a8c22180810a52190c3728b07005604ec2f786c709ee247403f804f015a2762013ce3301ea009c2688029008611a401183231c8900a601384d1097a126c1b786aa804f03d401180f5004e38cc41484bd00520dbc1818321007d00a625e80ee804f38cc0148469015e39240138022805314c401185291c66139412482470b16284c2d480bf02020ae41ee802917c6143c5f885611f720fe202ec58f1a9d002615285dc80030004004870100be16bc2ca805d03521eea030c2870021017e00080090e020372004c061020e198431e800900be018c044810500121db46c9873e80c3018433080f280c3041c03086ad0cc2002416b80010b56019402f80630ac602342f0876d1ac215c43b1410780c21984004805f00c6130c6d780f3011a1de2079c00900be018c3b88e8f11b9022600085ab081d0186044868300c201940798cf3020e1d8c632876a820f1984004805f00c60416154810903b103ce330800900be018c3b382a903b2085c3a640898cc21de4004805f00c60aa40f04009800200242d78001001216542c987cd01e616cc21c879b000216ac005827f04721eec7e78089031e055a079c00101bb0dec3c740098f36002405887d080e707bc01140098ef21c0433085450eb2017c03181dc800304143cd87790eb20004155806100be018c10b800903be172c0a786410d163362004c6650d123362000c7470faa04147998107021e017c031823b0002168477d828100e60b2406e82a100122bd206ec5a1050201cc0308065052e03cc5b64001821e08ec08e824b0b6e043c08c8135026608ec1b2810700ca017c00081531ec6395c7c3804901ba16e45738af91496046c0074001823a046402f815300010476087823b0f3d046677c810e820f043c02e8107047607da079c5a100ba3bec07982391386008a087c05f00c61dbc3cd8779021e1a14330808d00921f42087ccd70eb1042610b8758820f3bec07981ba820b03043ea40fd881e0ac207cc23b0789037606e8fdc81db116422688c681c30614223401d803a008436c402786460d6461a8f89004d037603685c881b714f4337853e811302243588e3681b30ea414e40d781ae1f0c54640d78ffe1e2206aca2f184d) (q (ReplayFast.packedGroup 6 0x16ac1438011035a263c48b8a09106a085c22f8ea2806338ac0598edd000201a42c680310026027c2ea822500ea1d9401685c1008e00646678703007606b405c82ad00ca2242023c85d10023a5449d403b817a2842018c0b3000201a4018888f10b221740d680650a622242018c001016601a401888e100320ab438087070cc217bc04180338a62253a018c0b3000201a401887f7106a06b4032803a80630b5c0598edd000201a42d580c302ae16b43808031035a00cc48a80650a622832019c06901663b742d687070caa06b40e181c5016a00cc38486df0dfe19c437187010d7e06f4000833b0b1a155427c839d00e20194108804700c603ec0b78250808f0dcc040804680e3000419d80bf1219011e20a8071143900c6000833b016601a42c689e7122e28240748031082a011a061c0b3037a000403485ab0f4a14c401a80190e0e17bc06180391422245c50480ad13a5030e12482450c1a3cda05fc45f096606b402380e907ea0fcc091837d0afe160407d81b7038614441118252817b245c24a888e817722444fb89eb1c7e20da05cc90d015f1fdc74a8858813f3afc0ce404788a216cc38486df0c5e1c0435f84b30aaa191c07483f51c7e13e4092812307e60e74023816d07a60c3c26e86d30d2101a600080b900d202ec4518597113e02bc04f858d0a8a16bc38087070e061ab42f780bf006a233411d80bc817f227c2a288c5014206d42a5853b06b60e1c2b8884d03ae01cc28c40bd8d0638ac3358c6506b60d8c01685c719e63ef4093884d18fe0362034c0bb1146165c456853100d102ee44f80af001a0a643808707115a19842f7864b017314c446e407380a638ac03940af815e027c2788001002a148c01a82a70962227c4628547089e117c3f340af914a02bc42684df0a46027c2788137119a227c228844f0a8a151c46e828f118902be0a482a70a4602bc46e80b78a620002057c0af016714a400040af91b2027c2c985cd0a8a227a04fc09f11ae004c45680af000214a446c40af8b2601a204fc09f0026235a04fc8d7013e000446e87e70fa6227c466854508b216cc380818f109a0ab405c409f8002027c239875b0189027e3f380ed0b661c0435f87e7119e233471f818f1099024619a8c451f35022e236802c80df0bf403784e708fd021e0068f2880b3093402c8a1280ff31cc3664045808a00b203bc00b04763c940688ef280df021c1ac802a8003007c000404d986e093a01ac4c90726010c03740018b56000415e80350a4a013402ac00b00560a1c02a404d802600ac20880f1060a1c44195823b0a760d1c2b78db50492015c6fd80bb013d01062bc80828003000401ac07f1c5616ac01582bd0a6e01542578515023d000602080770a4a006438086bf002616ac00d8563006a38ac015804d04760cfc424836f005a1364000404180ee149400985ab003602ca01ac07700fe38ac2d5819f008216bc38086bf006a006c2928013012202ca01ac5ab1c5601fc0cf80b7001601dc02085af0e021afc01a825b000e16bc385868d12c6009416c40358b56067c01584550a6e00d4045407780fe002c01580af130a11542d687010d7e024403b40b78786001c0bd40919c56067c015845518ca022e49a802c80ef002c057802b130a11542d687070bde1c0435f86ad0cc201fc2d580770036004c0484077801616ac015857700ee22a4476897b0106001c177407789b212d418483f1005a15d437780770e8501fe2d5867880d3237403d889e80833b740a2864e800304dc015808b001615e42e0844f1dba16bc385868d0e121b7c38086bf016629dc3d1830b060e000403f884d11ae23643aa88a301ce1d147b3804105660ad41dc8ea300d2075411b8509035e0692000cedd0b5e1c2c34687090dbe1c1c32a88e10eea245c44f8859122a152460787451ece0104640821300010136005802b009a01d402485250026006404587010e121c2c35686df0d1a02447a685471dc62452026c00b005601340248525002615e47648edd0a2616bc38086ad012202cc1f88f4c8167002c2bc88cd00fe2432048c97f130a23d4435898d06120ef4048404d9c56002c2d5802b0a6e00940a2864f0b5e1c1c2f7804d12fe3e7c4c8404d8b5e1c0435f804d016627aa026c5af0e0e17bc03d804d0ad502ce48d89d7055202da057c5971249019e06d804903a2019c33b40a9803e100a051c23f058e0a6c3c2829c810b0ea4042408d804e007a030c8390056007c02b804b091e0b34547402b8056149c030402b9376142c00f88bd126206b400f80610d4200aa030c061001625e415488fe81071b14041842880c32704005801f117a0234475891f0b2e01844df846106f6152c380853d0cc2199a030c01f0016023448f88bd0a4a0af44ba81ad00c102364e088bd003e02344df80130a4a01fc47f408d803e23fc498859700f5022e22a8fe0811302f444589dc80ff3b7410b807f19c23ac203fc9bb1412116c7514019801a006203ac5570a8e01fa035c00d0e02163437385c10059003603585af0b26165400689f280d701d403587d3003d01fe2a289d680eb00342d785930f0216ca035c5af0b2616cc0068a0908be20d2006c529003d0006000800c80d3000464d4063800233d2027c2c50dd100960128cef11ea087c44f401f80d6018c140801f000e08e4005804f0b4a) (ReplayFast.packedGroup 6 0x340058069081e0194031840f004600b437a86530042086c0e1852901ba0292016c021043600344d280a1008d0036207802304ba008400682a9006a103c011806b0492001c2948000801b019c010840f00ca08740068015008212a42c785c104c9008e11f802d053a0abc43d800d002a0104254858f0b82008c010402d801a005402084a90b1e1704010802d003e14c414c807d00ce0aa413288dd03b6010c044402d826a0862011c0651bde019a00cc2a900cd003605f800c802f005c71585d30046029c43d82d7003200340a4828905ce0bb4175829d048616242c380970a7615741db81bf086e03645a48bb717aa2dcc47380cd03d618e2011c36b05ce0f4200bc0191c560382006c0b9001a01b404780990136027400b80d3134a1122006c0b90ba60034011802d0b120a741508205030d00b605c85010059008e06180cb01a5003600c800d0196034c1db853a8033073c7dd829e801b02e400680d302ee34b2006c0e1017201c405583d1064e008c79580190176003427640ab815605540ba8f6d005901c605e80c501a101be0378071043e00ea069c0bf0172034a06ec1ad0049025e0538097013a0ed206dc0210a8a019206cc04709a6014a067c0cf1091035e2978068801b169c006402b869600aa025c04b0055035618a802a805b127401640d3893e00b2068c4a10059033e1b4802c81970db401640c586de00b2061c4e1005902fe09c802c817b0f9401640bb87ce00b205cc4c10059009e2998026816f007c03d40b581d202b2059c0b3007a12b4632802c816700f425c8062815f019c137803c80b300ac33c85688003000402c408d80020232030c00100c1009e0008026815b000441c40a58002284a051c0010bbd027e0008384812b000411e408980021082043c00104f10216000832c8107000437d407d800219a203dc001091d01e600087d680eb000449e407380022712038c00112f901be00089d480d7000449140698002237a033c001132501960008a1480c700044ec405b800225ba029c00113f1011e0008a0e808300044f6403d8002224a01dc001118500d600088aa80630004465402f800227a2012c00112a10086000891c80333b0c016400d847e162a000c025001a38ac000801902f6308c17583c28033003400a8021001a00044d280b300321c1c2f7802500d200bc1528969006202b44b04031801a009415285ab081e25b2017c5ab001a103c48d800d000226942d580b30032241448a87ed099d00860068001134a04dc2d5840f0166006438385ef0e021984010802500d200bc041851f00ea0e8a017c5ab001a103c05980211dba01d40128227199d00060068031098e00840248e2b0b5600042e9828707860ae40174031801a16ac07e85ab0042003402485e101663b7401280151cd604dc0b080750ede333a010c00d009202cc012802102f6003433b8e2b0b5600041e181a9184609fc7c285e118fe30d42828358804300940598677020238ac018800d0b5600d40338021032208e404a80a5186a0b3c01d89a500dd00ee052823900d618dc1248eef098e36c201ac0250cee38ac006836f00a6008a018c0150019009600680011c5600944d2803100860c9463f80a3041d00c60068031031a0092018c0010b560034715840f004a131c03e8f6900460ae42e9802f8a0a3cb2012c5ab001a38ac207802518460c9463f80850bc100962d5800d1c56103c017802d004a10e4222803108a238ac05980690b561fb45048103141a086c0d480470eed00c62d5800d1c56103c059802f005a009421c844500321c1c2f7806913ca1fb44f580ad138d00be006807900e5009605985ab001a103c04387010d7e01a42e080250f46005409b89e7121a27ac10d80470b263b94154893b05322612012c0e3006a02cc2d5800d081e021c38086bf004a0004080833b00d200c453b835b005e19ac29d83dd201e0e5c03e848d06f20dd457d8af11612070402d803c806b121c2d5800d081e02cc01d8f250bca0b8c01a403b801a04d42d5800d1c56103c0008069002a008c4f28043121a271c2cd89ea8063038c24385ab001a103c05980190e021a0c6798127006200d62f08c2304763c942f28ef304c2395c31f858a8063038c79a40258b560034207812a801b38ac01a800100c6089402084b700e200ec05b80b3006206a40808065045a3564040800d0e021afc2bc8025120a243c3f7890d199e39bc3e4837f1441010603880b3006202dc71581a90202019400687070bde1c04330804100d101c605b80311c5606a40318001044a003438086bf017501ae0528da51f75019614c827f1ef6013c0c84063816600c405b8063053224040c84063816e00d40408e2b006206a40068703047200042c6822d007615e40128ec900d6179c27a85c31462288413085f104f60b0c245403b816e01d401ac0b7007634ec2bc84c51c56000401a8031001a1c1c2f787010d7e1984059806918c606a4016834500d6356417280af010602ea01dce2b000200d4018800d0e021a0c381858d026e319401685c10cd606a41ad803b00c61254085808880c72454253890e807707cc4464033842e2482018c0b31dba0004018803b124a238403d8032807700c40598edd00d200ec0098025008e263c48b807b1421011e0d68cdb1d6100ee01880b3037a15e40598edd00d2))) (q (q (ReplayFast.packedGroup 5 0x160cb8003808e0006020858f00d2008400c8017000202b400180530d8a1bcc35f8e3f007a003400d4003800201042c780690042006400b8405000a012400440018002002c294854b000600940348021002e02940d6853d0396007402d82a50436070c3318428803b005c000800d0085000e001854b0472000413f8f7b0016005c2b18529036614f408081830322081437440038002002c00b8563000636ac29481b3185a110200dc0830011000e000827f00d2005c010821b1772349c00140098012016a001c00104fe005c7bd80790016158c29481a90366081c02780028033000409b8d3b008212d4031401780ca02c4000c01d00ca0104000803d00ce163c00080b3003a005c15580b5003200d4116807d003601a421d8037049228a200dc2af0bca049c00080b300a6006c0564019802e020c3128685050601a2000c02f0002019c00b804100c6008400c800d0106017434683fc8003000400f801d0a5238ac15880230ba60e340d487271f0a1414014402f803a0192000c001001a016a000c067004a011402a823505460a2409b807b003a02b4143802f00e600ec03784a9000100be0568137003a12d4255802f0062087c000c061000201fc045808480ab0a24166807b003a005c1438a3700fa3e92022c289059a01ec00e8017008a01f411681e8808b007403e804109520a340e580448093020c0028052803b103c0098196802f005c03180db00920074298800b003e00140678067007a0094063805a8093012406d401d803a0194009853108f6278c02a8531003e002c07c852501ae0294208805901ba2e6202cc531013d0156009853108f6278c0bd8091003e002c292807b057a035c16680a5171e2fd40d680d500e900762b180da8037053471f4005801a001400d801d006a0194021c1b3014a01a4020803d0042009410d8001035a02b407482e9047606cc1048249162100d600d801d00fa08b4021858f00aa036c01a4055814a01a405180f910760092021c005008100d603e80b3012a1b9c34280ae803b006c2948006803708ec68481450162008468481a9014a01a40338025042e032466c40058086009c01a8679004e010c0358e2f16ba006c04380048037009c021803500aa00d4021802700d62d7400e801b097e19e40568057021a02042bd8062803b01ac6da8027008600d420f801d01260d5c02c401d8cf20074088406b81ee009c2338648808f009c005404388d636d42cf83d702f100d6046802d8a66007a011c0b9099601042c78067099a018c2e084a500d2005c75b8020802f151c010400d801a269401184cd002e04d40168043043100b6005800c8047) (ReplayFast.packedGroup 3 0x16000852f00123b4c1168807000a2a12004c0010a66000a003c0010a66000400380090022000c76987f50096015c2978527045a201c0de894b150a00e410d8032800f001c008c0c10001001e0048007059a3cac792823b01d5001e004800718b60034007ca8f179a00ac5e8400d8a660002004c0010bae31e423c801e800f000423785d70012001c7c083bb0099001e12581fd000d00263f38001175a003c29581bd0022014429a8056800f30dc08a400584361e1a001c0a90002002c00f80770ada00fc0cb40018002004c006800480030004013808d000601f41168007050e00241d2400d802a0002004c003016d)) (q (ReplayFast.packedGroup 1 0x6a2002c05f00070014006800300ae003a001c00b00060b32002c001018200140168000800b0004002853300ad001600080090fea3b4c00285330095) (ReplayFast.packedGroup 0 0x1a00043508001000a000c008800716a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24048 : (runProg 6 (evenMask 217) (s24048,get4 s24048 0) p24048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u113 := (R u116 (R u114 (R u82 Z2590 82) 114) 116)
  have u118 := (R u116 (R u114 (R u82 Z2599 82) 114) 116)
  have u98 := (R u116 (R u114 (R u82 Z2602 82) 114) 116)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1165 71),(R (R Z5831 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7818 u104 104),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3359⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z5018,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u90 Z1424 90),(R Z6824 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2292 u76 76),Z3613⟩,⟨⟨Z505,(R Z5258 u86 86),Z505,Z505⟩,⟨(R u65 Z1703 65),(R Z6995 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u80 Z2490 80),Z3859⟩,⟨⟨(R u71 Z749 71),Z5610,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1940,(R (R Z7589 u28 28) u98 98),Z1940,Z1940⟩,(R u57 Z2947 57),Z4334⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1205,Z6059,Z1205,Z1205⟩,Z2225,Z3420⟩,⟨⟨(R u71 Z328 71),(R Z5091 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6852,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2346 u125 125),Z3649⟩,⟨⟨Z561,Z5440,Z561,Z561⟩,⟨Z1792,(R Z7145 u98 98),Z1792,Z1792⟩,Z2659,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z825 1),Z5663,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),Z7627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121),Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),Z6719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2246,Z3456⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5145 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1581,Z6880,Z1581,Z1581⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨Z647,Z5486,Z647,Z647⟩,⟨Z1822,(R Z7248 u28 28),Z1822,Z1822⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z4062⟩,⟨⟨Z976,(R (R Z5707 u63 63) u127 127),Z976,Z976⟩,⟨Z2044,(R Z7708 u98 98),Z2044,Z2044⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,(R Z6754 u28 28),Z1374,Z1374⟩,Z2262,Z3528⟩,⟨⟨Z436,(R (R (R Z5221 u63 63) u86 86) u127 127),Z436,Z436⟩,⟨Z1637,Z6906,Z1637,Z1637⟩,Z2429,Z3763⟩,⟨⟨(R Z703 u94 94),(R (R Z5541 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1897 u53 53),(R Z7322 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2876 u127 127),(R Z4208 u86 86)⟩,⟨⟨(R Z1101 u18 18),(R (R Z5767 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2123 121),(R Z7750 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3315 u127 127),(R (R Z4756 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4835 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1172 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z7827,Z2196,Z2196⟩,Z3376⟩,⟨⟨(R u7 Z315 7),(R (R Z5035 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1447,Z6832,Z1447,Z1447⟩,Z2310,Z3617⟩,⟨⟨Z517,(R Z5270 u86 86),Z517,Z517⟩,⟨Z1723,(R Z7027 u104 104),Z1723,Z1723⟩,(R u57 Z2522 57),Z3863⟩,⟨⟨(R u80 Z794 80),(R (R Z5631 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1950,(R Z7593 u28 28),Z1950,Z1950⟩,(R u121 Z2963 121),Z4358⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1228,Z6127,Z1228,Z1228⟩,Z2234,Z3427⟩,⟨⟨(R u71 Z332 71),(R Z5116 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1515 62),(R (R Z6858 u98 98) u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u62 Z2354 62),Z3665⟩,⟨⟨Z609,Z5444,Z609,Z609⟩,⟨Z1799,(R Z7158 u104 104),Z1799,Z1799⟩,(R u116 (R u114 Z2695 114) 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z921,Z5673,Z921,Z921⟩,⟨(R u7 Z1996 7),(R Z7648 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3069 u127 127),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z4914 u84 84),Z158,Z158⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6724,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2250,Z3503⟩,⟨⟨(R u1 Z389 1),(R Z5149 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,(R u126 Z2391 126),Z3719⟩,⟨⟨Z652,(R (R Z5493 u63 63) u127 127),Z652,Z652⟩,⟨Z1829,(R Z7254 u28 28),Z1829,Z1829⟩,(R (R Z2795 u50 50) u53 53),(R Z4130 u84 84)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5717,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2053,(R Z7723 u104 104),Z2053,Z2053⟩,(R u62 Z3183 62),Z4698⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4989,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1379,Z6760,Z1379,Z1379⟩,Z2270,Z3545⟩,⟨⟨Z453,(R (R (R Z5234 u63 63) u86 86) u127 127),Z453,Z453⟩,⟨(R u80 Z1649 80),(R Z6912 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2450 u127 127),Z3820⟩,⟨⟨(R u7 Z720 7),(R (R Z5571 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1905 117),Z7349,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2900 u52 52) u64 64),(R Z4218 u86 86)⟩,⟨⟨(R u7 Z1135 7),Z5786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,(R (R Z7759 u28 28) u104 104),Z2131,Z2131⟩,Z3326,(R (R Z4771 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4839 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1183,(R (R Z5867 u63 63) u127 127),Z1183,Z1183⟩,Z2212,Z3385⟩,⟨⟨(R u71 Z319 71),(R (R Z5055 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1472,(R (R Z6840 u28 28) u98 98),Z1472,Z1472⟩,Z2323,Z3632⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5291 u63 63) u86 86) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1738 u50 50),Z7096,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R Z2635 u52 52),Z3873⟩,⟨⟨(R u80 Z804 80),(R (R Z5651 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7605 u98 98),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3018,Z4376⟩⟩,⟨⟨⟨Z88,(R Z4887 u76 76),Z88,Z88⟩,⟨(R Z1233 u84 84),(R Z6495 u28 28),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2238,Z3441⟩,⟨⟨(R u7 Z337 7),(R Z5128 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R Z6864 u104 104),Z1554,Z1554⟩,(R u62 Z2362 62),Z3677⟩,⟨⟨Z625,(R (R Z5453 u63 63) u127 127),Z625,Z625⟩,⟨Z1813,Z7179,Z1813,Z1813⟩,(R u116 (R u114 Z2704 114) 116),(R Z4010 u76 76)⟩,⟨⟨Z938,Z5680,Z938,Z938⟩,⟨(R u71 Z2019 71),(R Z7691 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3094 u28 28) u64 64),Z4582⟩⟩,⟨⟨⟨Z164,(R Z4926 u86 86),Z164,Z164⟩,⟨(R Z1362 u28 28),Z6737,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2254,Z3509⟩,⟨⟨(R u65 Z418 65),(R Z5170 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u127 127),(R Z6893 u98 98),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2401,Z3737⟩,⟨⟨(R u80 Z679 80),(R (R Z5508 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u116 Z1852 116),(R Z7266 u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2849 u53 53) u63 63),(R Z4162 u84 84)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5737 u63 63) u127 127),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u57 Z2089 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3202 126),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z4994,Z267,Z267⟩,⟨Z1387,Z6775,Z1387,Z1387⟩,Z2276,Z3572⟩,⟨⟨(R Z464 u26 26),(R Z5244 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1659,(R Z6966 u104 104),Z1659,Z1659⟩,Z2454,Z3825⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5588,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1919,(R Z7358 u28 28),Z1919,Z1919⟩,Z2913,(R Z4243 u86 86)⟩,⟨⟨(R u7 Z1143 7),Z5800,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,(R Z7767 u28 28),Z2157,Z2157⟩,Z3337,(R (R Z4777 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4846 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,Z6031,Z1194,Z1194⟩,Z2221,Z3412⟩,⟨⟨(R u71 Z324 71),(R (R Z5062 u84 84) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1490,(R Z6845 u28 28),Z1490,Z1490⟩,Z2339,Z3642⟩,⟨⟨Z545,(R Z5310 u86 86),Z545,Z545⟩,⟨Z1787,(R Z7128 u28 28),Z1787,Z1787⟩,(R u116 Z2647 116),Z3877⟩,⟨⟨(R u80 Z808 80),Z5655,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u7 Z1981 7),Z7614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6557 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2242,Z3447⟩,⟨⟨(R u7 Z344 7),(R Z5135 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1574,Z6870,Z1574,Z1574⟩,(R u62 Z2368 62),Z3694⟩,⟨⟨Z635,Z5471,Z635,Z635⟩,⟨Z1817,Z7224,Z1817,Z1817⟩,(R u117 Z2761 117),(R Z4038 u76 76)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5699,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2035,(R Z7696 u28 28),Z2035,Z2035⟩,(R u116 Z3115 116),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z4936 u63 63) u86 86) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1369,Z6741,Z1369,Z1369⟩,Z2258,Z3517⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6897,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2423,Z3757⟩,⟨⟨Z685,(R (R Z5520 u63 63) u127 127),Z685,Z685⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z7278 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u117 Z2854 117),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1097 u18 18),(R (R Z5752 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2115 121),(R (R Z7742 u28 28) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3303 126),(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z288,Z5002,Z288,Z288⟩,⟨Z1391,(R Z6813 u104 104),Z1391,Z1391⟩,Z2285,Z3591⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z5248 u86 86),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R u1 Z1672 1),Z6986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2480 u16 16) u64 64),Z3830⟩,⟨⟨(R u71 Z742 71),(R (R Z5597 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,(R Z7568 u28 28),Z1931,Z1931⟩,(R u57 Z2940 57),(R (R (R Z4251 u63 63) u86 86) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z7791,Z2175,Z2175⟩,Z3352,(R Z4802 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4814 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1167 71),(R (R Z5836 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7820,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R (R Z5020 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1427,Z6825,Z1427,Z1427⟩,(R Z2293 u76 76),Z3614⟩,⟨⟨Z512,(R Z5266 u86 86),Z512,Z512⟩,⟨(R (R Z1706 u98 98) u113 113),(R (R Z6996 u28 28) u104 104),(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,(R u80 Z2493 80),Z3860⟩,⟨⟨(R u71 Z751 71),Z5615,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1943,(R Z7590 u28 28),Z1943,Z1943⟩,(R u57 Z2948 57),Z4338⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4859 u76 76),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1206,Z6067,Z1206,Z1206⟩,Z2226,Z3422⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1504 62),Z6853,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2347 u125 125),Z3651⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5441,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1793,(R Z7146 u98 98),Z1793,Z1793⟩,(R Z2665 u113 113),Z3915⟩,⟨⟨(R u1 Z827 1),Z5665,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1992 7),(R Z7633 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121),Z4494⟩⟩,⟨⟨⟨Z141,(R Z4910 u84 84),Z141,Z141⟩,⟨(R u121 Z1280 121),Z6720,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2247,Z3479⟩,⟨⟨(R u71 Z366 71),(R Z5146 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1582,Z6884,Z1582,Z1582⟩,(R u126 Z2386 126),Z3712⟩,⟨⟨Z649,(R (R Z5487 u63 63) u127 127),Z649,Z649⟩,⟨Z1823,(R Z7250 u28 28),Z1823,Z1823⟩,(R u62 Z2786 62),Z4114⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5710,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2045,(R Z7713 u104 104),Z2045,Z2045⟩,(R u62 (R u57 Z3131 57) 62),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4979,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,(R Z6756 u98 98),Z1375,Z1375⟩,Z2264,Z3530⟩,⟨⟨Z440,(R Z5224 u86 86),Z440,Z440⟩,⟨(R u80 Z1638 80),(R Z6907 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2432,Z3789⟩,⟨⟨Z705,(R (R Z5550 u63 63) u127 127),Z705,Z705⟩,⟨(R u117 Z1900 117),Z7328,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2878,(R Z4211 u86 86)⟩,⟨⟨(R Z1102 u18 18),Z5772,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2125 121),(R Z7751 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3317,(R (R Z4759 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4836 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1174 71),Z5850,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z7834 u104 104),Z2198,Z2198⟩,Z3380⟩,⟨⟨(R u7 Z316 7),Z5040,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1461,(R Z6834 u104 104),Z1461,Z1461⟩,Z2316,Z3618⟩,⟨⟨Z518,(R Z5275 u86 86),Z518,Z518⟩,⟨Z1727,Z7042,Z1727,Z1727⟩,Z2613,Z3864⟩,⟨⟨(R u80 Z798 80),Z5636,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1959,(R Z7594 u28 28),Z1959,Z1959⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4362⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4869 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1229 u84 84) u86 86),Z6407,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,Z2235,Z3428⟩,⟨⟨(R u71 Z333 71),(R Z5125 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1516 62),(R Z6859 u98 98),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u62 Z2356 62),Z3670⟩,⟨⟨Z615,Z5445,Z615,Z615⟩,⟨Z1802,(R Z7163 u104 104),Z1802,Z1802⟩,(R u116 Z2697 116),(R Z3990 u76 76)⟩,⟨⟨Z922,Z5677,Z922,Z922⟩,⟨(R u7 Z1997 7),Z7682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z161,(R Z4919 u84 84),Z161,Z161⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6725,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2251,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5155 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1600,Z6890,Z1600,Z1600⟩,(R u126 Z2393 126),Z3729⟩,⟨⟨Z657,(R (R Z5502 u63 63) u127 127),Z657,Z657⟩,⟨Z1831,(R Z7256 u28 28),Z1831,Z1831⟩,Z2825,(R Z4142 u84 84)⟩,⟨⟨Z1023,Z5723,Z1023,Z1023⟩,⟨Z2055,Z7727,Z2055,Z2055⟩,(R u62 Z3191 62),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1384,Z6761,Z1384,Z1384⟩,Z2271,Z3546⟩,⟨⟨Z455,(R Z5235 u86 86),Z455,Z455⟩,⟨(R u80 Z1651 80),Z6920,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2451 u127 127),Z3821⟩,⟨⟨(R u7 Z722 7),(R (R Z5580 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1909 117),Z7350,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2904 u52 52) u64 64),(R Z4223 u86 86)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z7760 u28 28) u104 104),Z2136,Z2136⟩,Z3328,(R (R Z4772 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4840 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1187,(R (R Z5868 u63 63) u127 127),Z1187,Z1187⟩,Z2217,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R Z5056 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1484,(R Z6841 u28 28),Z1484,Z1484⟩,Z2325,Z3633⟩,⟨⟨(R Z541 u76 76),(R Z5296 u86 86),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1765,(R Z7097 u28 28),Z1765,Z1765⟩,(R u116 Z2644 116),Z3874⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5652 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z7607 u98 98) u104 104),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R u57 Z3020 57),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1234 u84 84) u86 86),Z6497,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,Z2239,Z3443⟩,⟨⟨(R u7 Z338 7),(R Z5129 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1558,Z6865,Z1558,Z1558⟩,(R u62 Z2364 62),Z3689⟩,⟨⟨Z628,Z5454,Z628,Z628⟩,⟨Z1814,Z7185,Z1814,Z1814⟩,(R u116 (R u114 Z2706 114) 116),(R Z4014 u76 76)⟩,⟨⟨Z940,(R (R Z5686 u63 63) u127 127),Z940,Z940⟩,⟨(R u71 Z2021 71),(R (R Z7692 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4927 u86 86),Z166,Z166⟩,⟨(R Z1363 u28 28),(R Z6738 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2255,Z3510⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),Z6894,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2402,Z3750⟩,⟨⟨(R u80 Z680 80),Z5509,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1853,(R (R Z7267 u98 98) u104 104),Z1853,Z1853⟩,(R Z2850 u63 63),(R Z4178 u84 84)⟩,⟨⟨Z1079,(R (R Z5746 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R Z7737 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z4995,Z268,Z268⟩,⟨Z1388,(R Z6808 u28 28),Z1388,Z1388⟩,Z2279,Z3574⟩,⟨⟨(R u90 Z472 90),(R Z5245 u86 86),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1663 1),Z6967,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2459,Z3827⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5591,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1924,(R Z7359 u28 28),Z1924,Z1924⟩,(R u116 Z2922 116),(R Z4246 u86 86)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R Z7772 u98 98),Z2159,Z2159⟩,Z3339,(R (R Z4781 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4847 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,Z6039,Z1195,Z1195⟩,Z2222,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z5070 u84 84) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6848 u98 98),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2342 u125 125),Z3644⟩,⟨⟨Z548,(R (R (R Z5311 u63 63) u86 86) u127 127),Z548,Z548⟩,⟨Z1788,(R (R Z7132 u28 28) u104 104),Z1788,Z1788⟩,(R u116 Z2649 116),Z3878⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5656,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u7 Z1984 7),Z7615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4904 u84 84) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6675 u104 104),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2243,Z3449⟩,⟨⟨(R u71 Z361 71),(R Z5136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1577 u63 63),(R Z6874 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨Z641,(R (R Z5472 u63 63) u127 127),Z641,Z641⟩,⟨Z1818,(R Z7238 u28 28),Z1818,Z1818⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4042 u76 76)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5701 u63 63) u127 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2036,Z7701,Z2036,Z2036⟩,Z3116,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4955,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1370,(R Z6743 u104 104),Z1370,Z1370⟩,Z2259,Z3519⟩,⟨⟨(R u65 Z428 65),(R Z5190 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6898,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R Z2426 u63 63),Z3759⟩,⟨⟨(R u80 Z689 80),Z5521,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1871,(R Z7283 u104 104),Z1871,Z1871⟩,(R u117 Z2855 117),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1098 u18 18),Z5754,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2117 121),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3304 126),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z5005,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1392,Z6814,Z1392,Z1392⟩,Z2289,Z3606⟩,⟨⟨Z499,(R Z5251 u86 86),Z499,Z499⟩,⟨(R u1 Z1674 1),(R Z6987 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2481,Z3833⟩,⟨⟨(R u71 Z745 71),Z5605,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1935,Z7574,Z1935,Z1935⟩,(R u57 Z2941 57),Z4322⟩,⟨⟨(R u71 Z1158 71),Z5821,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7798 u98 98) u104 104),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3353,(R Z4803 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4819 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1169 71),(R (R Z5837 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z7823 u104 104),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R (R Z5028 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1433 90),(R Z6829 u28 28),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2294 u76 76),Z3615⟩,⟨⟨Z514,(R (R (R Z5267 u63 63) u86 86) u127 127),Z514,Z514⟩,⟨Z1713,(R Z6997 u28 28),Z1713,Z1713⟩,(R u80 Z2499 80),Z3861⟩,⟨⟨(R u80 Z787 80),(R (R Z5616 u63 63) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1945,(R Z7591 u28 28),Z1945,Z1945⟩,(R u121 Z2956 121),Z4342⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1207,Z6075,Z1207,Z1207⟩,Z2230,Z3424⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1509 62),(R Z6856 u98 98),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2348,Z3661⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5442 u63 63) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1794,(R (R Z7147 u98 98) u104 104),Z1794,Z1794⟩,(R u116 (R u114 Z2693 114) 116),Z3939⟩,⟨⟨(R Z833 u18 18),Z5670,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u7 Z1993 7),Z7639,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121),Z4506⟩⟩,⟨⟨⟨Z153,(R Z4911 u84 84),Z153,Z153⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6722,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,Z2248,Z3498⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1584,Z6885,Z1584,Z1584⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨Z650,Z5489,Z650,Z650⟩,⟨Z1825,(R (R Z7252 u28 28) u104 104),Z1825,Z1825⟩,(R u62 Z2787 62),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5715,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2047,Z7714,Z2047,Z2047⟩,(R u62 Z3181 62),Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4981,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1377,Z6757,Z1377,Z1377⟩,Z2267,Z3531⟩,⟨⟨Z444,(R Z5232 u86 86),Z444,Z444⟩,⟨(R u80 Z1640 80),(R Z6909 u98 98),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2448 u127 127),Z3810⟩,⟨⟨(R u7 Z716 7),(R (R Z5558 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,(R Z7343 u28 28),Z1902,Z1902⟩,Z2888,(R Z4214 u86 86)⟩,⟨⟨Z1129,(R (R Z5773 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318,(R (R Z4765 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z7843 u104 104),Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u7 Z317 7),(R (R Z5041 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1469,Z6835,Z1469,Z1469⟩,Z2318,Z3619⟩,⟨⟨Z519,(R (R (R Z5276 u63 63) u86 86) u127 127),Z519,Z519⟩,⟨Z1734,(R Z7043 u28 28),Z1734,Z1734⟩,Z2630,Z3866⟩,⟨⟨(R u80 Z799 80),(R (R Z5637 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z7596 u28 28),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4874 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z6431 u104 104),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,Z2236,Z3430⟩,⟨⟨Z334,(R (R (R Z5126 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨(R u62 Z1520 62),(R Z6860 u98 98),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2358 62),Z3672⟩,⟨⟨Z620,Z5451,Z620,Z620⟩,⟨Z1805,Z7167,Z1805,Z1805⟩,(R u116 Z2700 116),(R Z4002 u76 76)⟩,⟨⟨Z926,Z5678,Z926,Z926⟩,⟨(R u71 Z2016 71),(R Z7688 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3092 u52 52) u64 64),Z4554⟩⟩,⟨⟨⟨Z162,(R (R (R Z4920 u63 63) u84 84) u127 127),Z162,Z162⟩,⟨Z1341,(R Z6726 u104 104),Z1341,Z1341⟩,Z2252,Z3506⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u127 127),(R Z6891 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u126 Z2394 126),Z3733⟩,⟨⟨(R Z675 u16 16),Z5506,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1833,Z7262,Z1833,Z1833⟩,Z2832,(R Z4151 u84 84)⟩,⟨⟨(R Z1049 u53 53),(R (R Z5731 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,(R (R Z7733 u28 28) u98 98),Z2083,Z2083⟩,(R u62 Z3193 62),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4991,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1385,(R Z6769 u28 28),Z1385,Z1385⟩,Z2273,Z3547⟩,⟨⟨(R Z461 u26 26),(R Z5236 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u80 Z1652 80),Z6960,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2452 u127 127),Z3823⟩,⟨⟨(R u7 Z723 7),(R (R Z5585 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1911 117),(R Z7356 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u116 Z2909 116),(R Z4227 u86 86)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,(R Z7763 u28 28),Z2149,Z2149⟩,Z3333,(R (R Z4774 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4841 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1189,(R (R Z5872 u63 63) u127 127),Z1189,Z1189⟩,Z2219,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z5059 u84 84) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1485,(R (R Z6843 u28 28) u104 104),Z1485,Z1485⟩,Z2334,Z3635⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5297 u63 63) u86 86) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1773,Z7103,Z1773,Z1773⟩,(R u116 Z2645 116),Z3875⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5653,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z7608 u98 98),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,(R u57 Z3021 57),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z6519,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2240,Z3445⟩,⟨⟨(R u7 Z340 7),(R Z5130 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1559,Z6866,Z1559,Z1559⟩,(R u62 Z2365 62),Z3690⟩,⟨⟨Z631,Z5464,Z631,Z631⟩,⟨Z1815,(R Z7217 u28 28),Z1815,Z1815⟩,(R u116 Z2709 116),(R Z4022 u76 76)⟩,⟨⟨Z942,Z5691,Z942,Z942⟩,⟨(R u71 Z2022 71),(R Z7693 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u116 Z3105 116),Z4594⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z4934 u86 86),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z6739,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2256,Z3512⟩,⟨⟨(R u65 Z422 65),(R Z5176 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),Z6895,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2408,Z3754⟩,⟨⟨(R u80 Z682 80),Z5510,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u116 Z1854 116),(R Z7268 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2851 u53 53) u63 63),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨Z1080,Z5750,Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R Z7738 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3301 126),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5000,Z269,Z269⟩,⟨Z1389,(R Z6810 u98 98),Z1389,Z1389⟩,Z2280,Z3579⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5246 u63 63) u86 86) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1666 1),(R Z6972 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2475 u64 64),Z3828⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5593,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1925,Z7367,Z1925,Z1925⟩,(R (R Z2928 u104 104) u118 118),(R (R (R Z4249 u63 63) u86 86) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z5814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z7778,Z2162,Z2162⟩,Z3341,(R (R Z4782 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z6051,Z1197,Z1197⟩,Z2223,Z3415⟩,⟨⟨(R u71 Z326 71),(R (R Z5071 u84 84) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6849,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2344 u125 125),Z3645⟩,⟨⟨Z550,(R (R (R Z5312 u63 63) u86 86) u127 127),Z550,Z550⟩,⟨Z1790,(R Z7133 u28 28),Z1790,Z1790⟩,Z2656,Z3879⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5661,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u7 Z1986 7),Z7619,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121),Z4472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6713,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2244,Z3452⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1579 u63 63),(R Z6875 u104 104),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2380 126),Z3707⟩,⟨⟨Z644,Z5479,Z644,Z644⟩,⟨Z1819,Z7244,Z1819,Z1819⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5705,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2041,(R Z7705 u98 98),Z2041,Z2041⟩,(R u116 Z3117 116),Z4642⟩⟩,⟨⟨⟨Z194,(R (R Z4965 u63 63) u127 127),Z194,Z194⟩,⟨Z1372,Z6744,Z1372,Z1372⟩,Z2260,Z3521⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6900,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R Z2427 u63 63),Z3760⟩,⟨⟨(R u80 Z691 80),Z5525,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1893,(R Z7284 u104 104),Z1893,Z1893⟩,(R u117 Z2863 117),(R Z4194 u86 86)⟩,⟨⟨(R Z1099 u18 18),Z5758,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2119 121),(R (R Z7744 u28 28) u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3305 126),(R (R (R Z4751 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z5011 u63 63) u127 127),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1393,Z6815,Z1393,Z1393⟩,(R Z2290 u76 76),Z3610⟩,⟨⟨Z500,(R Z5256 u86 86),Z500,Z500⟩,⟨(R u65 Z1698 65),Z6988,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u80 Z2484 80),Z3854⟩,⟨⟨(R u71 Z746 71),Z5606,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1936,(R Z7578 u28 28),Z1936,Z1936⟩,(R u57 Z2943 57),Z4326⟩,⟨⟨(R u71 Z1161 71),(R (R Z5822 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R Z7799 u98 98),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3355,(R Z4804 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),Z5845,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z7824 u104 104),Z2194,Z2194⟩,Z3375⟩,⟨⟨(R u7 Z308 7),Z5034,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6831 u98 98),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2295,Z3616⟩,⟨⟨Z515,(R Z5268 u86 86),Z515,Z515⟩,⟨Z1714,(R Z6998 u28 28),Z1714,Z1714⟩,(R Z2501 u104 104),Z3862⟩,⟨⟨(R u80 Z788 80),(R (R Z5624 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1948,(R (R Z7592 u28 28) u104 104),Z1948,Z1948⟩,(R u121 Z2957 121),Z4350⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4866 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1217,Z6099,Z1217,Z1217⟩,Z2233,Z3425⟩,⟨⟨(R u71 Z331 71),(R Z5115 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1510 62),(R Z6857 u98 98),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 Z2351 62),Z3663⟩,⟨⟨Z599,Z5443,Z599,Z599⟩,⟨Z1797,(R Z7153 u104 104),Z1797,Z1797⟩,(R u116 (R u114 Z2694 114) 116),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨Z917,(R (R Z5671 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z7647 u28 28) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z155,(R Z4913 u84 84),Z155,Z155⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6723 u98 98),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2249,Z3501⟩,⟨⟨Z387,(R Z5148 u84 84),Z387,Z387⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,(R u126 Z2390 126),Z3716⟩,⟨⟨Z651,Z5492,Z651,Z651⟩,⟨Z1827,(R Z7253 u28 28),Z1827,Z1827⟩,(R u62 Z2792 62),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5716 u63 63) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2052,Z7719,Z2052,Z2052⟩,(R u62 Z3182 62),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4988,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1378,(R Z6759 u104 104),Z1378,Z1378⟩,Z2269,Z3534⟩,⟨⟨Z447,(R Z5233 u86 86),Z447,Z447⟩,⟨(R u80 Z1642 80),Z6911,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2449,Z3818⟩,⟨⟨(R u7 Z719 7),(R (R Z5565 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1903 117),Z7346,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2899 u52 52) u64 64),(R Z4215 u86 86)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z7755 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4838 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R (R Z5852 u63 63) u127 127),Z1182,Z1182⟩,Z2209,Z3384⟩,⟨⟨(R u71 Z318 71),(R (R Z5050 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1470,(R Z6839 u28 28),Z1470,Z1470⟩,Z2320,Z3620⟩,⟨⟨Z535,(R (R (R Z5284 u63 63) u86 86) u127 127),Z535,Z535⟩,⟨(R Z1735 u50 50),Z7049,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2632,Z3868⟩,⟨⟨(R u80 Z800 80),(R (R Z5646 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z7601,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z6493 u28 28),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2237,Z3437⟩,⟨⟨(R u7 Z335 7),(R Z5127 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,Z6863,Z1553,Z1553⟩,(R u62 Z2360 62),Z3675⟩,⟨⟨Z621,Z5452,Z621,Z621⟩,⟨Z1808,Z7177,Z1808,Z1808⟩,(R u116 (R u114 Z2703 114) 116),(R Z4006 u76 76)⟩,⟨⟨Z932,(R (R Z5679 u63 63) u127 127),Z932,Z932⟩,⟨(R u71 Z2018 71),(R Z7690 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4562⟩⟩,⟨⟨⟨Z163,(R Z4925 u86 86),Z163,Z163⟩,⟨Z1358,Z6727,Z1358,Z1358⟩,Z2253,Z3508⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u127 127),Z6892,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2396,Z3735⟩,⟨⟨(R Z676 u16 16),(R (R Z5507 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1836,(R Z7265 u98 98),Z1836,Z1836⟩,(R Z2848 u53 53),(R Z4154 u84 84)⟩,⟨⟨(R u117 Z1064 117),Z5736,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),(R Z7734 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨Z1386,Z6772,Z1386,Z1386⟩,Z2274,Z3550⟩,⟨⟨Z462,(R Z5237 u86 86),Z462,Z462⟩,⟨(R Z1654 u94 94),(R Z6961 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2453 u127 127),Z3824⟩,⟨⟨(R u7 Z725 7),(R (R Z5586 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1914 117),(R (R Z7357 u28 28) u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u116 Z2911 116),(R Z4242 u86 86)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5795 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z7765 u28 28),Z2151,Z2151⟩,Z3335,(R (R Z4775 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4842 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,Z6029,Z1193,Z1193⟩,Z2220,Z3390⟩,⟨⟨(R u71 Z322 71),(R (R Z5060 u84 84) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,(R Z6844 u28 28),Z1487,Z1487⟩,Z2336,Z3641⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5306 u63 63) u86 86) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1779,Z7124,Z1779,Z1779⟩,(R u116 Z2646 116),Z3876⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5654,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1977,(R Z7613 u104 104),Z1977,Z1977⟩,(R u57 Z3022 57),Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1250 57),(R Z6533 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2241,Z3446⟩,⟨⟨(R u7 Z341 7),(R Z5131 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1564,(R Z6869 u104 104),Z1564,Z1564⟩,(R u62 Z2367 62),Z3691⟩,⟨⟨Z632,Z5468,Z632,Z632⟩,⟨Z1816,Z7223,Z1816,Z1816⟩,(R u116 (R Z2717 u84 84) 116),(R Z4030 u76 76)⟩,⟨⟨Z943,(R (R Z5692 u63 63) u127 127),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z7694 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z3106 116),Z4602⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4935 u86 86),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z1366 u28 28),(R Z6740 u98 98),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2257,Z3515⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R Z6896 u104 104),Z1606,Z1606⟩,(R Z2422 u63 63),Z3756⟩,⟨⟨Z683,Z5518,Z683,Z683⟩,⟨(R u116 Z1864 116),(R Z7273 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u117 Z2852 117),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1090,(R (R Z5751 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u121 Z2112 121),(R (R Z7741 u28 28) u98 98),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3302 126),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5001 u63 63) u127 127),Z270,Z270⟩,⟨Z1390,Z6811,Z1390,Z1390⟩,Z2282,Z3589⟩,⟨⟨(R u90 Z485 90),(R Z5247 u86 86),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1669 1),(R Z6982 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R Z2477 u16 16) u64 64),Z3829⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5596,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1928,Z7392,Z1928,Z1928⟩,(R u57 Z2938 57),(R (R (R Z4250 u63 63) u86 86) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z7787 u104 104),Z2166,Z2166⟩,Z3351,(R (R (R (R Z4783 u63 63) u76 76) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4850 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z6057,Z1200,Z1200⟩,Z2224,Z3417⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6851 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2345 u125 125),Z3647⟩,⟨⟨Z555,Z5431,Z555,Z555⟩,⟨Z1791,Z7141,Z1791,Z1791⟩,Z2658,Z3881⟩,⟨⟨(R u1 Z823 1),(R (R Z5662 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z7623 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121),Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),Z6715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2245,Z3454⟩,⟨⟨(R u71 Z363 71),(R Z5141 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1580,Z6878,Z1580,Z1580⟩,(R u126 Z2382 126),Z3708⟩,⟨⟨Z646,(R (R Z5480 u63 63) u127 127),Z646,Z646⟩,⟨Z1820,Z7245,Z1820,Z1820⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4055 u86 86)⟩,⟨⟨(R Z968 u84 84),(R (R Z5706 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2042,(R (R Z7707 u98 98) u104 104),Z2042,Z2042⟩,(R Z3120 u122 122),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z6753,Z1373,Z1373⟩,Z2261,Z3522⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6904,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2428,Z3762⟩,⟨⟨(R u80 Z693 80),(R (R Z5531 u63 63) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1894 u53 53),Z7287,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2864 117),(R Z4206 u86 86)⟩,⟨⟨Z1100,Z5759,Z1100,Z1100⟩,⟨(R u121 Z2121 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3306 126),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z297 u86 86),Z5014,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 Z1421 90),Z6822,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2291 u76 76),Z3611⟩,⟨⟨Z503,(R (R (R Z5257 u63 63) u86 86) u127 127),Z503,Z503⟩,⟨(R u65 Z1700 65),(R (R Z6993 u28 28) u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u80 Z2487 80),Z3858⟩,⟨⟨(R u71 Z748 71),(R (R Z5607 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z7588 u28 28),Z1937,Z1937⟩,(R u57 Z2945 57),Z4330⟩,⟨⟨(R u71 Z1163 71),Z5830,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z7808 u98 98) u104 104),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3357,(R Z4811 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24048 ok24048)
