import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16510681304) (lf 7453250302382673575962) (lf 90117)) (node (lf 53330676293663) (lf 1144013270459334708) (lf 53330676293663) (lf 53330676293663)) (node (lf 450601) (lf 8634031084182186917932) (lf 450601) (lf 450601)) (node (lf 14967087307) (lf 972885279906660420) (lf 14967087307) (lf 14967087307))) (node (node (lf 106507) (lf 3211559) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 1144030862041055243) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15235326147) (lf 1008905279289163828) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 6494001586253917896712) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11879456909) (lf 3375445) (lf 11879456909) (lf 11879456909)) (node (lf 8633859947400709554314) (lf 8855301932278463594524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 112163071557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 8191029985643268849676) (lf 1925227) (lf 1925227))) (node (node (lf 172041) (lf 3506557) (lf 172041) (lf 172041)) (node (lf 106114751783085) (lf 116559507521576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 8634031101774372962380) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913489) (lf 7453232284685629177876) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1138823) (lf 1720444884832075870) (lf 7231889378995314442276) (lf 1138823)) (node (lf 1008894837821505680) (lf 1053944576715079738) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 102816283967642) (lf 9372026947921477763116) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810589) (lf 7969624018563054534664) (lf 1810589) (lf 1810589))) (node (node (lf 112710479126669) (lf 3211569) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241189) (lf 7084306414808068325404) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284410613892) (lf 112162400469046) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139018789) (lf 7231916385199915925512) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (node (lf 11068316684945203691532) (lf 8486457122796149047324) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989323) (lf 8634040102376557953088) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 7231862344203410636812) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6862900449933387776138) (lf 954848888546885643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8855301943827497320616) (lf 963862685945610280) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311307415701) (lf 8855491114249139077204) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 7305631311597431685142) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8191147093527231856678) (lf 1409392645)) (node (lf 15235113123) (lf 13691347020) (lf 15235113123) (lf 15235113123)) (node (lf 12953510047) (lf 7822284277342989189172) (lf 12953510047) (lf 12953510047)) (node (lf 15101321431) (lf 6124994647185017716744) (lf 15101321431) (lf 15101321431))) (node (node (lf 385031) (lf 3391803) (lf 385031) (lf 385031)) (node (lf 7046766601) (lf 8486276978811053899804) (lf 7046766601) (lf 7046766601)) (node (lf 1035941177349128326) (lf 8486466144289054965814) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 8560199052099731406856) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670533) (lf 3342697) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719399) (lf 94569274638376) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 131955086458956) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 7453367388276404027404) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121506840682651) (lf 1035920282600914984) (lf 121506840682651) (lf 121506840682651)) (node (lf 12550856883) (lf 7896017206044386557996) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 1053968763756265572) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 7674611229068567592982) (lf 811091) (lf 811091)))) (node (node (node (lf 73735) (lf 3277079) (lf 8781650096957661364312) (lf 73735)) (node (lf 95119098552453) (lf 15704342539) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144016572148727966) (lf 7822338320538517733428) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 53332690018385) (lf 7305631303900850290696) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (node (lf 1044931881915941000) (lf 819740900799725596) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772246211) (lf 126456320278586) (lf 15772246211) (lf 15772246211)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 819742003734659206) (lf 3482023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416622125) (lf 810740298614734888) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322190992) (lf 126458870415456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203907735783) (lf 6272586620770541846548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080595991) (lf 94564711235595) (lf 2080595991) (lf 2080595991)) (node (lf 99517749035156) (lf 8633941012189639344172) (lf 99517749035156) (lf 99517749035156)) (node (lf 8191327264458147414166) (lf 891795197846405142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8191291199919214952470) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 155659) (lf 1900760) (lf 6272631663363885400096) (lf 155659)) (node (lf 4362346513) (lf 12214255627) (lf 4362346513) (lf 4362346513)) (node (lf 532521) (lf 8855401020266358947884) (lf 532521) (lf 532521)) (node (lf 14967005387) (lf 999913474740699216) (lf 14967005387) (lf 14967005387))) (node (node (lf 1155211) (lf 3326247) (lf 1155211) (lf 1155211)) (node (lf 127005338443943) (lf 1053959967663112203) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161633475) (lf 1053941275965554740) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 7674593206973476683784) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14026940553) (lf 3490133) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 12885721152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355992209000575549482) (lf 6272586616372495335436) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 729121) (lf 3408255) (lf 729121) (lf 729121)) (node (lf 132504104607919) (lf 126455112319016) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 1035940071327170636) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 7674611227969055965204) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1204363) (lf 17114783967) (lf 8560054952304818077732) (lf 1204363)) (node (lf 1335331) (lf 12885426183) (lf 1335331) (lf 1335331)) (node (lf 4094124061) (lf 8264961099116549947444) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 6051198663690790535176) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552966797) (lf 3375413) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782921) (lf 8264898035527627112476) (lf 2751782921) (lf 2751782921)) (node (lf 116561924366468) (lf 12214632502) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134604255219358924836) (lf 7969786148149640167432) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 963856088875843612) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1053947873035321408) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 8781388846397831544844) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 15944730714125) (lf 1053928081825431563) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827363070096) (lf 1035920280117870632) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 990909030104334484) (lf 9371954913417183887446) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367650955440) (lf 8560009908611962896406) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 8191246172719034187814) (lf 9463472261)) (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (node (lf 12550856879) (lf 8633941016587685855284) (lf 12550856879) (lf 12550856879)) (node (lf 123710025162959) (lf 7305586267904576503816) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81605370723245044590002182) (lf 3408193) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121824393) (lf 7084360458003596869660) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 8634085132875273601078) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 8191327221019652587528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 954848892909928580) (lf 3457387) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7449468967) (lf 8264916056523206393896) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 14227898452) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438324327) (lf 8560199054298754662412) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121506840682645) (lf 810742500255236140) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550824083) (lf 8633886968994110799916) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1144042956669141092) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 810742502202319010) (lf 16107044875) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1441187618913386528) (lf 9371864822732938641460) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401457315872) (lf 8191075019440519381000) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 8264979100320919928860) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921869) (lf 8486421110491804434490) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 3424627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416605737) (lf 100066832859176) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653840) (lf 15435874404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773485287) (lf 6125039689778361270292) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805829783) (lf 1080958477897957420) (lf 10805829783) (lf 10805829783)) (node (lf 11437512780695877238806) (lf 123156845821996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 747685507328426016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8560289131788860375062) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548883) (lf 1007677) (lf 6272640670563140157472) (lf 548883)) (node (lf 106113677910173) (lf 1144014369970962486) (lf 106113677910173) (lf 106113677910173)) (node (lf 32439015923739) (lf 1035922479141126188) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060556353738) (lf 5903588682303826657288) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 139646433263627) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 8855473082258443518004) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 8781397851398063046664) (lf 6778806339) (lf 6778806339))) (node (node (lf 7674638256168252833928) (lf 3424599) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538124898341) (lf 128653330300956) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 139650862661696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407546245347) (lf 8781343810401557757964) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 32437673631771) (lf 1105931) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766673) (lf 7896125290236420390952) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974708232082422267924) (lf 8634085149367948017748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 7453367392674450538516) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7674737337554715590692) (lf 1597587)) (node (lf 11208532131) (lf 963875879145439243) (lf 11208532131) (lf 11208532131)) (node (lf 4094074925) (lf 7084387492795500675124) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 7231790284410349322248) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 7527046286980976582794) (lf 3506485) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 6715389547731715719196) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736546106338197510) (lf 139650191573046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 7674728314962298044424) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3557007381) (lf 3506533) (lf 3557007381) (lf 3557007381)) (node (lf 130303739076749) (lf 1035913683048103964) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 9371981922920320254016) (lf 16040730831) (lf 16040730831)) (node (lf 15906726093) (lf 7305676342096147333132) (lf 15906726093) (lf 15906726093))) (node (node (lf 33537050976269) (lf 774711497837576203) (lf 33537050976269) (lf 33537050976269)) (node (lf 3959873587) (lf 9371999924124690235432) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1035951066443448416) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 6493992586751244533782) (lf 958547) (lf 958547)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 8781695105466144456742) (lf 10000375941)) (node (lf 55528894341157) (lf 15033524320) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114292383) (lf 116560312827956) (lf 17114292383) (lf 17114292383)) (node (lf 14967038159) (lf 8191029983444245594120) (lf 14967038159) (lf 14967038159))) (node (node (lf 1433745) (lf 3178821) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 7896017197248293535772) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328513094792527882) (lf 9371999931821271629878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 954862087519248516) (lf 3244399) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16040468655) (lf 8855211866882985787432) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 139652204838996) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 6124994653782087483412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 990879889489084564) (lf 864785690750451723) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074917) (lf 8486322023603420708908) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415255) (lf 666609718919331852) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8191237156723686408214) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9740061023700435124228) (lf 3473693) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 810742502202318980) (lf 17046683659) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4765294659) (lf 8634031088580233429044) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 6272631650169745866760) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 9371783744745506291740) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 1008908577824047162) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13282160193960349040680) (lf 6124994649384040972300) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2214780937) (lf 3449251) (lf 2214780937) (lf 2214780937)) (node (lf 35737416572945) (lf 8855274917277769089064) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933395) (lf 128658296356966) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452495) (lf 8191075026037589147668) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302683) (lf 864790093561856052) (lf 1302683) (lf 1302683)) (node (lf 12282290327) (lf 131952938975276) (lf 12282290327) (lf 12282290327)) (node (lf 6510288983) (lf 936836691678330912) (lf 6510288983) (lf 6510288983)) (node (lf 2023607) (lf 6272613645666841002010) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1138821) (lf 1933532) (lf 6494001601647080685604) (lf 1138821)) (node (lf 123705863938193) (lf 954865381221548043) (lf 123705863938193) (lf 123705863938193)) (node (lf 94905178115550791936065562) (lf 8634112148975479734316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122059885199514) (lf 6493884492663606050824) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 81000833945388945089052676) (lf 3457325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 1080992562758418538) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 102266795671606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 7674611221371986198536) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 8486421093999130017820) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 130307900334251) (lf 7231844329804901122060) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 10537361555) (lf 10469212167) (lf 10537361555) (lf 10537361555)) (node (lf 132504104607913) (lf 9371864816135868874792) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307530437) (lf 1144030862041186388) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192074417) (lf 7674755343157132083220) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 872488965) (lf 3293443) (lf 8560054953404329705510) (lf 872488965)) (node (lf 11476983971) (lf 1144019866924613643) (lf 11476983971) (lf 11476983971)) (node (lf 12953542831) (lf 837768493448773684) (lf 12953542831) (lf 12953542831)) (node (lf 12913153249393488019486) (lf 8781316786604770230280) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385041) (lf 3178809) (lf 385041) (lf 385041)) (node (lf 57727112224777) (lf 7527046286976412385308) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393151171) (lf 8265096208204882935862) (lf 118211393151171) (lf 118211393151171)) (node (lf 65427854647335) (lf 7969885227341442498568) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062944631225090188) (lf 9371999917527620468764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 123158993305676) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 8560054939110678544396) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478020865789331144716) (lf 11275395112) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 8855473106447699329120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 7674593214670058078230) (lf 974899) (lf 974899)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 8781560015069509140550) (lf 13221666949)) (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (node (lf 1144019870952112302) (lf 126455917625396) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 17114587295) (lf 6272586614173472079880) (lf 17114587295) (lf 17114587295))) (node (node (lf 1695883) (lf 3211591) (lf 1695883) (lf 1695883)) (node (lf 1044931881915957412) (lf 8855247889082935050268) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772262603) (lf 116560715481146) (lf 15772262603) (lf 15772262603)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5838921751) (lf 3375473) (lf 5838921751) (lf 5838921751)) (node (lf 1433767) (lf 98967321215016) (lf 1433767) (lf 1433767)) (node (lf 123709085556881) (lf 128657222615126) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090855) (lf 7969669061156398088212) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302559) (lf 11543863340) (lf 1302559) (lf 1302559)) (node (lf 93091568025196665124454420) (lf 102266124582956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 738671711003901972) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 7969885235038023893014) (lf 958549) (lf 958549)))) (node (node (node (lf 92368171745412) (lf 3195173) (lf 92368171745412) (lf 92368171745412)) (node (lf 56628540203047) (lf 1080976068271767563) (lf 56628540203047) (lf 56628540203047)) (node (lf 6644359235) (lf 963869283015376948) (lf 6644359235) (lf 6644359235)) (node (lf 123709890961617) (lf 7674584199774221926408) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436088337) (lf 3211601) (lf 5436088337) (lf 5436088337)) (node (lf 129205167038635) (lf 7896071240443822080028) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 1080966172667314234) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 7305586270103599759372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5972877321) (lf 3391869) (lf 5972877321) (lf 5972877321)) (node (lf 91882494649641645491191824) (lf 864783494143279144) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1745107) (lf 139653681234026) (lf 1745107) (lf 1745107)) (node (lf 9372026984762365821102) (lf 7231862348601457147924) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1826975) (lf 12080734260) (lf 1826975) (lf 1826975)) (node (lf 3691421737) (lf 8633995055385167888428) (lf 3691421737) (lf 3691421737)) (node (lf 15101272279) (lf 909820591472197674) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 7453232287984164061210) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155653) (lf 2015464) (lf 7453376403172240179226) (lf 155653)) (node (lf 4362346525) (lf 1144013269854748683) (lf 4362346525) (lf 4362346525)) (node (lf 4362510377) (lf 9371900847131911159852) (lf 4362510377) (lf 4362510377)) (node (lf 14967087259) (lf 999906877670932548) (lf 14967087259) (lf 14967087259))) (node (node (lf 221195) (lf 3227943) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1008923973335646294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 8634085131775761973300) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 7231871349203642138632) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14026940557) (lf 3391829) (lf 14026940557) (lf 14026940557)) (node (lf 8633913991695816810634) (lf 9371810766343270563868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301325) (lf 116561118134336) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076604459) (lf 8781325796003048243212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 729109) (lf 3539325) (lf 729109) (lf 729109)) (node (lf 132503030849709) (lf 117659019165736) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 6494019607249497178132) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 7453250307880231714852) (lf 1204359)) (node (lf 1008911880453079196) (lf 1080966174479351866) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362575931) (lf 100067638165556) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3244337) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670247) (lf 92369446043676) (lf 3288670247) (lf 3288670247)) (node (lf 112163408068740) (lf 116560447045686) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134604255219359170628) (lf 7305703361494888349704) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 14161207443) (lf 3473761) (lf 14161207443) (lf 14161207443)) (node (lf 11068316686594672459788) (lf 8634031075386093895708) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731147) (lf 1008911876358930496) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 7305649320498383061004) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 8855234388183685070992) (lf 8855401018067335692328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330671253) (lf 9371999948313946046548) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 7674566193072293806102) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8560081975002093977638) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 14228185172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114341559) (lf 8265006135112823734324) (lf 17114341559) (lf 17114341559)) (node (lf 15101321423) (lf 6272568599774962565128) (lf 15101321423) (lf 15101321423))) (node (node (lf 385055) (lf 3473723) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 8633850931400998748188) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575395639430) (lf 8634040096878999814198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 7969930263337716285448) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 117110136348821) (lf 3359083) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 7527046293573482151976) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 139651667968076) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 7453376395475658784780) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86322065875085) (lf 1053934681110429736) (lf 86322065875085) (lf 86322065875085)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1080990361923141732) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 99517145063557) (lf 15704612970) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 918833286741590068) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 7453205256490795139080) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 8633895967397272535068) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 128655343566906) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 963857191810515078) (lf 3506545) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416622121) (lf 8486313014205142695976) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080978823360118928) (lf 128657893703776) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192058031) (lf 7231817312605183361044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375596059) (lf 1035922479140667399) (lf 6375596059) (lf 6375596059)) (node (lf 12148048020) (lf 112161729380396) (lf 12148048020) (lf 12148048020)) (node (lf 9076798002144061571222) (lf 936831194120192022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8781587010278994346006) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 286731) (lf 1040507) (lf 7231862355198526914592) (lf 286731)) (node (lf 6509830161) (lf 12214951990) (lf 6509830161) (lf 6509830161)) (node (lf 1405158271735988264) (lf 1008900881242652716) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14967005339) (lf 5460866824533992112136) (lf 14967005339) (lf 14967005339))) (node (node (lf 1269899) (lf 3162411) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 123152013983755) (lf 127005875314855) (lf 127005875314855)) (node (lf 15235375299) (lf 1080962874132430900) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 3539285) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 126456722931776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355992209000575352874) (lf 7231817308207136849932) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 729097) (lf 3441023) (lf 729097) (lf 729097)) (node (lf 106114751766697) (lf 128654135607336) (lf 106114751766697) (lf 106114751766697)) (node (lf 46734814781461) (lf 1053954470105088076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138928) (lf 8781415872393642328084) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1335435) (lf 17114718431) (lf 7231916400593078714404) (lf 1335435)) (node (lf 2617548835) (lf 12886007872) (lf 2617548835) (lf 2617548835)) (node (lf 4362575925) (lf 819754094939258932) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 6124985639985762959368) (lf 14832803997) (lf 14832803997))) (node (node (lf 6346382602072256233604) (lf 3391797) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7046766631) (lf 756690506016423964) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8560081958509419560968) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 8634040082585348653084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1080969471202197568) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 6272640659568023879692) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 33537051025421) (lf 1080949679992307723) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466419) (lf 1053934678895788072) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 1035945568885309526) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1085497268139327664) (lf 8781370837496880168982) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 8560199068592405823526) (lf 10000343173)) (node (lf 29140078370853) (lf 14362435670) (lf 29140078370853) (lf 29140078370853)) (node (lf 12550856863) (lf 8855301945472603127860) (lf 12550856863) (lf 12550856863)) (node (lf 140202833862871) (lf 7453160220494521352200) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1187979) (lf 3473729) (lf 1187979) (lf 1187979)) (node (lf 128104984289447) (lf 98966515908636) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175202411205714526218) (lf 9371954895824997842998) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805324288199) (lf 8781623031379431981064) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 954862087519248530) (lf 3506539) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 774711501595705384) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 126458065109076) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826438324271) (lf 8781559983183671934988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121506840682637) (lf 819749693805658123) (lf 121506840682637) (lf 121506840682637)) (node (lf 1482805) (lf 8855247897879028072492) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 747672313188892680) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 774711505958748292) (lf 16107266160) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953460897) (lf 7896161325630509187124) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457250336) (lf 8560009900915381501960) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1140957193) (lf 3375437) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 837755299309240348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 9371864826031473524794) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214780949) (lf 3473779) (lf 2214780949) (lf 2214780949)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 15704342628) (lf 1728595) (lf 1728595)) (node (lf 131407411994831) (lf 6272613642368306118676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1319071) (lf 1144008871808172043) (lf 1319071) (lf 1319071)) (node (lf 12282388647) (lf 11543543852) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 792721503199559712) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 8781650060673777647638) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 548899) (lf 958525) (lf 7453232291282698944544) (lf 548899)) (node (lf 123705863954589) (lf 864793387331960843) (lf 123705863954589) (lf 123705863954589)) (node (lf 11585104750433446281258) (lf 1053936877919043628) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122060556353690) (lf 6051162634893771505672) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 42333143932933) (lf 3326251) (lf 42333143932933) (lf 42333143932933)) (node (lf 8486322021408760414342) (lf 1053968765702455398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 9371981916323250487348) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 6494019600652427411464) (lf 7181492323) (lf 7181492323))) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7896125303430559924288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407546245323) (lf 6051252709085342334988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10404224882845061103626) (lf 774704900767711243) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 132504104607917) (lf 8265060171711282511912) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308434414017740820) (lf 1035944469373681748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107217) (lf 7674728321559367811092) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597603) (lf 3195139) (lf 8781541981979301953572) (lf 1597603)) (node (lf 11476967587) (lf 1008911876090232843) (lf 11476967587) (lf 11476967587)) (node (lf 4094074909) (lf 102266661453876) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701911) (lf 7674512142180183867400) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7527046286980775231620) (lf 3522869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727649128485) (lf 6862963500321660567580) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027736550504384708614) (lf 918834386253217846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 56631493189671) (lf 7969876220142187741192) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5704491029) (lf 3539301) (lf 5704491029) (lf 5704491029)) (node (lf 792728653582860428) (lf 1053928081826021404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 9371999937318829768768) (lf 13893198023) (lf 13893198023)) (node (lf 15906726061) (lf 7453250294686092181516) (lf 15906726061) (lf 15906726061))) (node (node (lf 10477894764999764770828) (lf 810740300963545128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3691405331) (lf 9372026945722454507560) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470535) (lf 1053965465221365856) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007735) (lf 7231862349700968775702) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 8560081977201117233194) (lf 11074117765)) (node (lf 55528894275589) (lf 1106020) (lf 55528894275589) (lf 55528894275589)) (node (lf 17114259631) (lf 117659824472116) (lf 17114259631) (lf 17114259631)) (node (lf 17114587351) (lf 8559964864919107715080) (lf 17114587351) (lf 17114587351))) (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 810733701544968220) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 105565599039546) (lf 13893214411) (lf 13893214411)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 9371720700947792756776) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 123159664394326) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567638062) (lf 7231799298206673846292) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 990879889489084556) (lf 11543085063) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094074901) (lf 8633895976193365557292) (lf 4094074901) (lf 4094074901)) (node (lf 122609976631495) (lf 882782501033508876) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8560172038198548529174) (lf 1728691) (lf 1728691)))) (node (node (node (lf 756683911430455428) (lf 3490077) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368103) (lf 17046790270) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 8855392017465150701620) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 6493992579054663139336) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3288473609) (lf 3490125) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 105563585773596) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 8486511182484352008250) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1621353597059760168) (lf 6272568601973985820684) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 270359) (lf 3187075) (lf 270359) (lf 270359)) (node (lf 62126769446953) (lf 105564391079976) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151171) (lf 131956831289446) (lf 5839151171) (lf 5839151171)) (node (lf 9372026984762366017742) (lf 8781370836397368541204) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14966579355) (lf 12080021511) (lf 14966579355) (lf 14966579355)) (node (lf 16577388695) (lf 139649520484396) (lf 16577388695) (lf 16577388695)) (node (lf 6510288981) (lf 792724802137096230) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 7231844337501482516506) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 7674593222366639472676) (lf 1204357)) (node (lf 123708011454621) (lf 1008908577555300363) (lf 123708011454621) (lf 123708011454621)) (node (lf 12550824107) (lf 8855473077860397006892) (lf 12550824107) (lf 12550824107)) (node (lf 1843421) (lf 7231754255613330292744) (lf 1843421) (lf 1843421))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 1144042956669141003) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289283) (lf 837769592960401462) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 7969759126551875895304) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013707411) (lf 3342687) (lf 12013707411) (lf 12013707411)) (node (lf 33538124849165) (lf 8633995046589074866204) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 954868680830386240) (lf 6376005711) (lf 6376005711)) (node (lf 130307900137643) (lf 6125057699778824273932) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12550643867) (lf 10470088732) (lf 12550643867) (lf 12550643867)) (node (lf 132503030800529) (lf 954855486690852904) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530389) (lf 8634112170965712289876) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856721) (lf 6051252714582900473878) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7231916401692590342182) (lf 1409359877)) (node (lf 12013854883) (lf 13690830855) (lf 12013854883) (lf 12013854883)) (node (lf 12953542815) (lf 8855274923874838855732) (lf 12953542815) (lf 12953542815)) (node (lf 12913288357932668928030) (lf 5682272789415183171592) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 253963) (lf 3227961) (lf 253963) (lf 253963)) (node (lf 3288670217) (lf 7822194192156302082076) (lf 3288670217) (lf 3288670217)) (node (lf 127008023044291) (lf 954863183272247350) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 8191246156226359771144) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108525670547) (lf 3457383) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693858444) (lf 6641602578033813061672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 13691027532) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218401956012) (lf 8781415867995595816972) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10478020867438799912972) (lf 11275427880) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12550840499) (lf 98967589650476) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 9371981940512506298464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007715) (lf 7969741119849947774998) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221798021) (lf 3260687) (lf 8191291226307494019142) (lf 13221798021)) (node (lf 99517145063587) (lf 15435874315) (lf 99517145063587) (lf 99517145063587)) (node (lf 1144019870952112286) (lf 128654940913716) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 140202699579599) (lf 6051252706886319079432) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 9371756723147742019612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893198019) (lf 117660227125306) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546408279781031942) (lf 3408241) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 7822230227550390878248) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 131955757547606) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 8781325800401094754324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214846491) (lf 918828887084204043) (lf 2214846491) (lf 2214846491)) (node (lf 99517816152213) (lf 837764095402262572) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 882786899080019988) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 8191246163922941165590) (lf 958517) (lf 958517)))) (node (node (node (lf 92368641532038) (lf 3227941) (lf 92368641532038) (lf 92368641532038)) (node (lf 88858040197222780681601030) (lf 1008922871206674443) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 8486466143189543338036) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 8191093033839028895752) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436219409) (lf 3244369) (lf 5436219409) (lf 5436219409)) (node (lf 102816082649251) (lf 864776897073512476) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 1144016568390025274) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257833) (lf 7453160222693544607756) (lf 15638257833) (lf 15638257833))) (node (node (lf 729111) (lf 3416479) (lf 729111) (lf 729111)) (node (lf 91882494649641645491159056) (lf 8486367057400671240232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916739) (lf 139654083887216) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762097385646) (lf 7305649324896429572116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1318945) (lf 954862086377865268) (lf 1318945) (lf 1318945)) (node (lf 450613) (lf 9371864818334892130348) (lf 450613) (lf 450613)) (node (lf 15101272277) (lf 891820486613844036) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 6494019610548032061466) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 286725) (lf 2015448) (lf 8781559990880253329434) (lf 286725)) (node (lf 6509830173) (lf 12214255623) (lf 6509830173) (lf 6509830173)) (node (lf 532533) (lf 8486466138791496826924) (lf 532533) (lf 532533)) (node (lf 14832787659) (lf 1044942873944719428) (lf 14832787659) (lf 14832787659))) (node (node (lf 352267) (lf 3260711) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 117656804687958) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 7305658325498614562824) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10805715081) (lf 3424597) (lf 10805715081) (lf 10805715081)) (node (lf 8633913990596238000266) (lf 112160655638556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323533) (lf 117660629778496) (lf 130306155323533) (lf 130306155323533)) (node (lf 58830516477995) (lf 6051225687487578062860) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 270345) (lf 3359103) (lf 270345) (lf 270345)) (node (lf 106114751783081) (lf 123156577386536) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728707) (lf 8634040108973627719756) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 7231889370199221420052) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335431) (lf 140204310388959) (lf 7674611236765148987428) (lf 1335431)) (node (lf 1008911880453079184) (lf 1144016568389681163) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4094124085) (lf 7822239241346715402292) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 5682263782215928414216) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049477) (lf 3309873) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786663433) (lf 7527028272577902870556) (lf 26940786663433) (lf 26940786663433)) (node (lf 116561454579844) (lf 117659958689846) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134604255219359170596) (lf 7453277314084833198088) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292645) (lf 8855392004271011168284) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 8634085138372831739968) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 7453223273088327909388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 18143888236565) (lf 1008892084880637963) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497320592) (lf 1008898682219397160) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990910679573217476) (lf 9372026969911710318676) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1085498367919587504) (lf 7969714098252183502870) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8781442903887011250214) (lf 4630618117)) (node (lf 1351717) (lf 14227767307) (lf 1351717) (lf 1351717)) (node (lf 17114341551) (lf 864790091213045812) (lf 17114341551) (lf 17114341551)) (node (lf 17114603743) (lf 6493929528659879837704) (lf 17114603743) (lf 17114603743))) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 9371720694350722990108) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865442438) (lf 8855401025763917086774) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 8191291192222633558024) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117110136283269) (lf 3391851) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154468903) (lf 7822194198753371848744) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 117661971955796) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 8781541968785162420236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121506572230805) (lf 1080956277062172679) (lf 121506572230805) (lf 121506572230805)) (node (lf 12282388627) (lf 810742497637990444) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1144040757645852772) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 7969786155846221561878) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 16107044871) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575921) (lf 8486421107193269551156) (lf 4362575921) (lf 4362575921)) (node (lf 53332287299617) (lf 7674566185375712411656) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 7084387479601361141788) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 131953878499386) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 963870385950048390) (lf 3359091) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62125695688745) (lf 8855247895680004816936) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966672) (lf 131956428636256) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 8191048004439824875540) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6375596055) (lf 1053936877918584843) (lf 6375596055) (lf 6375596055)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 765696607303057434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8191327228716233981974) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548875) (lf 1007723) (lf 7305649331493499338784) (lf 548875)) (node (lf 6510092321) (lf 963870384875814966) (lf 6510092321) (lf 6510092321)) (node (lf 1531963) (lf 8486511174787770613804) (lf 1531963) (lf 1531963)) (node (lf 14966939803) (lf 5534653800828964536328) (lf 14966939803) (lf 14966939803))) (node (node (lf 1400971) (lf 3195179) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 128649974808587) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 1144013269855141940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8191102041038283653128) (lf 6913040483) (lf 6913040483))) (node (node (lf 14027071633) (lf 3359063) (lf 14027071633) (lf 14027071633)) (node (lf 33538393350187) (lf 10469802012) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707800064226900869260) (lf 128655746220096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355992207350703931434) (lf 7305604284502109274124) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 10330573015638220111880) (lf 3473791) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 97318390276241) (lf 131952670539816) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486623812) (lf 1144026463994675276) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792661942320) (lf 7231916391796985692180) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597579) (lf 140204243271902) (lf 7453277329477995986980) (lf 1597579)) (node (lf 2885984291) (lf 12885426187) (lf 2885984291) (lf 2885984291)) (node (lf 4362575917) (lf 8486322028001467220020) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 6272559592575707807752) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3424565) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727112241161) (lf 8633832917002489233436) (lf 57727112241161) (lf 57727112241161)) (node (lf 56630687883331) (lf 128655075131446) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 8781442887394336833544) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5704425491) (lf 3424613) (lf 5704425491) (lf 5704425491)) (node (lf 130304007577765) (lf 1008892085149630492) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1144019866924908608) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 7453232280287582666764) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143888187405) (lf 1080949681804935196) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691421747) (lf 1080956277062664232) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1053959967663226966) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 6125057705276382412822) (lf 974965) (lf 974965)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 8191291208715307974694) (lf 11074084997)) (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114292407) (lf 9371810779537410097204) (lf 17114292407) (lf 17114292407)) (node (lf 123710025162911) (lf 7674521149379438624776) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1187975) (lf 3522881) (lf 1187975) (lf 1187975)) (node (lf 128104447402121) (lf 7527082315773431414812) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 1053942375477182518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 8781695088973470040072) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 954862087049461892) (lf 3539307) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879702695) (lf 8486276985408123666472) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 128657088397396) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332567834702) (lf 5903633724897170210836) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121506572181645) (lf 837764092583575563) (lf 121506572181645) (lf 121506572181645)) (node (lf 3557187621) (lf 9371756731943835041836) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415303) (lf 936823497538797576) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1368199) (lf 3326235) (lf 1368199) (lf 1368199)) (node (lf 810740302977712260) (lf 17046683655) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953452704) (lf 954862083760619572) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 8781370829800298774536) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2214731789) (lf 3391821) (lf 2214731789) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 8486340029205837201436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 5903633720499123699724) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675913) (lf 3506547) (lf 1543675913) (lf 1543675913)) (node (lf 35737416605713) (lf 7822257249148155150376) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 16107044964) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 7231844334202947633172) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14966595743) (lf 819754097288069172) (lf 14966595743) (lf 14966595743)) (node (lf 12282388631) (lf 126455380754476) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348821) (lf 792721503602212896) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 6051252716781923729434) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 77978150488493595035746308) (lf 208915397509180) (lf 7453250305681208459296) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 12483354682) (lf 123708011454623) (lf 123708011454623)) (node (lf 11585104750433446281242) (lf 1080958476085919788) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122060556288154) (lf 6124949611188743929864) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 42334217805837) (lf 3375405) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707362447494) (lf 1080990363466727526) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55531042021381) (lf 9371999930721760002100) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772475619) (lf 7231889363602151653384) (lf 15772475619) (lf 15772475619))) (node (node (lf 5570256915) (lf 3162463) (lf 5570256915) (lf 5570256915)) (node (lf 33538124898317) (lf 139648446742556) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 918839883811356736) (lf 1695823) (lf 1695823)) (node (lf 131407546245291) (lf 6125039685380314759180) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10671595675) (lf 810733704162213916) (lf 10671595675) (lf 10671595675)) (node (lf 132503030833297) (lf 918826689671823400) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486509076) (lf 1053958868151599188) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507192107185) (lf 8191237155624174780436) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 8781587017975575740452) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 105559827677195) (lf 12013838499) (lf 12013838499)) (node (lf 4094009373) (lf 7822257255745224917044) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 7969660047360073564168) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 139275) (lf 3359031) (lf 139275) (lf 139275)) (node (lf 2751766537) (lf 7084324429206577840156) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504854511622) (lf 8633995060882726027318) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 65428391780423) (lf 8781532959386884407304) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5704687637) (lf 3359079) (lf 5704687637) (lf 5704687637)) (node (lf 1062946280693907620) (lf 1144000075715608604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 16175177933) (lf 7674611223571009454092) (lf 16175177933) (lf 16175177933))) (node (node (lf 10478020867438799962132) (lf 819747500218302504) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3959840803) (lf 6715425585324827770924) (lf 3959840803) (lf 3959840803)) (node (lf 65427317907527) (lf 1080987063388242016) (lf 65427317907527) (lf 65427317907527)) (node (lf 974947) (lf 7231871356900223533078) (lf 974947) (lf 974947)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 7674755355251759988778) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 819211) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114259615) (lf 123157382692916) (lf 17114259615) (lf 17114259615)) (node (lf 14967038111) (lf 8781325793804024987656) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302667) (lf 3227973) (lf 1302667) (lf 1302667)) (node (lf 128104984289417) (lf 8486313007608072929308) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980291) (lf 864793389747929146) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3691175955) (lf 3309935) (lf 3691175955) (lf 3691175955)) (node (lf 1433771) (lf 6862999535715749363752) (lf 1433771) (lf 1433771)) (node (lf 132506252353743) (lf 14362116182) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332299202606) (lf 7305586274501646270484) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 990878240020267148) (lf 11543830572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3557072917) (lf 9371765739143089799212) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 909804098797781004) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 8781532967083465801750) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 79174032212100) (lf 3522845) (lf 79174032212100) (lf 79174032212100)) (node (lf 56628540153895) (lf 112156897542155) (lf 56628540153895) (lf 56628540153895)) (node (lf 5570601027) (lf 9371900851529957670964) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 7231862342004387381256) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5435957257) (lf 3539277) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 7527136358968959959068) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 8855446063959214129210) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1621357445551800360) (lf 6493929530858903093260) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 5972959255) (lf 3219847) (lf 5972959255) (lf 5972959255)) (node (lf 91880723694654925561987088) (lf 7896071247040891846696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 139653412798566) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017710) (lf 6272631656766815633428) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302679) (lf 12080701492) (lf 1302679) (lf 1302679)) (node (lf 1107986125593821334) (lf 918828888695078956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 882796794684669990) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783959) (lf 6272631660065350516762) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1335429) (lf 1720444884832141422) (lf 8191102056431446442020) (lf 1335429)) (node (lf 123708011454609) (lf 102261292744715) (lf 123708011454609) (lf 123708011454609)) (node (lf 12550824091) (lf 9371981911925203976236) (lf 12550824091) (lf 12550824091)) (node (lf 1810645) (lf 7453115184498247565320) (lf 1810645) (lf 1810645))) (node (node (lf 86321394720901) (lf 3522861) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751782949) (lf 6346436651858344083484) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 8560054936911655288840) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 11068316686594672508964) (lf 9371864809538799108124) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449747535) (lf 8634031095177303195712) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 6272631652368769122316) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12550660251) (lf 10469212171) (lf 12550660251) (lf 12550660251)) (node (lf 132504104607889) (lf 8486457129393218813992) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237829) (lf 8855473099850629562452) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057856689) (lf 6125039690877872898070) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7453277330577507614758) (lf 2483101701)) (node (lf 15235080355) (lf 13691314252) (lf 15235080355) (lf 15235080355)) (node (lf 17114341563) (lf 9371783757939645825076) (lf 17114341563) (lf 17114341563)) (node (lf 105785658228184424395685918) (lf 5903633718300100444168) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 385035) (lf 3277113) (lf 385035) (lf 385035)) (node (lf 7046832169) (lf 7895981168451274506268) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 8634031089679745056822) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8781541966586139164680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283283) (lf 3228009) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 6862963506918730334248) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 126457528238156) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 7453277316283856453644) (lf 1957999) (lf 1957999))) (node (node (lf 88521223397525) (lf 92365687947275) (lf 88521223397525) (lf 88521223397525)) (node (lf 12148170915) (lf 7527082324569524437036) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 9371999954911015813216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007699) (lf 8191102048734865047574) (lf 1007699) (lf 1007699)))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 8781650087062056714310) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 15436177510) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019870952046750) (lf 131953475846196) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 9371954918370892693662) (lf 6125039683181291503624) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1433735) (lf 3260743) (lf 1433735) (lf 1433735)) (node (lf 1044928033423917192) (lf 100066027552796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129206509461699) (lf 123157785346106) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118209782145171) (lf 3441009) (lf 118209782145171) (lf 118209782145171)) (node (lf 1958063) (lf 7896017203845363302440) (lf 1958063) (lf 1958063)) (node (lf 132506252353681) (lf 139652339056726) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 6051225691885624573972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214846487) (lf 954857684640038923) (lf 2214846487) (lf 2214846487)) (node (lf 12148162724) (lf 105564659515436) (lf 12148162724) (lf 12148162724)) (node (lf 135804116066455) (lf 720658412006014998) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7674755344256643710998) (lf 2023543) (lf 2023543)))) (node (node (node (lf 92368641532036) (lf 3309861) (lf 92368641532036) (lf 92368641532036)) (node (lf 88859811084653856798556166) (lf 116554944118795) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 8634040095779488186420) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 8560027915313891016712) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9731940489) (lf 3293521) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 8486367050803601473564) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871693) (lf 8634112156672061128762) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145129) (lf 7674521151578461880332) (lf 16175145129) (lf 16175145129))) (node (node (lf 2214764553) (lf 3441021) (lf 2214764553) (lf 2214764553)) (node (lf 91882494649641645356941328) (lf 9371810772940340330536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916691) (lf 954875277900152908) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 7674584206371291693076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4362346527) (lf 963869285364187188) (lf 4362346527) (lf 4362346527)) (node (lf 4362526761) (lf 954857685714108460) (lf 4362526761) (lf 4362526761)) (node (lf 123159866687700) (lf 909834885123358788) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577650871) (lf 7231889373497756303386) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 548869) (lf 16510681304) (lf 6125057710773940551712) (lf 548869)) (node (lf 53330676293661) (lf 12214919222) (lf 53330676293661) (lf 53330676293661)) (node (lf 434217) (lf 8634040091381441675308) (lf 434217) (lf 434217)) (node (lf 14832722075) (lf 936857582399258694) (lf 14832722075) (lf 14832722075))) (node (node (lf 614411) (lf 3309863) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 1035945571099918422) (lf 127004935774371) (lf 127004935774371)) (node (lf 15235342531) (lf 1035926877187637300) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 7453232278088559411208) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879456905) (lf 3473749) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695749628042) (lf 116558702215196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355992209000575549514) (lf 6125012663782550487052) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5972959241) (lf 3383707) (lf 5972959241) (lf 5972959241)) (node (lf 132503030849705) (lf 11275108392) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728659) (lf 8634085144969901506636) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 7453250299084138692628) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597575) (lf 17114783983) (lf 8191120070829955956772) (lf 1597575)) (node (lf 1008911880453062800) (lf 1144016569262653498) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4094124077) (lf 7896026217641687826484) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 5903624711100845686792) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093893) (lf 3326257) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128487) (lf 7822176177757792567324) (lf 57727649128487) (lf 57727649128487)) (node (lf 954875284410613892) (lf 123157516910646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 7674638242969750470664) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577771) (lf 9371900838335818137628) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1035933474257403968) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 8560027917512914272268) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143888236557) (lf 85768618082315) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497287824) (lf 8855446054063609479208) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 990910679573217428) (lf 8634085150467459645526) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1085498367919390896) (lf 8191075027137100775446) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 7674728331454972461094) (lf 4630814725)) (node (lf 55528357404707) (lf 14228217940) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341535) (lf 8486367063997741006900) (lf 17114341535) (lf 17114341535)) (node (lf 15101321375) (lf 7231799291609604079624) (lf 15101321375) (lf 15101321375))) (node (node (lf 647215) (lf 3375425) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 6862999529118679597084) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 1008906378800791606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 8781587002582412951560) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 810733704834072708) (lf 3441003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468971) (lf 7895981175048344272936) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 123159530176596) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897071) (lf 7674755338759085572108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88521223348365) (lf 1080956277062172683) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550824099) (lf 8486313016404165951532) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1080992560946430052) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 8781442895090918227990) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362477601) (lf 8633995059783214399540) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315920) (lf 7969714090555602108424) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7600842271574581133446) (lf 3244363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831894059) (lf 102265050841116) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 139650460008506) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870386419851398) (lf 3391859) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 62126769446959) (lf 9371756729744811786280) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670224) (lf 139653010145376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735727) (lf 6051252713483388846100) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805829787) (lf 1080958476085461003) (lf 10805829787) (lf 10805829787)) (node (lf 3691307031) (lf 117659287601196) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 909811795379175450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8781623039076013375510) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 7674584212968361459744) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1035927978913873974) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064422427) (lf 8634085127377715462188) (lf 33539064422427) (lf 33539064422427)) (node (lf 14161633435) (lf 5682227753418909384712) (lf 14161633435) (lf 14161633435))) (node (node (lf 1663115) (lf 3244331) (lf 1663115) (lf 1663115)) (node (lf 6715398561535624495238) (lf 131948912345099) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 8634112153373526245428) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 8560036922513145774088) (lf 7181475939) (lf 7181475939))) (node (node (lf 14027202705) (lf 3408215) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 126454307012636) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 131954281152576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176132714901618730) (lf 7453178237092054122508) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623764) (lf 9371999943915899535436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1657386792259289136) (lf 7305793440084505690132) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1335443) (lf 3162371) (lf 8560081973902582349860) (lf 1335443)) (node (lf 2886000675) (lf 12886040640) (lf 2886000675) (lf 2886000675)) (node (lf 4362575901) (lf 9371765743541136310324) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3473717) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288670245) (lf 6641602571436743295004) (lf 3288670245) (lf 3288670245)) (node (lf 12027664488512300269574) (lf 131953610063926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616103) (lf 7453367386077380771848) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577741) (lf 8634085118581622439964) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8634112159970596012096) (lf 14966989007) (lf 14966989007)) (node (lf 16175177963) (lf 8191102043237306908684) (lf 16175177963) (lf 16175177963))) (node (node (lf 33537319477269) (lf 1144000075715018763) (lf 33537319477269) (lf 33537319477269)) (node (lf 3959857203) (lf 1144006672785375272) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1080981565830103126) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 6272631657866327261206) (lf 958563) (lf 958563)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 8191327237512327004198) (lf 13221568645)) (node (lf 55528894308389) (lf 15033171979) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114292399) (lf 112162266251316) (lf 17114292399) (lf 17114292399)) (node (lf 140202833862863) (lf 7969669054559328321544) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 7822230220953321111580) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328513094859710474) (lf 1144014369366769718) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450159) (lf 8633850937998068514856) (lf 1450159) (lf 1450159)) (node (lf 12396716473473078771728) (lf 131955623329876) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110621361578709332567834670) (lf 6051207677487115059220) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 720662262378037388) (lf 837764098019508268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33538661834789) (lf 100067101294636) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 666609718516678668) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1630343) (lf 3440925) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 17046757502) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 8486457135990288580660) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 6125057697579801018376) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 3288473613) (lf 3440973) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 8855401027962940342330) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454227497) (lf 6051207673089068548108) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 188437) (lf 3252619) (lf 188437) (lf 188437)) (node (lf 62126769446957) (lf 8633913988392851816488) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933443) (lf 17046683748) (lf 5704933443) (lf 5704933443)) (node (lf 140203773485263) (lf 7305631310497920057364) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579287) (lf 837768496066019380) (lf 10671579287) (lf 10671579287)) (node (lf 100617327796375) (lf 128654404042796) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 882793496149786656) (lf 5973401685) (lf 5973401685)) (node (lf 2023639) (lf 6125039693076896153626) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1106053) (lf 1941725) (lf 8560081971703559094304) (lf 1106053)) (node (lf 106113677893777) (lf 12483387450) (lf 106113677893777) (lf 106113677893777)) (node (lf 11585104750433446215706) (lf 1144008871808630828) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 120960373571738) (lf 6272523563778688778248) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 80999653353768227677749252) (lf 3440941) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 1080992560946429963) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953868503918561476612) (lf 9372026952319524274228) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363))) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 33538393350181) (lf 918820092602056732) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 8633995066380284166208) (lf 5436465227) (lf 5436465227)) (node (lf 130307900334283) (lf 6272613637970259607564) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 102814874558611) (lf 819740897712504843) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751733905) (lf 8633995053186144632872) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510599237843) (lf 1080980466318475348) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507192074449) (lf 8781532965983954173972) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1089541) (lf 3252619) (lf 6494019617145101828134) (lf 1089541)) (node (lf 15235063971) (lf 1053947873035026443) (lf 15235063971) (lf 15235063971)) (node (lf 12953542839) (lf 7896044232040197341236) (lf 12953542839) (lf 12953542839)) (node (lf 69825498701855) (lf 8191020976244990836744) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 253969) (lf 3408183) (lf 253969) (lf 253969)) (node (lf 7046766629) (lf 94568469331996) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768159698950) (lf 9371864823832450269238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 7674737322161552801800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693907596) (lf 8634112140179386712092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 117661435084876) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 8191120057635816423436) (lf 16175177901) (lf 16175177901))) (node (node (lf 10478020867438799962124) (lf 864783496492089384) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 3959840787) (lf 6862999537914772619308) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 1144037459110953056) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 8191264189316566958122) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1138788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864793395251757214) (lf 12080414772) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 17114587343) (lf 5903651732698609958920) (lf 17114587343) (lf 17114587343))) (node (node (lf 1433739) (lf 3162439) (lf 1433739) (lf 1433739)) (node (lf 792726454291169416) (lf 8633886960198017777692) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 112162668904506) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3691241495) (lf 3342703) (lf 3691241495) (lf 3691241495)) (node (lf 16040452267) (lf 7084360464600666636328) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 126458199326806) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361574202983892762670) (lf 7674521155976508391444) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 990879889489035404) (lf 11543085067) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33538661720085) (lf 7084387488397454164012) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 675621316220600340) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 7674737329858134196246) (lf 958565) (lf 958565)))) (node (node (node (lf 756683911430455428) (lf 3178785) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 56628540137507) (lf 1053954470104891403) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033746499) (lf 8265105214304626065460) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 7453223270889304653832) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 3178833) (lf 3288604689) (lf 3288604689)) (node (lf 129204227498147) (lf 7822284264148849655836) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 9371954898024021098554) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 7231799293808627335180) (lf 16175145191) (lf 16175145191))) (node (node (lf 188425) (lf 3375485) (lf 188425) (lf 188425)) (node (lf 91882494582086001678942224) (lf 8265006128515753967656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 131957099724906) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 6493992585651732906004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14966579351) (lf 12080021515) (lf 14966579351) (lf 14966579351)) (node (lf 4362526773) (lf 8486421102795223040044) (lf 4362526773) (lf 4362526773)) (node (lf 14564384981) (lf 882798993707925546) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 7453223280784909303834) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1597573) (lf 1720444884832141406) (lf 8560036937906308562980) (lf 1597573)) (node (lf 864779649745649808) (lf 1053944574500093963) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12550758555) (lf 9371999926323713490988) (lf 12550758555) (lf 12550758555)) (node (lf 1810637) (lf 7674476113383164837896) (lf 1810637) (lf 1810637))) (node (node (lf 95118293082253) (lf 3178801) (lf 95118293082253) (lf 95118293082253)) (node (lf 22542605918217) (lf 6641584557038233780252) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924366530) (lf 8265006136212335362102) (lf 116561924366530) (lf 116561924366530)) (node (lf 1053968771877191842) (lf 8781415865796572561416) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (node (lf 11068316686594672508940) (lf 954848889621086236) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5302214727) (lf 963875880085143616) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 6493992581253686394892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12550627475) (lf 10470121500) (lf 12550627475) (lf 12550627475)) (node (lf 7084346957107568115856) (lf 8634031081983163662376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510599237781) (lf 9371981933915436531796) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057660081) (lf 7231844335302459260950) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 7969786164642314584102) (lf 4630585349)) (node (lf 12013887651) (lf 13690830859) (lf 12013887651) (lf 12013887651)) (node (lf 12953510063) (lf 105565196386356) (lf 12953510063) (lf 12953510063)) (node (lf 12913288357382309134366) (lf 6051207670890045292552) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 647179) (lf 3359035) (lf 647179) (lf 647179)) (node (lf 57727649128457) (lf 774704904525938716) (lf 57727649128457) (lf 57727649128457)) (node (lf 963883583311200390) (lf 963870382527004726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 7674755336560062316552) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626117) (lf 3309929) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719403) (lf 7084324435803647606824) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 128656551526476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929895) (lf 8560081960708442816524) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521223397517) (lf 1035920282332479528) (lf 88521223397517) (lf 88521223397517)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 9372026976508780085344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007667) (lf 6494019608349008805910) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1105927) (lf 3326223) (lf 8781650092559614853200) (lf 1105927)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019870683611294) (lf 139650057355316) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1843297) (lf 7231844327605877866504) (lf 1843297) (lf 1843297))) (node (node (lf 1695879) (lf 3293511) (lf 1695879) (lf 1695879)) (node (lf 1044931881915957384) (lf 7527091322972686172188) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772278987) (lf 12483067962) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 8264952085320225423400) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 15033204832) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192090799) (lf 6125012668180596998164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6375612447) (lf 1008900880973791243) (lf 6375612447) (lf 6375612447)) (node (lf 12148162708) (lf 864785693166534700) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571270) (lf 882787998591647766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 7969930271034297679894) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1138699) (lf 3162407) (lf 1138699) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 1053958868151468043) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 9371909858729212428340) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 6272640657369000624136) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10805715085) (lf 3342673) (lf 10805715085) (lf 10805715085)) (node (lf 6862972516324592599178) (lf 8633941003393546321948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 9371999934020294885434) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957033582760) (lf 7969669056758351577100) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 270357) (lf 3473789) (lf 270357) (lf 270357)) (node (lf 97318524526761) (lf 112161460944936) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761491) (lf 8486457149184428113996) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 7231871355800711905300) (lf 1974385) (lf 1974385))) (node (node (lf 6509830175) (lf 1144013269854748679) (lf 6509830175) (lf 6509830175)) (node (lf 532535) (lf 8486457131592242069548) (lf 532535) (lf 532535)) (node (lf 14967087315) (lf 936856482887630916) (lf 14967087315) (lf 14967087315)) (node (lf 16577798361) (lf 7305676349792728727578) (lf 16577798361) (lf 16577798361)))))))
set_option maxRecDepth 524288 in
private def p40029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477602790a0a0c701b483151d1838e47428edc505103147661ae916c9117222c17651d783d244d60359134a3ab1a6c01a51d38e62206244cc9611131474607f8089015a02ac8378220a39f01ac0f48160a28f1ce419a488da28e22328e6c04d2141472e39c8508a39319fc2b351c783da19d411044c780de131a8e2c65d238715fc30b51c1821a158a8dfc2a305523a92474c8c511d121964b98864a11f013484751bd83d2039a8ddc23104d546e60279080a36f1f8c83c51b586ae1df203bc6f900ed216e02690808193216c06451b3821e14b407351b1821e46be29780e6a35b0b5403b51ab8f421bfa03ec04f05aa01f203ac0e7003201d28d4c7850a95469e46b8844a34b11dc8c94887910e0322894c3452251468e087919ea3432364472c97511c9467e046834b01cd215603080c910aa25cc4228071000a44aa1cac39501cd17d61f88460894317d4250519d80da0d34073519b8e7e35e28ccc51700c211dc258519780c212c242cc8590191465647b854a90b32164424807090bf217c06451938e06134241bc061106d464642a80c8a31f032442a8973231b227c8c5c46706f516d62da91898b6641e2895d12b04f9259e4bd89670f8d461e3d083a6a30b198c2a74887910e0a028c1c7a107454606184839ea273005406491391065224648c8890a2ff01ac0fb85cb02c523564b788d4a2fb08cc19b48e1918a238242bc8570191244e036891285d7021417548c192f623028a6c08902020cac8a6483b907623fa8bdd17918e204cc56b5179826204d4591511b9122005448c8838a1830d341474913869a446a42ec85d0191240e4898927131d231e4bd89029117222c8608374917f231c45f481f8fc218cc40f517783e211828bad12108d945ce02480fd213d45c61d88414a24303fc8904843908622fa8b7c04d00f145b629880e6a2d7012c03c516992e6222a864c04d2191459e231837aa2cb08bc35b8282910725bc441484992de21228b1c987117d4586086867f0449457e0718460a2bb22348a3837690a325d4428515ba24a0dda83cc7c7102a41e44b25159903e261640a90791309455e8358928a2631f1c8988928a2ab42bc352497d92fa20528a6c0530155450e0428065045e45341768881228325d44464887a286220a43fc21b08d920f6032914c9077032441e885e906321fc44388311076211446f914091b7216406448378192215442c8831106e211446d9141a28201c28a9c0c9096221648a8c96f11b5453e443891911bd4536117827ca29711dc2db84b6a293012c850508d809a42321bcc3790191025e04b837510a2451e4ba88a0a28b023c29580e6a28725bc42c437990ba0de4452c83b1149450600384b0a24302240e3912090d7254c4355133a26621fa89fc46706e944f64b9887e80e701a4039486792ea219a89dc0ff08d9235e4b988d6a27325d442b513788d6117289ac11702c121864308953110944ce4b98844a263261c4b24271811a09c2897c83b110d44b64c4894592f62512895c887019220ec42e427186aa0c0a134c269003a09c2894c22f04f5449e1ba91258192227c4b98854a2470b44236512180a202aa88fc0d108c144760368359223708c4147407980d201e288cc06d06b208c4148495f931a21063c5845b9082257a22cc45b01c2116288bc6290b4944562fb8804a22708ec11e87d4a1b318b486c511184ea3eea887c2050cd122ae4bd88aa9087210c4bbc9771029443637e839ea217440c33350f787720f7a4bcc8150cd643dc4bc51098fe22012883c20d220b19a4881c91f107f20fc4bc8814a20342ac01a48c79086231a87fc05304d543ee2bb85f721f543f63f1881ea1f7050c2d348b5930e22d287cc3bb07bd43de4bd891ea15b202c40f48ad902a42b445650f58a821e8a879c61f103125a64b487c6a1e3156c3d3490592e22412877c6f721db1fb440148018dee2002875c10b073d43a6480890d930e2432873d0df0fa943964b888aca1c70e741c480e6a1c31e4440c50df805e00c434f50dd8c5a028410c81d2a1b709041ab8300a1b3085c05081d2a1af1fa42f881590b7543561aa82fea1a70d4c18050d18e62187c26c85088ad326144c389588abf157c0698568a19f006c01884a0846b08d41198420a19b1084046823306aa0c02865c5d90ba604a2862c6232189432603482d300f1431e31290c583d60882861c37710fe43064b9889ea17f034c0718220a17b01bc26087f9097d42ee46e90b992a6218285bc4c10d971b0436587d4a16b0eec1ee50b381b2037c01a50b18fae1aa4857c815125a42b64b8897ca15708d411b87d4a15301bc29984bea14f01a40868074a14b14f407350a38c4a143a850c105213f01a403a491592e6245284ec1170291089e31285128447089c0678222a1371ce440c50998fd6201284bc677212b14bc2b350938dfe42463f68804a11f01a408382cf00ed423603482d300ed422e46b897311ed179e1a8877a8bc3179c3e585e0a11319f440c50878a5a4216037847b0981420e034852d09814206034810900e941fe29684bea0fb1ce483dc62d103141e64c38976a0ef1c541ab8302a0eb08e417f492b92f624aa839c31d20e3205444c896112fd41be39c906d8c4a2062835c987130941a62bd857d0069419e1b7878ea0cb203c1d884230825418e11c8353052d) (ReplayFast.packedGroup 6 0x1ccc40c517786aa107c8bb52b98106021c04081b309e221c64788870a56f019446f9151225e236c005827ca56b021c2918926a567022407f80e6a56318b486c80e70112074a957c61f0c2d4ab642888d8a55711dc954c4b1234f469c03852a783da04348d752a580c616dc4bd90bb02b54a8e01f80f3057e01c2950c6950e494a7e31381d6a53b3d2c35b8f42a53701240565299823e473a94bc651252b15fc308529383de047c0d052918e721442947c0d301a247f434a8778a51b1e043568750a3070b448c1528b873e0e943cc82dca5130d3c91883a2a50f04941dd81a080fb041c03e52858afe186c3208610a50704640f381bd03414a06134826b077a0f7a93fc0f1008a13b404d527d8342049c308527b861608b48ae5279874603942b152778f3a0b728eac69d23a91b5636786d50fa949d634f87d4a4e718ac40c52718bb2058a937c7f7105949b63258680a4d7121c24287d4a4d323842575267820e4312932c6250a1144ce899827ca4c70aa489452618a5a130292fc14d0c56074a8f6c32f23d949763b2882ca4b714ec260514fa29e09fa8c3c3b907b940160879186a007401435b9002915b22b41ec525980d607d40735257909e23fc2a7525583ee0582929c7310e5549463b7882ca49f0064039524d8e5e492e3ad872885df0d14117808500ca236c42e888311220bba924c3510f320e8a923c29900e546f603591bca48b1e7c40c5243865a2062920c7a10acd48fe3148818a47b10ec073523b869e07e48d850a583f2429291cc14902a2046c1ee52378d2a1caa91ac471095d48ce2d68162a4631cd440c522f918a2222916c1f500d64762915c6ab098148a64228070a44f11fc2525225a39e006c84f52239086104a910c27d002612c2909c53d2425487e23d84bea43b0f94140521b87e60fb43ea521986821abc3c18750a14b0d74852514fa29e12d290bc6950dc54856397872aa42720ac8fe5211875e104a907c77f0dfd48362ec84bea41714b42b052098f362062903c47b0b8e12fa902c03309454806493885f108a23849005203a15609aa900c071000e12ba861c3410d5e1e0c861827ca3ff16dc0ad5195924e46528fec35d0ef547ee09c825b006947e68f88456a3ef1cac34e826ea3eb11ec26342ef84f60bbc1f2840d08ad47ce855826ea3e30d7441651ef88e212c28f6c505015d47ae0fa9134919b233440a51e986ba479e29d80e6a2bb0cfc8ae82eca3cb20ac1ae845ea3a300bc09083df04dd46ce1ae80e6a35b1ccc19b51a5810a0c2c116888aa32f01340395193909201c2240c10d044111fe240847f0fa90cc61988818a3231fd4325882ca30b2614411404381de010c18c8096a2e304342b05165a25e2134038515991e625b28a5c04d213d450e02891d0a257453c258488b867e222a04bc081012d43f6032912a910f019444350c79016456285bc06f216d4316025909e9063019c41849878a3646124c1c0872325260604391a492ff019c8b2497b8a42452a4bac62d218d25ce31590c480ef01a403b497180de46b24b7c06f236525a628c919692c30d148a14957901e45c24aac80b21f901c603080708e1f2034387470b901a1c2a386c80d0e191c2640687088e0f203438346a78fae1a9a13dc06504f5026e040809a85db021417641938106064a259c067096512c603384b0899b021c26644af80ce12ba25bc067096d12d603384b484ff019413f428380ca0a0a13ec06504f90a06032828082b7018c0ad44cb810e132a267c087099d0266040809892a7151427743d98fb60f622c8c7d90b2116563ec85948b271f642c9458f8fb2163a177c08505dd134604384d08827203c2094419901e106220bc80f082d105640784148b1b1f642c6481d90162072411c80b1045208640588208d531f5c35446a38fae1a8a352c7d70d49253e4b88968927325c449c491192e22442431c97110c524b64b8892c91db25ec476483592de20d249ec96f127922ee4b788ba90f725bc43d492792e64642417c973105d238e4b9894e919f25cc47148cd919e2332459c8cf11652276467889c90eb233c43a4925924e2492484c927121123ce49388f290e7249c439494992c2252249dc961127523c64b088f0925f25844974839930e20e24a1c987128524d64c38934918b23144ab4941918a250248dc8c5123523fe46288fe923324644aa493f923224fa43ec91910f9245e4a98916917b254c45e483392ea20ca469c97511a521e64ba8878902b260c40a496d930220524b5c97f10291f1e4b687c692cb25ac3e3483992ca1f1a00ac839002920d641a8014906720cc00a482f905e00528f1c3550eb610f4183512980ca44a28f0c0fd009201ca860c06d2181207e405881ea1f718ac87d51158fde445286dc08d21b5434e04690d2a1ab023486a507f80de41fa84bc10d212d02ce04480b2815f0224057428f80da0a3a271c08f09c50a5e0368296852701b4149429180da0a4214ac06d05290c1e046830685ff023417f4301811a0c02181c08d060541d60469074860b02341825077811a41da260c06f09810586035816082cf01ac0b3416980d605a203dc06900f502b604480ac8157022405540b1811202c20b2c06b02c9058e03581628343022c0d044c380de130a262c06f098912fe03784be90031fb440050a9890642a28efc1092119)) (q (ReplayFast.packedGroup 6 0x138a10cc219287615640735451843250eaa27c96b12921c1aa26c18f0829512ea258131026a2c7aa25cad3026631b2a24c06b02c600a4073544780da0a4401580e6a88b1d84a21c7f3105951062bb943f8ffa1f52a1ec68f0d4550ee3138684a87315fc30893270bd150de0f59370a86b1f042c586a6a867074c0e88051015d50c626c8510a85f23cc498542d8ffa177aa15c68f1252250c3834953a2b2254aa14c73f0d261c1aa13c185031619baa12c73901520cdaa11c42d049a0da41915237811e023491b542186be1e2aa0fc92d12b950763748802a823097c1994a2790162034513924b144141163819044a7f71fbca084f6b81164fea525cf6b1495506e06c80d7011e02343e487ed0fd64fd2a0bc13327b9503e3f3869320f14fbe30f850ea08f1f649f74fcda08e0f9c7e64a4ba82e503c5254487890e17a2a0cc68d0fae41e277bd4191dfa139c77b541989d213ac7e654178b5a505c3f58805134617f2a0bc0d701aa1182797c7970acd3c0678083e71e5d50562a2910aa8270e8c236541181b20354047808b0f961fac32e8618a81f035c06a93c908c1503698c9340a81717f440254098bf24c5a7b5c0d701aa186c7b58460a7c718949f15407a0d620729f5c08f011200b400c873127d5492e397924aa80b124c3515403848a42c23e3c7c7280324242c653ff8c5a143a9fec3990f554fee31081d2a7f318849fbc08f011618529fac72b0e5a1cbc3bd53f3894616a29f8c73d10394fbe1d89222a7db186c7b553e38e6a4f8a9f5c4a50a2122be49788aea7a70224046839327a54f7e044808b27bd4fa609581d4a7cf3d9c0d38ed4a7cb205443a81b8a7c7023c04485570a1d4f8634786a49ed7023c04586450c293d860468f6127c2069c0d48f6aa7c33d84044808d1db2069478b53df8c4e086c0e949fb8dde1a924d1c08f011618749ed4995932a04cc09889fa932b265409a89a2a7bb15b42f7858ea1d31fa40ac85ef026616ec874858ea4bf022401480190116497c0e753db8af2185a9ecc6bf0fa94f5e2a093d592d6116c3c453d38e6e0cda461c94911852106420896aa7a325ac49786a29fe309349a14f61811202340458f091fe206b47b053cf92921c22955c51f25554f369728708a797261440e5223901e109c91153c9811e022c2bf86530c31492e047808d24954f1e847846ca78b192c34153c38ace143a9e0c08f0116470a9dfc02901aa05829ded2f312f94eee98c858ca77324ac41f87bb0d494ede1a9823905214ed61a6823105860a429d9c055015d4ec64058749275f20fc4c49394a4470b94911423f847e09043ea53ad8faa090421053ab923e19a29d4c085067e21729d3c53d10561dea9d2c231058e0a429d1c065045620ba9d0c52308ee1adc25b539f89c64e7630f9332a737021c2908926a7330a7c11582548c7b198431e539783e2107c0d053958fbe20729c9c10b272307ac073538f89f620629c6c10b03da039a9c5c53b09894e263d0852d0ac54e1e1a5832504660bfa9c2c1eb069e11ac22b504380624d9c83481489d574e1475582a920854e1615e82a305763a3a9c1c57f25e94e0634786a6a6ff4dc4073808b08414df627484e71db94dee77281791d9d469e08680ff1dc51b3e28c91a70969121e2e38487105a1b3c26053798e0649ea449c8c511254dde02b814ca6eb1b6414b537381a208929b8c08d06aa039a9b7c7310e4d4db631081d49c9739543818e4aa6d7016c01a5369845a0c4c17553678d2e1fec3ea536581a603444158778a6c70e4439c80a3066d223619f8375111a0baa9b0c33f045a0c2c176535f8a4e1ab4258535d81ca034c148935b803a01ca9acc78506f54d5e0f7811f02d14d562e393538a721312993c533264d4d460f8841f06aa115a438c41f21a913d621a809509ea21c40dc534f865e4d3608080ae875319d430943a1875203441d0534b869e11829a2d34508d94d268358822a68f1a0c34386250ac54d1691d8688a6871a3435253418ada17b42c753398ada4ce299fc5ed0c66207c99ec669267724944c753398bda207c2c7890513154cde3118818a66b188c2d253338afe184a0a8c1190341052e0a8801b02954cc63a0881ca65f0d5422f532d8c86138a995c5fb26254ca639788188acb040c2b2532789061302992c5a526471f2c4025321925a251a254c0590945127e24f801f09514c7e4b5845b0f1d4c7608180aea637202c98cc90912d94c5e3f78804a62b23c427853138c3a15e42d3531187761082987c8c712561a8c3e0858ca61b15e42d452db8102021496d530b87760f82984c97712861c2a983c7fd0bd14c161cc87a4a60741c4190530192d6252438652ff87720f8244ac94311294bf617c8420a5f71d0438552f98c3e136430852f78c424bd60cd8612a5e724142c752f1873211b2977c35508b94bb643a8814a5d7234c47c52e984be461a973c1410b514b964a18976a5c715e4308439587060e523b3c7670eca039c10c855d0d094b863b380e6a5bf186c40c42198432084c07352dd82860f8296dc36f063d4b6644c88c2a5af04dc0dc52d5913a0c82969c7eb10594b463898818a59f0e4c23652cd85f21c9a965c3930f4d4b261d78418a587021c04092c2a58f021c04292bca58b050c1f152c38a8a13c2960c083010210bc95fc207036d4af6347870ca577) (q (ReplayFast.packedGroup 6 0x523a54ac013000a4aa252fc7eb1005283e34686a28cdb017c4f884370cda283a51ec06b00d2416a507c023002e05340358069149a290c4fa8a150fb204d44078425141e21847f08fb8941f283c417c5eb03f64412336ca0f00be10dc4f884430bee29244fa8a1514de1f6c21282778fc2431a02fc277141e017c2fb8e650cda281c52481591bc2281c52680df01ba036c066806b055206040c28fdb07f620bc37e89f514b2299c2a28a3d0c522064398877714be1cfc7d58a951eb5378606d80cd00da01ac0c0818507f63d447ce89f5152b050c110427780be036c066806d00d601a413b8e4102de05cc7158e5d0442050c8204277941e017c2fb8e65140e29242008277105e1dfc6f08a58937f1cd491f427782b2283c2fb80df01b601bc03580691ca2392432e8401105e20ac72a86b7137e1bf454a405f9cca3ed402f8277105e281c4dc8a590dfa378606e806f00d601a41f38e511c924e9c35b8e54905f1bec4dc42778802281a02fca0f0bfa19b407a8e651f6a283c2f585ad132229345038a4314a63f6c14c86fb0dfa296453387e704f209dc34685431f6e1f64037806b00be00fc248807102aa211446b8927105e12bc0ff83b30ae237847d1866882ab055c0aa91389f6f009c00b84a502ee0374037806b1fa23f247ed86fb0dfa29649d386b71fa93ed6336806d00d63ef42d68fe91f6e05dc7f28fb49f6f281c01f80f500de01b4035817708023edc038851908e2412642288d7095d3fa6036806900de01ac01180171d0a390428c816f02e638ac72e8149038e068c70a80f11fca3a0c238804509da12bc95680989fcb009c00b84a49fb7281c20089b89f7b17f45074e65950a01bc036806b140e3f9440187ed1cca29647de8fdb0d623fa2820ca0707f627d27f2c15914923b163f788029d6f04d42ca4a0f941e01b40358ec51fca413c1f39109140d2a1e2b6858c941f283c4dc8ec5100a01ac03785e101be03743f687eb10121bf43bd8a491d6e299c52c874514dd27c63f889f0941f01bc036806b1d8a17845079049150e3ef2507c06b00de17841548a0f14913aee75d87ef20813fae3f78fea9d7741047f58ebaa08329242f88a4c9fd701bc03585770bc93aee52185f31499399606f80db0fde3992507c06f00d601a47648e510b623aea336c66d00de01b403580691d8a17845078ec91ca23a3475d83e70b6244245064a0f8cda283c4024eb780de01ac830905d0b623faa543c5b11491283e3368ec501be03343f687f10fd6202482089b90dfa159c75b8a87141d410606f80cd00da0aa415d904d24824102762c0df01b6201498b8e658fd6197271ec17b1c7919b63368e651d89416e4308fb902fe3f860b98e229f7301ac43080691e9b38f40b78e2690c306140c081771e990a0e141886102b5399606f80db0cba17247dc80df019a200ca458e649f73037c06d865d0bee17240668023002e088431088191fc2200c82f905b029a27c4a4a80df01ba01b403581771f720aa44dc8a070df61bf43bd9484a0bf01ac034818102de393282dc06b00d238cc0bb8f569e5f167c40c4ec59e5e037c0668ec50ac248fc7f0c0df019a159c7ebc7350ac13b1603580691d893cbe034806b0bfa1fbc4018f2f1d8a033406f85670ac225d49044f2f8bfa1fbc4018f2f01be033473285670dfa26e4154806b00d239440b98e689e5f01b403580691d1a05dc7de4ec59fc205dc7624eb78d56037c06e80cd00de01b42b3877b209a416c35b905e950f01b40359482950b1fc44014a83a90e435a4dac621103119b63f588030bd6037c06689b50cda2a0c2b385610f3648fa541c9b71cca036c0668027002e0884315814310320f8c1ef87d3250216a439c84a28cdb44543f588030df61bf406f80cd0ace1ba406d806f00d601a47328225088619b47978fd702ee3ada336c1fb00da01a45418a87150a19b4235891f05ae24ac12293429e5f01b40358a59140e3cbc0ac882b1f721adc7f149ed82920f8a4dbc9b7088626ca4dad4990fd6200c06f80cd292e52442b087a10f365274a4d49b3936a0fec20089b2936b26d420389eca93b20644ba846ca937037406d8023002e26dc4f88457077648241ef862d029127c6036806b07720fd24dbc9f1136e10144d949f18812101c4f854918fd6200c06d80cd2922110c1128e64a9235244a4ac06d00d601a4a4a54978fd6200c06f80db019a01b40358069292d52663f5880301be036c066806d00d601a437e94978ace39941128443292252567268e8929270f9c503549180da01ac0bb8fe11f72281c41594849f47253c4904e6580d601a47d18e4d02e639927d1c18502ee3e8aa47ca2b291b10144fa548b8ace15843cd90f2a9131f943469078a90f243448e548580de01ac03483e71c9a3f5c7f182a90d6e26e437d8a589e5f01b4035882d1e5e520e82683e71fc13cbe06f80cd1e5d520646f893f0de551fe16a807aa8fb1c8439186dca8f70d0487e5479906209f2a3bc5cf02c551d631081d6a8e708aca38c34904f951be2a49193a32623eaa36c51709ce132c24b88d511cd51ae85984c0a8d31b349d2546781c6034c112546586a608e419390d30e5e0e8a2fac3590be9518e889828ea8c3018c0f2885ca8bf1604a2ec48b0fa9516e30f84d3252d5166a2a87d4a8af08742ac8684a8ab14dc38e94538916) (ReplayFast.packedGroup 6 0x23cc40a8a8d2586202c5278715135319140cd8a248e2b020c04380851bce1c6c6f245658e16106444b87db146e1ccc4e8889b113223cc9618a4f0c8a28e4405896a883310ac5448733146d06ce4fb81b30aca375420c842b084a284a20cc5651baa1c2c04180850e2a28dc5098733075e274496c84188e2b1c2c4d392b90e661c524d3c8f511e2227450f4715912e205c0438081258613cc2788a4f0a821a042fd89a914322774546889925b5159644b8817010e02042b2871509e613c42a08a968e2b4ae4399870b134e1f6c043808511ea23c444e896b14fa1fac41687130e2a37e24e8c081010a27445228a348acb4ae4399870b134e1dfc44b84e5149e151496188f511e2227453e856525a54ae63858a609bab1c2c40b819b0c2618543e984210e362982544c42b086227424d4c49314a9159638a808701020214389876f20aa159479941b393ee1c2c44b81b3149e4b0c47588f511e241ac44e89a9143e205c0cd93830c2618543e9843d08421c6c544881f153529f63ed896b101629e250fca8d14fa1ccc50f4a8d8fb6203c212896a94fb29f453fc4250862273253ec7db12d6203c51849a98e161f6c4d3896b1016203c4d48a31087a29e6040808513d629145484a318102021450e8a45139926a63858733153610f450f49a7886610c44d48733132526963ed8087010202c46ea896b07af10cc2188992836727dc3858897102e020c043808107ae1a04341854103f6043410d84f111ea21d451889a5036626a421981b68367021c04088970a8213c447a889d10ea020c0428733262604ac0d989a7132629de2188a4584a20c82518c4e513ee16240a58a310e6602c409a8a33810e02040428ed90e363b82518c9a922f24ae21ebc70b0bf626941eb8a54932f265c4f043d78bd6225c3ed80870102124c27988ef11e224b448285950b1a1ef4a1a83d712d5269644b88170106021c040808514fe1ccc4ee8a7d08620944190889b10e623cc27885410d0a07ec10d81b71341265e3998a8c8e17225c40b808701021c2c219842b134a29dc4a588f3258613cc278848f0a82265ca618493262a29ec5229324932f225c4d2870b085629dc4a588f3258625244c6862f132e28e43a0882314661f843208a3094ef021c04292c725f62a424cbc8970e1610cc4d280870102252c4a488f3131a4b0c27984f10a82265c3a08a70932f293c317881714e2208c3f18a4522121a2410d8996934b1c2c212842b0866225c0438081010a29dc386894b11e64b0c27984f10a8229e44d294c3934e28d45458a1b843650ea4d2c81709264c544d28a1b14f653060cd949aa62b205c54bc9e70d0129e6212842b0c8a28cc21e8a1a94ef1a3c50e843d14691c2e44b87db010e021453b92c70e164beca14873d14b62a44a21880d12d623c49618645151529de4068a758fb64b92522ca4f13cf17ec52a84931489276e98a896a912f225c3ed8081010a29d439c87350e6227845478a8d086220344ed831f06de28d4972880d0106021c04292fb0e1a2a443e1897722c6106421e8a1c93b7203483848978102021444b94c113b61cd43988a9713ce2536963825108624b544a649dba98202040428a7913b61cbc128843114ee22561908895258d530639b873914f1225e44b89d70e7228fa44bc7db01020214128843106422274a618085010209442188321112e24b4a6086a4a98f04d49ee49fb849e27eaa62c8172649530e3dd8814a9831ba437590ed14b552fe37d90eca97b15e499a4ff18dda3fc2a5dc34d052952e6017801b04d90a4e1188292a96f2a5413f54b58fa21b8aa59c7d307e9244e1618912a963040c05854af8a6e0d5c3908776a8f32a54a3c54ad84560a7413d54ab8ca64cca9c0c4932701388e31185a68307060c711519ba952466c6ba54a98e8a1d046b854a788420c9486654a589262dfaa51d41f0f154a6e07e929aa9432ae455f84931575527e1688325293b08cc135549b8af2184aa4cc1f302a1525e3ea847f292b1a6401a549188e6139c265548f88421182a45c6c724b5434e11c90d2a90f041403d5485808e1a8424c526f88ba49bc22b54838e621a6c26b8724953f2a7ca418aaf049e2afaa41c24b049a2b4a54fca9d1556094454f5471873e1cdc1d353a98216087c112839f074e4e9e3138fb6a55307d422f477584620a5a3b9c77301ca1dd2920c2f90669440e3e487cf0596444c1a68290a0c321e44404f5980aa02aa71ace3502ee3d62022c4ed008a03c428c847120c248d446c915111a623ec24b85f30a914186276804501e217bc2f8849725d6152282fc04f213d4176083947ea0b701ec03c80d3003e12fa827c6b728e1413631681d69fd318a42d44fe581be03743c887789f6b08ac7da4fdb804e005c27d84a29e5b440c33746798cf22062175c2eb11224ea248ac081010e3cb241dc9150c71153641d854c9fab08ac13d4fd185ca419235dc7450d753f263e987cd0bd13ef611790fc907b0d1441e4fb981be03342808e250ac53ede39b88189f6b0a6ca3d4fa38fd6201a70fcebf09d6387a372c6e50f921b82732ced30f73077476745b98f8a1ee42dc4e5789b21c92715c7390152144a712c027002e1cd42514e0f9c1e389c70581a71c49383e7078e110352395a707c1ad034a383a6f0c2510d5119b639a872f09c5017e336805f13e2)))) (q (q (ReplayFast.packedGroup 6 0x4bd4182407793ee06cc38583d713ee298440688970fb6021c040807702fa15044ed417d93ee01240d9807f0e16264c04080851e6e225c2728f351396007c271817d1c2e01340258f1d07aa3b624e5c0490102021479a89f7036601fc385899301063c2479b889709ca272c29b817d1c2e274478e83d51db2277608c814693a309a416982cf0f5105f605a800102fa01c24e5c081010a27dc2718033136309bc78e89ab94aa09444eb49938102021414c89b104d23c720bec0b5017e0204042884f11fe153c4c3865f217e3c5a03bc9f703661c2c530889709ca205c0438081010a434c16d80770a821e4c904852b09e2138c475848302f90b6e00e801f01fb0c0407284e280ef27dc0d9870b21a6298444b84e505b603f4072835709c6120c03b40fda1a6225c27283010066138c29b853300ef01dc4068087010a1e7437280fc80ef203404380850f5201dc07eca5b14ea03f244dc817105a1f2c20f861285b727dc0d9870b112e139444d803305b6138c0728302913727dc0d9870b21a60124530889709ca02d405f80bd01020c0413780e506ae0d2c27187a90906226c4a68f231e52384c78d8f1f0d6e0a94a3c494d9362279244dc80d0fb6021c04289ca85b706cc38590d30092020c040823305b6107c78242db93ee26c44f2927705ad05f6372894314b603f6349870c813b1adca3c404993ee06cc03f889709ca264c385873b0092040c40b80ff0d0a03f408080d114c21c2c44b84e5010e0204042817d013a0b6c82b9055202a198c4ef894d15150b6e0688a6121a60c0418180330466226c16d417d816a0004043808501660074029830120ae408c74b9055202a26c48c9898680931c2c44b84e5015e014402480b10106021c04289ab20023a5c7c381bf02fa40524d5c4e5015e00744d749a1833618524c9c9f7036601fc530889709ca205c4e880d30206138c019801f08fa122430989930dc202cc0e185a913ee225c27280b3139a29fc13789a093271f6c39b809f135610cc4c949d1912e139440b870b276602c4057801d003e014c38a84e301ca14ac18089cd14fe26824e6c817137b066c4d3c6130fa610824d0c897102e020c04289a713423fd48139025037e1a1480486631516124c53d49a194aa09444d049b1849e092c4f049a78106021c040808509e63ff447588f50336458c44e8a31112b020c04292c88e2b014498646e181a2034c180803309c501fe53089f70366226c3ed8081010a20344e6807f0dc2091440a92d50e291b8604280872046020479987db112e264c2728895016601443704895810e0214041900101023ccc0e186e187aa3e1a03fc9cd13ee06cc4d387db1136264c043808121a601fc068830106060074019823305b60e6c3ce81011e92245479282a113c90b6e041808701020b6c20f8f0e85b7034c44b84e50106021c07e80b30dc23fe47fb89dd13ca0b6c37c879114b6130480146e18386225203fc9f70fb606cc44d899321a627344d3800b017a021c04089b1122a1b8479e807f04d208cc14c89bd04de0c047a4804d00b60d5c70e8f411e964a8c35791328dc3020c04080871e1e07cc86989150f3a1e541a58f491e960c0435780250482296c8cf85390dc101fe04080871e4a020c78781f3122a01fc79e829b13ca26f416d806913a21ea4297937093a314f41ab80e6937b020c04080871e1e07cc37c879114b64a74037853926e126c6869889709ca020c04380b1015e0074024805300a20c041a588951ff23fdc4ee89e713c922560438081010a06fc4e889dd13ce26f44d889e51129279e40687db010e021416d89cb8df2272c52d49e5937a09444d849dd93ba39dc152902c93bb0a6c14f8ea493a33e04809817d1d0d27364fb81b30fb6225c44d8993101a139405a800d000202fc04180870102021429a84e30066007c241860d04de26bc7848ff51ffe02bc9a780fd1ff639641588071108a235c25889cb8d264c024d7c355060126a635b86e714b5269e3ed88971136264c272873a932f14e49034993901a1cdc54792e5258d226e218871593ae1c2e39b8a68836727dc0d992b88acb15143334419902a21d40db41b393ee06cc20c89930e2a203c405870b010e021430685651bf2226c20f89a68acb1c2c44b819b1352269c9618a4e88331ccc20c862f084a10c44e6856511d641ac21b89cb087a25544f545658e16265c3998897010e020427985651343124c4ee499393ee1f6c8ac89f70366106444b8817010e020496184f309e2293c2a0889b0436279c344489b902e27dc44b81b30832020404384f32586293c27885410aca1ccc272814b13ce1a2410e80b11466512c2498131134115960438081112e13cc24792c31432293a20cc70b0fb610642b292b90e66226c40a889d25b6275a44dc70b112e10642b289d125721ccc4c98a4f102e020c043808110161c5430589e509e6123c509889b10e619144d78a910372124c09585a91501284e405864514f1279647a88f1113a191453e4993a58623d443a889d25824b6c4c949d193a21ccc95c49d18aca1c2c20c88970fb627444f292db1136227447988152586202c5278645153527462b2870b0832225c3ed80870102274496d8997142625ac47892c309e6293c247849313ba28662fd94bc9427203c38a819b146127463858419112e1f6c44d889d1132) (q (ReplayFast.packedGroup 6 0x17b46c351d19a423d1c6d685ed1b6534866d885ed1b552ca63ed82e316522a4493b813723a234846998d251016503293bcb2b16722c6c2b6880b24ed474654887db026e47442498595120e242449788f112da13bc40587bb0a821a8c35386e9176247961c787aaa3a336146c391d11b1d2ca65948d291b5a37246d98b3323a315b4103863323ca4eaa594c7db05c64a9459691d116522cd431989890fc242b2952c80d0fb604dc7c0529da632165278ec56d277930c617189b509923c743ec8c3095a32b34568928d89262a1a788cacd15a6124c788527789264eea920c595036213ca904c3c126cd481e20d87d4a3f718cc88251ed890614cc27151e5918e1f6c2c7858d026e4744599849316354746406883e986330c462d51838e7a440a8acc33706720e3c136513f901a1a3c8aa51338df209b2881c80d0d1e513a874c62909ee4c9286dc7f50fa9430e3f686e6a0ef14ac340507588522b2a82bc20515f53106071845e951f31045475055803e11f44ee5025a04a30cc2118c3ea05b316c5488c56a04f18a424e92e693bb27742d45025885610946695023875e522280ac38b0675404e2c08034a01316542c683d52869400e4a18958a0031f8c40e4fff829a07527fec0311ff7007c0a64ff98a821e222efc7ef0bbd3fde2c98ff5921224c2623cad5085e311a7f5c10d0acd3e066f38f8112f93e1e29b87789f031f049794f4b8d1a1bac9e84f49928a256c3c44f478d26379a7a1c7df0e8a208a4fdc68f13f53d064b8878b05361af279dc22108d9368679d8da092f3081c4bc4f3d8fda1b72580c43308562c02556caad15fd3cee3a28d9a960710cc2158b02955b100c5564f378e821d246b94bb19762093c6e44f35900620243f785fc9b731d043a48db89b3b1d043a48d9c9e67122401887ef0bd2517c1e0816099231d043a48c909e6300d41e48f2b8b061f52794c7eb24b930c66188a8118ad3c463478f110d453c9608b83f49e47081c8824f1f81f6465278eca9b152d3c6e29b87a69e2f0eb4a0748cd919a11a2788d3210e19367e39f8d9e8e1f1a4c3a4870e9e1f04dc9a04f0da95235da784c4bf0dcd3a962f588049d2f17b46ac4c4b95b210bc6254e779292263440e41af99062b5c6388c9518fa4ce40d7933e9cb32b6c2178c4c9c57253c4a34df98e8a4e526f3c80d260137961038f2c98772b642148c3a9bab4c843524c41886610ac57f4c31959610bc61f4a6194c230c42148ac895ef31142178ad295372a6c219842b15ed2a6e567842f18812a5e6368c7115231f5c5404a8f95ae10bc6244a8d840e06d253fcd4d101a29fc6a44a8b8bda3412544c23906a60c1a540c80d14ff1a3c9804a7d884a10cc2158ae494f71f64219813727c929e61ab877894eb30e42148ad294c310bc2118ac694ab20349844a459016203464a4a3981ea51ba51bc26323f528d608b91d0812f03bc04b488b810a222a35dc7df0d7528ce239946c946303ec9ac463d8a3618f2367c0f50d9d289e07b913e944b07949524a1f8a4e4a3250ec2a72185284e399924093d7078c0c949e78c3e50c24f2c03d27312786087938893bf0d3c9c949db8ada43a24e8c10f2305261e07c89869307148c4c149818a3e26024bfc34712fd25ee033897a934318844d049cb8c3a53024d8c05b293d26ae28b9490935318b471549a58c4a4faa4c9c1e902c517d60fa85f492e31bac9a1494d86b64dd248ac1f923c9225e3109382912b040c8f64715820e25c2385c6c3220512162fb8fea87af203c51341b38e3e436a05fc35320e902ee05680550e2902d602d84a280ff1cdc397873500ee01fc06989cd016101fe39b872f0e6a01dc27189cd003e02ca03bc6e105b602ba024c0490e5e06cc5344049836629a402480830102021c03b8f0f010a3ccc39b807f01ca0f5a03fc07f009201dc3858081010a021c799873721a624544fb8a61112e205c05a800b0176121405f85410f26482492284f11e963d2479e88eb054e458c4a190c3258e26842188894890b0204042808709091c2e39b80830102021c78780851e6600cc43840bb809201dc04080870e6e01fc4fb889709ca1c2c05d854109e223c44d2470b81020124042808700ee1216799873701063c3c06883d7883e0c0a05dc08701023d1c40b80bb1e8602fc2428610817f02040438f4701763d0c39b80851e6627dc1eb8f2504d208cc05f830106ae0d2c3d443d780de020404280871e661cdc0418f0f129a0f5c05f87a903e2467a05fc6f9098102ee0408085010e3ccc39b90d3122a27dc05a800d017e02ec05e84ab0e163c94134823305320c041378357009a4a7470e92b712d11c2e39b89aa87af1cdc0418081010e3c3c0428f33083e41da03bc9f70366225c272870b0e7627dc0d9870b0092225c2728081010a01dc06986e1135101de4fb81b300fe1c2c024889709ca205c05a800d0016000405f8081010a01dc1eb89931362039429585370a663cec79889cb1e3a274470b8071108a235c89e84b126be413c3558f39274a3caa4e5c081010a3cd40418f091e6e0f5476c81bd1e2e1a1433189df04a22a2a4d8c049010a020440b89f7112e139403f81b30e1601dc1eb89a989c600cc00f89b0912b225450e43d781060204869817d01ca14dc2998301060609040cd86131e0e3c4478687cb135105f627180330912) (ReplayFast.packedGroup 6 0x2fd44068433026e2ed4690c7d9101a25ac4a4896d1212205445984c9191e295465b8251227e33461ec86e90f8a0f3c2c74cb7a1de3622647c80d102a22cc6c68cb704a21fc4a0e913e97eb10cc3ec880d12d625242648bf5152e305c52a90ef18212a5e3ec8a9697eb20344b5894923da13245fa8bfb2206295439e8bf70dee30c657c87a3184b122c79e4bb5934e02546184a978926252a52ac6930e921c1a302c1ab23da06bc26488190c0e10843e883c10fb229543478c4f0926252c21a8bcd176a1f8c302873d0e922be45e34a55901a32345e28c2b086a4ec43f1883f190e26249f88af892971a3c406896d12fa440c479892d0e7a13bc61286a28c0b20748968706836310d42178bb881fb03f416d80771e6506ae0d780fd05b601dc0d581b10c0a252c7c08b2292970b8c26489b515762c7c2188a908c0b26d456741b1835606bc17181b10fb610cc4a587db21a60b8c8f684c90c0906c626481af05c606ac0d8494b9802368c6c08c8f1b2918164068433152235f45fe80951e8e4c2440a8d930e7a227437283210df2092c5c041b1977e10d454b41ab835e434c17191ed09921f6474b81ab136a06c456b8b3915862c6c599880b08620944249896d12d642c4484892f0dd240241e7c5eb101106c64da81b10fb20f3c95e8a91128e252c218892d11e62ae4a509381287a13bc54f86e90a824ff21e7cabf0862379c52a8f470d161cf457c8b30863724b49c041b18fb22b345578ad309264af44a3894b125a23cc9c084f306363c6a0d5ce97035e03f416d807705c647b40d1814f035606c409b84330fb247b4264902d1032186c3028437115a124c45883cf101625b448485950bd6177c6d343cf983e0f3c66848ad97f2363c65a825110160eb445641b185c613240d84cb797f632dc1e7c251075a0f620d8c80d026e10cc3ec8a8112da379c52a89090d161f04349873d0b1e17ac40c861b15f24c5c69041ab8992291463387d923da13241e784c9086a2f145de8819257a124c30d8607128e252c5e1890511e613cc27781ab03623d943308594879f29546f38a810e7a1a2c57c83cea05b304c6e48d8b1016025440a896d1dce21d44798819037613c430d86631b65319e5e4843518cd3a5e0d78e969f031884799c19b1ffd3c6e52a8de715021cf43458ad3079e18840cd86e70f96184a74bc6e11bb6138c019830106960d5c3d392df0ac1376e072852b0a6e1c3c88687a299671a2c3ea4c8f84a2202c04a930298cf1f6463340fd805e00c407e4c67979232246338493012a25b447984f288332f24633809508310e0e02980ac835f023c87989b5035e0e0c40c860708420f1c1e08cb3191e3ca42718027003e0e540738335066e040c3d586fd04d9323e1c18c8f08bd32ce06780e309c6007c056915887070344072838309c60cdc00f80ac991f0e4c3878335066e138c0298033015a034408192cb0f5644cc3be4c31831e29ea612c5410dd21e8a5d8c9090b292e5ea1784f29657318c6328b298e92440a476c48b0d3d1c3e2958f1a85e3161c0cf8612835f0b8c4da84c905e20e4c21e81af0e1e23b48778b2b0dd21bf46a687db15024af4219894716422a9c496824f268523b638782f1087a06bc1c982e321e626d4264843721de23b459586fd172e2c4424987db086604dc59488b110161efc5d883d8972f32d41fc8b9691db1f6c54092bd0866251c4a58949125a23cc4c68e97163a2b7c58c87e30e922072387cd6b05e210f40d782e321e626d4264843721de1c3c476843307f62b82387cd8d196636243f1870e91db20343ed8393099220544b68de714aa22cc47987c30e7a4b2c2a084f101220cec122944b07b11c3e17187491cee1c3a0d7c2f107260b8c264902d186206bc6388c75257a25244c6843711da1cf43a487a50dee31ba476d001184906be87989b51bb6319c24988190c36320c47681af21de323a476cea50bda1fbc63e41af98ce2b5c26488ed131232548f6843b272a06bc39e92cb1e663cf629584e291db23b446392409bb70e4c17184c9257a251c4a5892d11e6376c74bc493270213cc12280910675376e26482e3257a25244c68c691b0a43bc6324d858e924e52618c4c9191a30c48778c869863322417187490e1e25244c6939496571eac3d2852b23692ca64b688f309de13cc2a080910f560cec374940285e343cc59482f0916322c44598909102a1ef42c94b298fd62064416841b0c0a51621e7cc891e8e321a178c2e321e647b44da84c918620bc454d8b2915223532178cc3105c643cc4da84c905e22a3c215843315f62bd495e8493128e252c49688f3270213cc122824f01220cec1c78aa085e30f3c2bf8c3105e20b8c87991ed136a13245958d8515221f6c24f814b22f234fc2498ddb25392cae1e7857f18620bc417190f323da26d42648b2b1b0b17ac2f0942d25513456303881896571f6ca258d6b101a3e0253fc4051a290f3e61887db05c626d426483cf153629fa594c7db1b2a3d1c6c98de714aa1a2c39e8af98dee3cf21e7cc310fb60b8c87989b509922ca44088a8f085610cc5818afb15f22bd43f0868f257a15b44a3894f125a0f3c9c04b2998621f6c17190f3136a132440c861b165217ac40091d1152236142498da7165e17b45954da78fb604dc93b8e971b4d49de2b685ed0b264c6c6de4d859b0a))) (q (ReplayFast.packedGroup 6 0x3f4024807f16722ccc56b8ac30b1a2c6a03fc7350e6e205c3ec807f012604dc219814f04a20c7c6c7880b12d625b44be892f121243941ec87c30f8a1a942c786e9079d0c7e21981371161053e219813717f1024e5228c6680ff1f646c58dc91912304c04a880b026e10cc53d896b12da063c478887312124ccc27881bb1b5a15040fd93410d0a36ca024c4c9101a2b3404984310e9626f40d587370e6a03f40248b35159a024c218880d0fb213245de40498e962b3404981ab0e6e1cd407e807f0092205c0a742db927e237a0a7c095026e10c440687d905e213244b5896d14f622644788873031e13c40dd8613134e076c07c848905c6434c16d84e31e8e0c7c190814f0a2a3ed476b474b81262b340d587370e6a03f43a584c9026a43bc39a8b1704a210c458c8ac1128e439449683d91fe20eb4552831515bd1d2e566809303561cd43a588ef04a204dc218880d0fb225b44be913f1212439466848ef886220343ec84c912d6252452a8cb68e971cd439b813708621f64647456f976224c2049c1ab0e6e1cd407e8acd21de012439b84c915a22ae455b84930e6e205c20684c9026e10cc47780931656124c40687d9220625ac540896d0e961d24497890913c64e042c9824926d215bc2b8911a96571cdc5f94ab98fb21cd439b8bf717f62ae43a4843322052b4640687d90e6e305c55f8c1108662ed2566c1ab0e6e1cd407e8cbd099243bc39a8b370d1e2b342498b2b15b62b5452a8947125a241435186e910061fbc40485eb15a12cae4068ccc959b1f6439a8c69159a10d45954b37901a1f646468c87166e2b4a666c435137932f60d5873717752ffe319882281fb205c07e89cc97fb17ac7d14b2997fa2ca45ff4cbb841a3cb265ac3c118c31fec1fa4c2581c2087a5f0c7d927752a6e3ec8a9b12d92ef64b589491bb52bd60508ffe95372424a6341aba1e606aa54bc5570d0923d6871846c862b1fc46be41af840e4afc1878468835706ac4da843d035e2a6c226831511ea32f41fb8d1c92971bf452f48f58fb6132447a87db177923d64069445099223d46c94315835626d421e81af153613246388c6d0fae2ef20d7c1af035626d421e844d062a252c54b8ae307ee2bfa54bc4c9089a10f44da8af5288a10ac5f08a9707ee2b7a5f0c80d0fb223d45984af595f62ad457a8431152d252e3ec89b5087a13245668aaf15ae2b4c5648493085a252a18ac1ab087a11340d78315184a2f82618c4f3285e1a9a5f0c137086613246188d1717c222c46944c31826e10cc2648c3118c20fdc5e988b1812a22c2630c3f7196930c61fb8ccc984b06bc0d58315087a113426484330fb22bdc5ded1030e7a4b4a57bcd0907ee32a218ac43d18b613240d881a30fb2511418a8a97101a321c57b88f58d2625ac3f58949105a1cf4383431598c62ef43f58435230620b20d5c1ab115a06bc18a88f5164e2b3c55d8b1f09922c8c40587db086225ac4a48a55164225f449691ed0d1e094488186a50e7a1ba461848f5862a23d46a64b37886a2ed247ac315035e23d258ec92d283a1a92558c053016523d626491ed101a2c743ed8433156220544b5889d1292295459b88f5086e2b141289103227e1cf437487a30f4a4c14295835f09c60c8c019809521821b946bf4ac5a1de364a47ac7db08661324406896b1292295459b883f131225b44798815113a2b141289103227e1cf437488f5012a181627883230a82181247ad1ed1afe2be447a9452958b47b46c988f509c61224245920915f22b1465d4b37a3da13245fe8bff22061fb437b873d0f46309436e4b1d901a2efc6308c7518da10d404a87d7220625b439e874911e631bc27886f721e92ac6406843312da23cc40a889d1b06300c6cc809504a2440c278913f06461cf42a086e90c0b0d7c3d44315835622b40d78605062a2ac458d8b3915862ccc2c6c4311016094424987d912da25f4484892d0d4e1f04346858d166e17ac4004ac1963a295458c4ab1835e06ac4568605101a0c543ec91ed09922ac4218896b12922b0421b8d21137a2cd46edca5521de2cc2690c7d9101a10c44be892d162e2c746908adf0d1e0944a1a83ad236d2b0640687d912d6252441f898923da132456089bd166a295447a8b3109c61fb437b84890916482436e8ae1158b1cf48004ac1901a25ac4a491ed09922c5c58e88f522062954271873d1632122c57c4ab18fb2132455c8abf158a52844a5842b10322ad430384371bb6108455889890fa21f8c40e873d0e922be45604ddb8d1e24ac4a29381287a1c1c54f86e90e7a4c1218acaaf15ae2b342648ad3152e132456b831510321ba43038421172f1f344014315959a2b4c249868f1e221a8c18a8b96937b124c3ec896d12fa2a04479892d09e60c4c9c048ad8c4226f2302c1af0c0a316c09b84330fb247b42648bf9115a02546b588b18fb2094424988b109e60f6447887bf12d522b66c588ad086e0f043f888f509c6369e244945c97f31f645fc8c13183e124c405896d121216542c985eb0ad615b42ef8c06976b25ac4a48a548c0b18140d581af176923d60698dda91df04dc21984f311de23d448288750b264b5c2b58bf5831e184a5dac137086620343ec84c9102a25ac459894917ea2ed43038d2108422a5c1d587cd07b2092c6d38a5510061bdc6b44da7975e35f637e8802976b) (q (ReplayFast.packedGroup 6 0x18842f98b3502561652780c5891a023c04788c6e91f4630442fe4f01892617cc0cd86212956269c2b68d04838b071452f4e9788122e2a6f3c2452169376e3eb842d227e36f61268b809b7711fc25141c587761bf40e24db39a1236b62048b869b3310245bf4d95833618846328d8b25ee185c4d786570cb20f242718ffb15bd06ae3eb81aa838b1cec40c81c5199936463eb913e9b1f124c4d34d8d825617ac2c74d8b803a00bc65d4d8983a2074c028814c9b0f17c46a246e18bde354a0bec0d30cb901de310861502fa01dc37080e315c536060cd8ccc9197116c4654d7f81c61582699c73d0c5e4b4a694c9630ccd2c763ec85f3163934862c090da82d705ac3344d1d92c619ba68bc5810fa907160e283de99a30dbc4204ccd8776433485a4cbd82560f7a65dc14d015d32de3198f4292c724944b14c65833618846324c9f8a8a343a647c5451a9d3226997842098d30dbc3c54c67803a00bc6064c658fa6161c4d7801d1819312639f8dba98631d043f18822985b14d42714c138a8218bc33340af83a2075407f80ae9823194c44b4c0f86d60c72606c14d1669300e02481f90092300629a865c97f3022404780cb01b24f0a5fbc56d17c10bee012824305f6039a5e8c08b005626ba5e4c545189d2f1e29a853725a52ef6349873f0e112ed65dd842d187d2ec61dd814307bd2ce62f88c52966f05cc2dd4b3595be2cc60f581d0965f4d3c2364b2b81960354112925e9633065c4d743c7878e0f2401a4aff811602240ea4ae3844a074a56fc1d103aa03fc1124ad78a22040c2b34ad187f6101464f4ac5891a00d255ec47d09c52ab631987e123092a3e2bb85f70b49277629d84be8f6b1d0438387b5103926f631081d503a201dc26992b291e71f6c4be896b21ca22641ec832101224fa2437c12b03f607423dfc20523f512a6319910e8913081488244199222435a0dcc9770fbe1d14319934880ff05842f44049809215e430e807f0bf64cac340933521d212a203fc0490c3a15e4309818f139602ec2648b1900fe3edc244843703722b5c6418bc9191229141028435083106e60dc83fb15c506e62ef84330fb618742bc87bf086606e46c745df87f63322244c0490c3a3edc2bc8b1900fe184c0c789cb01761324547848918922b5c6418c89148a081c20cc7d7083112263ed8a8f0c3a15e4309818f0912177c57f83f715c60c5455645df8fb6177c3dfc80b12da21cc09882050369177e3ed8d33183e372412881310bbe2a320dcc7db183e372404a8251037204ac2d4848f09e630c447887bb12d506e63ed81b90bbf21bc43a90e5102a1efc1ec44899b7a361c5978c0f101623ca05dc0490176188c2fd86810a5643a4271857908fa4cd205dc0490c3a02ec918807e817743bc02485790c3a184c0ce8b1923da177c4e5905509c6034c11088190e6e02ec26489dd086e15e430e8613033a0bc40b1818f13962b142448c5f18aa2b2c4de8bc718ca30b463d8095040a056477649bd8fae1d244de91030c6610d45e044898d1e15e430e89cb101a2b7c2448ad1161e1f5c3a489bd220618cc2188abc95a31f5c406843315a225dc88183ad20d61d2440f8cc089131f5c69c8b0b08661224881874918192b7e3eb8bf3086209444be8adf075a32c2562cb2b0fb62afc56249dd8092272c2bc861d0c262c644ee905509c603940ce8b310945277630e857920aa138c072819d13ba2cc600e88ed13c6117a568c68f0fb618742bc880d12fa440c56f874904a20fec5e84ac5901a25ac40a88f1129221d45628a5515a22cc2562cb351b1a2b1460b4b2b991a32046438b2b18f12cce128824f1691177e2fb85de965718cc4de4b29a1ca1f0e3e183d8963f1fec34c87d4963b10b465d4b1b838616a24d7c9af08412afe2198431157d2c664df8048962f0eb44be8adfa1ca24b41ec8ac10d4d2b1621a8ac495a336245628c10891310cc406896b0d1e06ac04a82510dd21222561c61d0af22b0a566c095257d2b0e2d29313095311f425448f392da025443988f315852b1604a8ac389e606e4560c48f025616a255cc61d10312a963fd94969503251c49c86bc94f718742bc805b00ae16a24f1c3c10fe21f524e6c737259526f652a912d09e1269ea1e88efa80224c2458c6e914bd226e128824f167d06c60d88aaf085a2b223a5c42b086610c455a4605892634fa2c6c49317c113c63a487df10450c7e249930e836f04d42c741ab8862094489f414f8fde1f5207ec0951e0101260d588170e6a01fc02481ab0e6a1cdc40b84c901fa053c18f8da31b02202c5918c01012a365412884310fb625ac4b6889911e221cc190832309e20b8c1af8541134e063c0db81fb0d0a364495f846d1a390c7e0a781ab0e6e1cd407e8049063e2c9c58f87371576094421884c90d1e20343ed897d22062c743a487ed1641122644c88f112920c8c278870706be150439e87a8879f16dc773431f829e10cc40687db0356012426483cf0912094418f825108661cd46c1868f101a1f6c4be9103163a1d243f68d7e891310cc3ed87370992300c8778b28879f10cc40687db1b3225dc4a18a5515890c7e04a896b220644fc44c88f10e7a1ba4302414f98a201260d58735102e01fc0244093902e27340be8537113501fe3f58f29105a138ca2a84890c2610743ea404983561cd48f687370992) (ReplayFast.packedGroup 6 0x34b2188cdd512b624ac4a293e1062234b2175c33f05d527fe07d87850686456a18dc7d7101a0c6a4dec92b118e4f848c1858e8bbf0244a1143b38926350217dc4931a7101de03b82fb076610dc663819b199a0fec64043b38bbe11341d9494fa80e25622efc2fb00ee331c6918d8107ee320217dc94f086e01dc17d8d810bbe320a4a7c94f07670ecc800494f80ee0bec692844d07fe33224a3c5f7100d23ce377837329464f8244bc8c727b9204e0178b1885f7066c31082fb0fde30449e088970afe40b431786510caa47141dd83c10792017c60f83b3912e15fc0cd87ef205a0f241e083bb0ca230443108655238a4f0422f80d1166a05841d98a8f182d0ece1128d8885f718840cd868f101a1f5c03b82fb086e10f466688190766402439d856b0f9e1f4c86c8bd1084226bc21d843905c6434c01280e709a62684317853d0a72430c4098c1d1a5a332c6d48c85129e251a17dc2fb2001204e6dc8c491b7d0bee17d844d00ee2b4217dc621033601dc17d8b350286315217dc19b05f6303480442fb889a18840cd868f101a1f5c03b82fb1b02319463b8b1718524bdc3f481590ada17bc1d5862f12ce243c2dd43ad8dd22ff217dccb907fe346203bcffb18420eb46c088131ff610dc03b819b0c4240241d988190ad61f3c3e9873b17a2433421089af21b210ec86982fb09a6268429e8539218626f46e48c8d199e371440687db1e2d20be24985ed17ed0ece0cd90090fa626bc2bc862113fd0eb60cd807720121f4c21082e31ff61884417880b07661f5c4098437107e262440f8a03180e330c12883ad11e5280e0cd87d7101620fc4c4881f12ee250c21082e31522361469684c90e822684317895517aa43bc660494f875a1fa44a7482f87660f2c4098ffb00ee066c31090090f961f4c2bc8587135e20bc4ffc86f1b1520be0cd89af004a108421d862110321cec86c937109a626843178d790fae20341e58d89105e20121d9cffb086e0ecc6c090550fae204c03b819b20121f4c21089af004a280c60189fe940710ec310881903361f5c39d90d926e2134c4ffc9a10c5e431a1d9c8131ff610dc03b8d81185e31fc3f48c950d1e280c4ff8a450fae066c804856b0fa615e421089af18ea0b8c11485ed17c22a444bb90790926124424a8943076634b441a852311ce132a638c92d1241204e7fd8813184336043f78437033618849e088970afe18bc32886550c2e40b402f83c9183f058460b90d90872039a60bc7ef23da138c2f2801f0bee32ea409c0771026360460b89bd9ff610dc8748d8100ee40243e587d30af2161c0cd89af004a007421c843b084218846c4814d03f620144de85eb134218bc60d4c17982e10c46464c1ba67a42b260cc7410dde208c602d15727c12f5640f895519892f4e2f6928c90df18b491848139ff601dc0cd8621201233342b587cf0fa615e45e88421135e00946c5843b21a60b8c0cd8ccd0c42204c408843721b248c49b884d3134218bc852853921862f5460d886f0862301c5e98c0518321f841d689890d1a259a437cc7d18e24cfc4379338983730743a08749192210c460d4c1d9a5a44b44104bd5983a2f5464a8431183d307664b843118412f563478813102247442188c1d17aa1f9c39f83ad1c5634b28e8cbcd19261bac39f8dd5200634b28dbcc45085a2f128c1c12b048a0f828bcc2c7100545662a28f2c9e6710146364dd58d1e1e2c18683171baa34b2547c7ef0c5a15dc547848502823ccc8165133907e446e46490f4a21b17c488250f586de11a2874c7e10fc632fa857c7d71ffd41563f087e3184d39de73b8d2d8d1e1c225efc42b08622f7a604c4051a59301640f8c091bf230127fdc077033618847fd90010fde225c2bf86510c2e40b427183bb0792007c23e80af151e0532800d0090fa615e48004ffb8c42066c03b8ffb0fde4f0444b857f0caa18bc957805f09aa40b41e083c7014e117c9b981d2a05b4eb44d74ffb833601dc7fd8c0d8fa626bc00e90cd0b0e15e431090b518194026310819b25ee185c0fc8c00a00318840cd90cd216a2c5a7ffc80d215e50f2632c57918c93fee0cd92af25ee134c7c0c1f90cb93d96310819b077632240fc81eb0c2a13f40e94077887a01da7a3c3fb19513cce24d83c69e530dbc458931e9e372d64788c40118452bd64b5868f279d01de03b862d0fd6066c78085791396268c95790270c5e196426a805f15be0f1c0a18af49e03304474bc7eb2815376e13a86bc95eb18b46338bd1135e108400e8025005e0d5411f845101ce15e457a4c678cae134c30a4b1798ce26ba57bc06f23cd1ec637486a480ef10f458b8077089a2bda20cc9210f62106257bcaf718ad2c5e03b844d162e3a5c6864d958c56066c9ed4b1780ee376c347880d089a2c5c0cd87d7038a365431585791396185c3178ac30bd6441a58bc7d71a0630fc5ee8c9d0c4215e42188251162d376e03b8dda9d2f32b41fb8c5a9bb716246ca4d99880a315a18dc31b12f90716215842d177501de3f583bb038a01dc0cd8621166a050c6a44077833618844d78421166a17cc03b823f025618bc2b5858f118e247c334820d1a1107166cc81c51d2e34326ccc1c51b323c040cd862118222cd40a185fd1f461ba46ed8be49e03340c30e814303362cd26ccc1c50b123c047888d99092650f449889090336))))) (q (q (q (ReplayFast.packedGroup 6 0x52fc542906305b1501e347892f1292501c3524f499e921c1aa48c05b259137263298dc895eb1f5c57a5489901e08142148f2ca90b079c0d051a981f646a289bc1eb226d2166030885884cf099c87c90d4a8df139ca42526387ce498aa36c5190b6248d28d7c10900d207e48d7545d811a0d4c07351ff8a3e11dc257424186060bfc12087249b7f07948ff4a79821219cc6df4a118e4229e24fec75b0e4d26de30e949a81bb27f4a2789b701be037402f8a5f213252fc37e862f105a17f43bb861d0af22842a2cc0f300e1514e34a92cca89f2934968805ea87f149c11593f0a8632304506542f9f6e01da506c3af084a1052500c7010eed27f63f78a4d141a27f402f87eb0c662802968ca490c6629ba508d2d10c2128363f787eb149a017c3f883fb141a18cc508542d826e1652a11c45b2841503e3e887c907e9503640783af107148a601e93a32451502e49589452686501e696824505c60cd29e1c73707261e927a0c68d1312262c4c6892b1272116c7a052cd8e664b3272cd0f704d92c0e5818e58951b10bc5464a31868628c2982c7ef2785333e397930498cf02a4667474b8c3e319a0d8c74b0361279e39889e6999318846644cff901633fa992c61d2649500608b8992a08700cc821415580c605529fec7d722094a2e15b94808a1b0d44945450b8a1a205c28553f18d6e44ac82753eb809a44029f4c7d7107d4f9640787d908464a729dcc7d727714f6e1c8838101cd4dd630d9374a79f04cc9de50cf80b2433c0a451f18fd647c29e1c5f9100d4eee32292d2a767097c1ee53ad821e11b29d5c3bf07bd4e66086916ca72717ec340538d843a4dda87ac42d21e94b864078429107d1d963b292e0a713097c85a5383a4fa18529bfc35127194dde223844501cd4dd63228684a6e7081c334536986760ce41c08306a6cf0384071877895c7022c0448ae2a6b302240478510a69305741fa533f9b8a3fea99ec7cb0f9a04a299cc21b25e14c863109320a65f0a14121532d8dae1f5294fc21b253d4c866668617252e07cc073531b842e11b298cc1d703a604649bb531580b20532984c5810919345e3fe8d16a607075c0e9813926054b6e3af92db0f4d0c76172831c99ff203c4068cfea60b1d643934f2b8ff23caa981c08b00694c06045808d08412b8e06580d515c54b2604792c8a5f7371497351c3a386185497ac52f0cb94bce31793329993066466452e78afe50fa972d1c50c294b5e07292d6a5b70d2c1a88726a5b30d2c17f4d7f819e35fa0f7c1ef02c54b5e069839ea5ab08cc1824e359c6a06040b78e4ea59707bc08f8160a59311f401a52c387260cea908c42524214b061aa8306a57f1c0c17652b98b524a963e983dea4ef0fd40fa816298fb1f4c3e88c7ca4830d641484c019802185a91ec35d0ef9482629c84c0a3cf1f6c9d851d1877250fa4abc42712ad460e31085870332460c6168616a3071884666861309c60664859513f832a184a896cb8126722e1287fc7fb1b8a1f52874c47b1d5543662bc8ccca0ab0fd4816c1230fa9400606880cf08b93fee3fe8f2a9ecb1cac3af82fe9e2f04e401a4eab877a0efc01a4dc587863712715c5d10b8a1f526eac0d101a61df26e4c57f199937161e280349b7f14bc2b04d1986b60a4256fcd1915bd36e63fe8583078a1f526d4c0a927fd2d9e2028b669b0f17cc6c34d8b8e6626d26c4c6211b0b065430b415f82be4c1a6c0ceab05820af41558e809a4b046c08e87d49a3307b40e84ccf8c5a4a42666c6210c21332e11281ce9993161c3094cc7887248f265dccbb1aa1331668185ef1a0932ee2f78d5c990b4bdc4d08c838b0a138a617c029185d1b7e3fc86de879317ac84c409380ee189c04983c91032321439d8c8300ee086c3138689248a11b2642ccbb00ee189c40c821b1909330e68281591939272e2188bdc8793320c64a8093079221bc4e54cb98c4e20624e5c0770af2066c4e543c999063254641910900ee189c40c873b1972066c1e449cb935e00cc31389cb265a185a660c0d1019e117a65dc5fb00ed0f2603b8627191207e410983c89973320c84c4c958f9a2012642c6890a025312641c0770bf6024a63ec48d078d31de23d84c298cb15542ae937e98931a3c3834c3185be452c16c4c29966a0f721e4cc2903a5024e1e480929853189c40c850528750f2661483bb07921f4c03b862703364bdc30b864309c6007c65d4c2f8032053457f4c2980ee189c40c87cd0fa6066c97b861709fa074c33a88048637094418d443b8e762062049c093033601dc31390cd135e0f746c54093812610ea481c7e11206208a409c3fb18a510ee409843908762f42610c9851bf1204e03b86271032204c224844b17a32f4403b819b135e437401280e709a6190c4d04813902601dc313819b1eca32241098d88983f44c44b847678c4e1d9c41645598dd61cfc18845518ab21544073409380ee2f44313819b0c8a26bc22889a11032113c012809321ba319c0734c17846643fa606c78722b5301e3fc87d518071a5ca4a4bfd9202163a5fbc49b0b512f5602d84a3006609aa481c9030b752cd612d826300692c6640a88b3026a0f6258bc4bd0dcd2b46249856f27012a3e3a086ef062129162c0936694071d04618912d0e111d863b094450f4a48ec3d143118fae0c4441f8977227e256c4a1878b0616) (q (ReplayFast.packedGroup 6 0x153c184842d06163b6411c887121a63b4438080830ea21d4c42c86b50c6e431a8e7c299059a0b4c76b943f1da9420e1bd84671da53bd6847829d1da9289e1178a271dbe0a8c8274a27845e0d248468ed505360c2c13e91290d560f949938ee10e060bb48a088a11dea3b8c8418031239e289c7694ef58f0a3bd2ac1d3fb0f021e0c7718edb27b30d3c4b7515d8d6e11c429384b68d8b1b149ec409f813e075a7d8c3dd21ee3e9602b81489a4f349c2028c868baf17342e187d48ba7174c2eb91129deb03ec8ae4e67ab060a5271ece3d1cce05dc7d24e3d831638f2777ceef06260c2c77a4eef9dde0c3c7d855838eea0b82709ce131f063b6418c8f749c27440c7098edb01e654122eec5dd0fa92aeeac18abb026a2abaac1c13102662efa89fc621227d3e7e0c281771f3d3e669be8f9289d7560c7cc84eb1dc5560e27684e71dc1464e07a919329a1560615b8b86aaff1464332854eaafb007c260557b8c9e497247cc4e729a21c0c47c88e5099925fe1f2897eaaf3139424f54d189ce5342abbc04f00e5407e9db93b5067137962178de49d1f3a3c80f82c11cdd3a3e15a82b71d1d2c860f884208cfb19f48b84ad5964204d456a4adb826a04cc56d55758fa21c7ca474aa9955208341028aa095532ddc1018aa8aae704940d05571961217bc5834b5796ae226c5bc46718ce220229f3c42f08462b9a91dc80b101e339a338c72f0ce21cbc7628fe1957217f27a6c42d085e2ada430c8611fc23d32338c671103127be3978fa324961d6c91d92d30f4618bc339805e939f050c9f349c9939e27bc21389c8a7cf18ac57f536d848a4bfa510c80f101a28827b0c08901164db24f4c5450cdd26b64b688730369073e044808b039e26b44f48f60939f109421889cea60703ec44648cd88462332010c9a3004202240168029003200ac0a4814d0c424c0a972c089011a46b291bc0d901aa023c04592e4a2070c4c1878f769fdb1ccc91b4f678fae440a7aeca231495201e3f888069e274f9c7ae41a99e263fb40d48f66a7f71ba49fd88029d7b1ac475e556f83523c5270bce171c2755bc709830b1c3155be18783131ce555b606c80d50b821972a5ac7cd296955ae76a86a11db94fee047808b0f96559c9fd55698cba559e30d8616a49f032c927530187824c02725ce4b1c854fd606c80d7011e02349fa53119cfe1c0c7484e7180ce03c48a94a99a2a212c2511c08d01164c424f4c9e915320b945114e179c2e39c418c8e92aa771fcc34a953aaacb00b400c89a3094d558e2bf8618aac300c42c292af03e707cc308555f89a6190c308555d820202b2aadc435107d55663218684aaaf14dc8fe4c0b84560a7c13f4bc396be32041268bc296672ccc605824b174955561268bbea78b086c3415131a2621a8a936d19124da4f142228447273102660d48098aaa70a5c16b55518d1a4f42aa7c0490c21553632d925caa9705840178296a24b03ec8924c05980a4cc2aa4c2f905fa09aaa50c62923a5376e3f38ddaa4771cbc3ad87a324761e92a14c73f294250a2a03c35f280d551e373954107d61f52aa2c359223a0a3c11d83dcaa87171c854554186b2518aa9fc45502c551061fa81f520aa51040b15499a55e5264308431d884e0c72a9ec23f060154ee3b486dca40b007490255398dee297a99fd33f00694dfe29e937eaa6f1da4969503589b22682819c06100c6019c7245031a06a40cc28e9030a06b14642939034a9fb03cc15f878729f9083e331820eaa6b205c0e9523ba4764b4aa99c817066d54c619383a0aa5f14f4a8c4ccf8d2a333aa96c799295d54ae08c811d0c2554a631585a8a4cb155c93255278eb24a82783c1ad034a3c1a4c2c6b129d11ed686a90f904dd0276293809c8f5f03ac03847ad86ae0c1a383c80d0f5a252438387b50f5e26123d6c98d12d61eb440e55258a5a1312a91c6fd10113fce340810d0d053c663ec883e9e173c2c0d481a51e313c2e78581ad1fe53d7e7af8ed6a42f1de490b877a834f3d8c0d38f6c9ebf3d7c0d38f68aa433b7476b8edf0a4e08ac23893f0aa3f149c9f8551d8e06298aa8dc0e700560a3aa8cc35d0ef1545e0b981850312393aa8ac23f05fd544e0f8841f24f954463648290aa1f0c3c19f8374aa1b08fc86a550b819e038c2b14abd8a562af2a84c1a12a03006ca8055078062006c39884a283e707cc0d041f783ee059a7f0c17f03f621847f0512586864494518488d845a0c2c44655059db63b548d28ed8aa071cd43989364aa0300c425154ff810a0cfc1859126a9fb0cfc1bd54fb821201eaa7cc73319710d4e11c8353051d53de08394f5869a0e9a0f7c11f03dd53ce025814ca9e314cc24184c6a9df09a48dd94ed8772015c1ef54eba8e622244a086f0a5171ac494584b0a9d34adc25894e7801a004c87e54e58f1226ac62454e3a2e60b5aa70c7370669537e26c92aea9bb186c3228612a9b7045c0b254d986b60a52a6bc1f502cd41de32190770c21535630e94aaa9a71d748d948338aea20caa68c5170a952e5e5cb83dca99f1ba454246e38d2e12ec37154cd828643daa65d2cb0bd153263e786130c2e122c61654c38fea194c41654c18f12507c35154bd87321bf497882e1295307ac0828220a943139c3c4549f90164f2aa4dc70f0eba1c9249dc93b1319525e2708610a2af37e48ab8970a92b) (ReplayFast.packedGroup 6 0x7a435045b18b5a04142d885b71dca3b9c8ee8675238e17f4315930c8d4304141ae9448879f16b4071853d1dce16dc76781630036428216dc4710a324fec2d785e10d423b6c07d878705b61ac476b835b0dea12bc1e785371dc25344975946e879f041403491bd01ce3b3c0f683ce8deb1a84023847111b2234ca378ee111c2213c46f893f1cb2382c2d785e10a6e3b6c3c386f50de1396607a80708deb1ab477586b11dae0d6c03688e1109e4fec9518e0b020a4e4216dc2db096117862d791dd1dba11c40828519211e3b54ab582b725163b5c1648073003a34643559481096116be8ee8edd08e23bac49e87811db6423c2f08ed483ef041403481f71dba11c4a368e591db6013476a85af1dd61e042f0c2b72b1516beab58ed51dba11c425585eb27f614641a8937f1dce16bc25788d911a651bc7708537237a17846aa41f7a7f604140278e5908ee3b840fb914f0a6e1bd43588ed706b646f40bd8ece8deb04140348519096a16bc8528ee683ef013c2f586e90a323bac35686f5096a16b42d885af1d9e3b9c40381f68deb1e04356810511be24fc92386f49cb34aa4775893d0d5a4d7c3c08edb11be24fc37a829905560adc76b8ed5122608c472c52a9820a14648a784b1095e1ac42d685b10b5e3b5c7678ee706b607a429e9448a29f4fec08280690a32237c8a8912f11f6453c9548edb2b1e5642954c06913bd453e8a888fb11be44bc46e8917020a1464072853d1dce16bc33095911db605ec84780731d9e3b5414c82c91dae1ac4115914f04fa0f94061846b2552206c31e559181f61e1c2a7546d927a3bac3c380fb28da14f429b8ee71dc216bca68908b23fd51b649e8eeb0f0e4fec082806901f61464a3688df22a244bc47d854f2b1f198477381ed01ce0cf41ab835b1db23b5c11786b1054e09f2a36c471020a1464a36923509623b3c2d686b103d251241ad8ed6a39f477476e46b5a39e1ad4705558d86160a6c1bb40b58a4e25a48cc84b500223b8431a80b51dcd562e356956b26be0b6e16d86f0a99311dc4c088e722a24d7a449c34705da224c3a8539788e655dc76e4fbd810a3ef29c7c2a705360a947748ed51c1648bc8ef8ee2a4f71adc2939151110612c4009904ea45f24f477492192192382a90cc0fb06920a9404e4abd89ee2af28c5c0f703be27fa8b3c4f71db9027e04f8ed9107a222446287510e061d3e3068ee0813f14e40fc806906aa4dc420f81050c163b4c0ee8ecf0bb24a4c9ab860307e6027ca8a42eb816e1abc153883d111223143a7870305d63b823a7c7830d5e0a9c9fd834124321d3c293851d0a52206c76f8ee31dce01bc0fc922f000a08bc76c8355254e46bc7698e0b231601c4140884d07ca22948b3845ea45f1e0c35782a7068209f444489410de9462e44188a3231527fe3c186af054e0d0443880850106002c76c8ed1143a09f420f83550612222418188c50e021d42438c34100ca43f442e915b045208bc48c83091db21d4443890d50e02106c4d742eb854e076406289ff0a8248bc8d38ed303b6077c175522f8a6601bc3c186af054e0d049b88ed9045e20f450e8889227a0c2c46288451daa1d4438091ed09ee3b74951914b1c1527fe3c186af018a07641a08ee3127a3b7c0378533090627fc9b88ed9107a222447f88c523521d44272870109c50bae1758ee693ff3b8c49e8edf090601bc3c186af018a07649fd834113fe3b440f081e31d9e3b9c2ec86090c0253c40b1816700360f9487f82810d2a2224a6488ff09ca46a24ffc6af0e7a0314306860f1dce07940ef8ecf1da6047c4ff93971db220f444488ff118a153c31b875493ff4bdc10b92d3200111e635581ed0a7201bc36c86c71dae3ba41a082a727f60d7495380e71dc60414705895108f23b824a8c0870a2e215223cc53903da01bc3638ee927f60d7407381051c1642a42ec837982ee3b3a175c60d1da102d628c82eb12a2238c8a888f7096246a4237801308e2139405a8edc85d707641a187850a321d4438082eb0962454447d91a909ca30b430680311da20784767830d87e20582175c46f08e230b476e861f271d02d629a808f06861e1428c8c2d0c1a1c0476880b503b6078476a8ed31d9e0bac76b86b705361d44917827c85d701ac0ec893d1dd21e1407d835907e2039c0828e0b05761ad493d83531db1004623b8ee108e23b740088007001a11bc49e8ee906861e1407d851900ce217c064885d232a23fc462886b1122139417587510d561adc76b830d1dce183476880b503263b5420693611db202fc9db8309053227fa186c0fb0f0a0d0c4c38ed323ba0d6470593a510b20ac476a42eb88ee11c423c8013001a03ec28c80671b9e374427988eb11e2250c4b5870d061a0de421182ea927b562c49e82bd146124f615e86ad0f0a146449e958d096124f63c286ad0a3224f425a958dab0a237a49ec00d0f0a0d0c07d958b06ee10b4356851900ce373c49e88fb12a2236c2a787550c6a09da49ec7850d5a24f437a558b8d5a0d0c3c280fb0a32228c44f88a722a2238c47f935f096a287c3aa91a90a9e11bc23b86330e0213947708c2d1dcd561e76d8785053203ec35a8ee92b0e562646f884d26be001c03855878d5a561649f86f48d6b0d0c07d8299013a3b5c3c285191b9e0b1c76a803d00e22114426884f11c6229447f837706f6))) (q (ReplayFast.packedGroup 6 0x3b9c29284b111be44bc46e90b907ce09fc0078dbe83ef01d477482db03ee3b8c9fd80690b5f0d740f5939883ef0b6c03a8ee927f6041403481f71dbe14ec9c8835d05b7477477582db00ea3ba476b86af290e0a648e68ed52ad653aa16dc0751dd23b5c357948705321e0c76d82cf1daa55aca39888912821bca03ac2db00ea3b7a16dc10521023b5c1669505003e01ca03ac5b11dd60b1476b948705a60b5476a8edb00ea14c41e78ee2858b04148b0807322c20d640f5810500d20a6416282cd1daa3ba49fd87a301ce3b7c2d785311dc60b6c8e745af8b5e429c771516186b207ac0348019009a013c76a8edd22c20a6416482cd1db63ba43d18edf08e20b6c77193991dd61e0cac55161803a0d6414891611dd21b343648edf0b623baa8b0c04f009a3b54ab595808f4701a408281eb27f60d64073852d1dc614ec77587810a663b8437487a30f524774285937d1a811e8e034810503d64fec1ac80e70a7614b4374846b059251c43d194f6a103420403a415380d218bc0a991dd211e417477493fb2ad607ac1a789df08d645849d48ee30592178476f853b195232d493755aba64e3b82ad4c4c108f63b72912c1771c15459e29d810500d250da03ac10500d207ac8b38edf0b623bac1ae8074a2cf01a408294371db2423476a948705aa3b6c1a2822b053209cc0f5916704f622048a09361244a3bac3818ee10df64c9a840d0811dae0b34366935ca10314cc2968069020a07ac9128eeb2b52420476d55a9869204148468ed5045609cc7708ee30546477476e916704f6220447289aaa44b0d74a45853b005a039a8f4d3fb0d621abc76f91e91dd5459e1f281051dae0f9c9128ece8507459c2b1400b82ea3b92004c00900160a0aad3c085045e3ed4a3d8ed505320a948cb8e0a9e3f1e1478f41799d9e3b9406881792b4b427c70555a3809e56869bd8e0aaad307749abc3f11d9d08b604286d91dbe019c3648ee901d2034c06780d1019608b47058109020a4dac7718ed31db614643c3833f06160acc8ad837703be229c77388ff03b255fc772422d845a091436c8edf0d923ba435580e901a600f415c807125562114423884d1dc245a49ab8879114a3b6c19f830b26c2095c1bb87012ad61e1c23e8ee309ee138a9abc10f1dc64d5c28c851d1dbe1b64775535782163b4c0878ee301d2033c01e86ab010a55a476f86cf0b5a4d5c1a38eeb0da21b5cace959f82e23b3aacec3f102d240b6090902ca6af01840b889271d9e076c76883f126ad55a60858ed3021e3b8c07480d3007a018404286d91dd60d1c0b889271cb23b3c0ef95690d560914422884d227a24fcacd8ed70db21b347758ee905721e04378921f2ad5566e1168345053e09f2accc1071c16042c0b88ed2ab2f05c4acac1611d9d4a2e2d685b725154a660f281e303be3b3c76892991da5564e1f88378ab1f062c77255698bb23b9aaa5c1f910561c84ab455118e020c1aa82c6cd26ba13029b5c069020e039a8e3c3f1234705cc767505f8e02541282dc341068a3b6c8d18ed894f311fc9b5407ba3ba3b7433a905b1dbe04148e38a791dc601a4850807b2296006414c8ed505b63ba42d890a51dd529e653c886f2129416e9aa85c7297e416a0ecc1d903ba076c7678ed10b96047c0b1426781f211dc0338517010e01a482e8edb2902099c47388fb11b6077c0ee81db1dce3b3c768811f20be55fc8bf8ee4a0bf022c28b877f0f0a3bac85293650e021342800c3f11dad099e28b847722a212c435580f900ce021ca4082671dce077c3318927019223dc48b898720be1dfc3c280d101a63bac3bd881b0c75099ea40851708ee454425886ab23fe16b444181fb00d254440ee81db1d9e3b44045935707ca0fc476b86b7295a0a8c13d91291dd63b541148ed9242620ac852804d05a6099c20f92cf20015446a8890c91da95446a408067010e145c07c8927113e11dc8a884b10d56119c157912506f63bac3bf9212a9030cf419f834106863b6476b8eeb04720b34a8843cf853608ac1a0851900ce03ec069853d0a6e3b9c7708087079e3b4c0ef8663124e23dc82fc5190a92417c9be43cf810e146403383cf11be454489788db04f607940f183e51d9e4a6476843cf88ee0f3ca36c4b10d623ba2975c0671db603ec158803d00e2211446b913d25d63b5c1a0822b243209ec77583e50a7a14dc7738ee1273647fc0f281e30b5a3b3c9ab8ed0a5d73b6c07d82b1007a01c442788ff109a229442288d725d61aac9ad8eeb0a7a14dc7738ee123fe16dc9bfcecf07e2552a9adcedb056203ec1a195870f0a4edc1bb830b1db14bae28a80fb23323b8429b8eeb0f0a02d605a854ea55300f4955528b82d23b3a923c2311daa4d6c343c01d006608f411d92470472091406981050212041c76d833304723b641858ee51dc63b4c3328033097e13042e986cd0d0e3ba41598b48a48f175c25f80d300e5457611882c5052116c684085b11db5453e2068460a1030b54a4346b583d64ea22d8c10520be3b7423885b1210201cc35a8ee28b63041482f8edd0b62013476a86f51dae0b3403d46f58536457435b88df225e51ca350d05d1db516c608285ad0b623b3c350905f08e23b72350c10503d2058c00d908100e63b8c35a82d51db50f3e23b851f23fe12c41e78eeb0d6e3b5c1669486879f16b41e785b11d9e) (q (ReplayFast.packedGroup 6 0x3b4c705863b078e107c4348301294e0e5476a93650ef21ddc01e829f1dce209c33180c10d56031c05c87d50daa3b7c9558a391dc21394a2a48699dae0d1476c863b083e00c4014802300360f1c05e83491dd600bc38f88691dce21b42c18f310bb604a2436c5872a9521a676b83451db20d2477587211dc21c0431d841f1da210341a08edb005202f401189df1da6416c77180c70186044c018866313d621b4474891b09a218e423b85ad13ba3b7a31dced706823b6c0f48029067a02f49b58e0b0046277c76980e7068a3b641a48eeb005e0c1c86a839108ae4bbc1e2957f0183048cacf40bd9dae0d1476c83411db60d24775833d005e07a431d80bd08c244dc18383c51da61c7c82a83f3234502f61a48eeb0a6e3b8429d8edf08ee14f4773802320b63b8c1a28ed906823b6c06380c1017a044c018801b005210341e3841f1da227ac434886d22a223a426889ab0e023b74a538ed5045620d401e8e0b00fa51b231dc3491dd614dc770853b1dbe11dc29e8ee70046416c77183451db20d0476d80c70186030405e833d022600bc40d876f06020c1c192840d083e3b54768822b13d621a44368835123600f431d8e0b0cc656ba82dc3491dd607a4298905aaaff209c38f87d4a73f20b43e487248ba716b43308ee50b9e47fc76f423d8a6e1c749cf423baafe174c773823b047a175c7728239006613047758ed90a663b843968703250b19849428d62aaff00cc26146378d5e0d24156827d111223fc462863680c7018c03290011d9d1d961a8876508860e9aa90d19d28df042c379545994be33024e8c34b13a1265e15294588e2b14ec0f4835126d600649fd87151dd1234e9fd8ee8910b0d0407b81dd045609f44408885225e234c48b89971dce146ca308663010e3b8485485ad0c71265e29d85c726aa550c4cb84bf0d8e3b8476e846f28de3ba2a5cc0f51dae3b7c115904f111223fc03a8ed32a4255fc3c287811db601f4774547f821e51fa8b6c35122d9459e03a897f8316382a3a6c2d505921b92161c0f5068e1d340f281e303be3b3c7688ed3069e4afc04585e112fe0a6404e8ed705960b0c77484f31da925fe0f493a88e9b03d42938067068e02144938845297225fc35b8ed7276a3b5401e874d00e125fe04283470a4e52e403380f510ba44bc42f88e103d220dc8b384b51d9e16b43a68ed712fe059aa5cc06701ea217c47081e90d5620dc8b384b505323b3c2d6816302ce0ad476a90f729714afe23586f293030d3416583a30a6a0bb4770919911b2239495f89811db14afe29a8ee12332238442780f5064a3b5401e95bca49f3b64114888f868e4afa176c0f503d21aac9278e0b2b763b5c1a682cb276a4edca23829107463b5476c853d0a6a08a4184803d1dd63b841a3870305da223c42495bd856a01c2addc6ab0d6e56e69098eeaab6f01ac1bc524f83d201d416a8ed3249e099c7708535233a4dac76b83510d6e3baaadac1e9067a0d0c9b58eda85430a841538ed5211e3b6a0bac1751da556ce47f8548ab63173c76740f581ea03e4a5755af80ea3b4aad6c2a928f1054e0a98e0aab33149476f85290a42562e7758ee12b03120ca4549d1864a2742a82c23f060d53de183840d032507a6a7b8ed300ea07a49bf54f782e607d476754eb81c6033c2b354b781ee03cca57ced300ea382a853c343214d51ee3668290a7333b3c3d19224a6ff489476752bd857a3b6a90fc1891da5473e29385290a463b7c8cbcee72a863b828b3c5b70969458629482cd05923ba476d83430f0603dc2339461114a0dea85cc3250745429e3c1837aa1433fec25f4755a43e3b72175c06f27f6039c9b88359069e3b6476b8edb010a08bc8f480f305d651ea31bc349055a145429c852d0a661d547738ee31dc203d44a886370a9d42060398e0a927f08e476c85ad006600ac01283471dd624fc8528ee70b6e3b7c36c89418a76131a49fc33f2b323b6a475d3fb11d63b6405c833d0dd2043c8ce896f0a6214ac76f8eeb1dc21ab449f8e0b2b260d4c489829925523b5249fc2c9150a0d4a475c33f068e3b6c775810f0a624672471c2ad0d6252da3d1c1531d9d1d369da86f1856a3b522f0c10b237913ce28c803d1cb2213c47f884d127e211447188d701ea178477587810d5a4d7c2a7854b0de21b3c8cc84711dc213cc29a88eb1dce250c319874d0eaa0d1c95e45e181c600f472c884511ae0d3429b853d1dc23b9c8cc91ff0b6e1aac9bf45b185320d6c16682cb058e1b247058edb1daa00f42d88edf1cb221148b485e101c64baa379c1851da5178676d835b0eee1c049b08ed920c648949ab45b1807a1b242a0853b210a16c476e87011cb221148b488cf26c23b64a578ee109d6145c23984cc8b630d6c29d877685b73b74238958a858b0b241668edb127a3ba20fbc01d0521054e03a81731da501d6162807480f7465c76a407580ea3ba40828ed7290e0a6416d81f71dca477403d8ee70b623b7c8b390a122963b6400f80371daa55ac117925b13ba1aac2e7883d1d9e220443c825706163b6c1f381528b6307dc772807b1dce477476e82db290e0a6476b80751dd24fec08280690d6211c429284b111be454489788fb107a3b641ab85b11d9e07a48de93990a6e3b8c77085e11db603ec3c394d08b633b5ca43829900ea3ba435881f71dca477476e847100f6) (ReplayFast.packedGroup 6 0x11dc76f40f3805201f405e8ed70246048401884a71dd203cc85b8ede81e700a40f4807d017a3b5c0798eeb271e3b6c9b585f481e700a405e8ed700fa129c774812302421b140798ed9081e1dec3be87990f2e1c8476d8ee31dc20a94705807504ce3b4a207c12102461b14018802f104e55fc93a40f38062047c090812300fa00a401181e901ce02f476b84a71dd21b1416280e900ca3b4404180b902260b8c19e87d5081e20ac77381e30192217c435891711d203cc77084118e3a0e6a207c77b0f320a8c76d433d904e0fcca4740f383c6373c6e8847713d6134420784110e021c1491e881b0b6a18fa03ec0bd1dae019408f8ed1010602e4089801b0052373c6e880d30a2a03cc03e8ed90bba1d3476f833d1dd648b429e85371dc63b9c77081e308ee032446d886b22a227ac31d91ff081e104435986b923111d362ee8299017a3b5c079807d1db214540698065023e3b4404180b90a7214cc29d8ee71dc23bac0f1885f11d2260c9cb85f58552382a2eec0bd1dae03cc03e8ed90a2a019408f8ed1010602e42fa8edf0a7214cc29d8ee71dc23bac0f1870310be23a42ee45f58bea3b8c05e8ed701e601f476c822f0a2a019408f8ed1010602e40898dcf1ba21d34775853d0a6e3b9c77081e30192236c87e886b22a21acc35c89eb23fe103c20891888e9b08bc28a811f1da202e400d904f0d6e22247de88e103c618ec77384770da714d477045f581e601f476c851501a602f476b811f1da202e4014852d245a14bc76f8eeb1dce1adc0f18fbc81e7047c09180f501e50cf69c78edb05523bd4705407d8a2a02f476b811f1da202e403e81e303b63b9c769853d0a7201d47758edf1c161adcad6407d8a2a034c05e8ed700ca047c76880830172006c064885d11b6217c435912f12324544474833d1dd617d4299852b1dbe3b8c35b863b002611c48278edd05324e3c76d86d30e02287c3a88ee90efe01f41d386dba57e382a369c113005e53da31dc0d312d256922fac11f1da2020c05c8515017a3b5c03280c910d6217c474833d1dd6236c8a880d30226006c0178ee10bea0c1c20689eb1dce14e42978edf1dc61adc8cc95a48beb3b8428a80830172019442f88e90e02177628a803100361344267847309ca128c76e433d8a2a044c017853b0a7a14dc76f8ee71dc227ac23b833c894f07a415382ad1db64dac705439b89c60e3630f8612858b0b1477385250a423b7c7708941047a1772162c1e9071a3b7c28c8ee3058a147c77042c5858a156c2ae8c2d28aa1d6c3ea85db0cb90e362ec8940858b1ddc3bd871d104a1f52116c121023e00c4294851d0a4e3b9c7718edf219641fa05ec3f1017903ce771852b0a5e186205ec123024200bc14b80bd1dbe1b4c36d87d4817b048c090802f052e030477586ab051e047c76880b9045a0b1470580bd0a4e044c01780f501e63b8c76d852b0a5e0b2c7708ee71dd211dc25894c911b23b6443388e513d60cf6268840d2a2102f606082c51c160a6405e42c59dd6149c03384ab0532020c03a874d059a3b4c76d8ee903b6119c07b885d114a429a116c123024200bc14b80c11dd60a3c011802903d2039c1168e0b058a0424771422d8052008c0f480e701d2048c090802f052e0a3c14c811f1da202e405e4153858e3b5205ec0c11dd6149c355808303d2059c41b81e31dce172cac740b9805e0cf405e80b91dd608b414b81531d9e048409180c0818f3b4c0b88e0a81730e3406380bd01720cf4017873d068e0d0c76c8edb094e3b842fa83f11d9e0e6c950828b0e5e1ccca98843705fd17d676f8297051e244c35582990e9a3b549548e0a894f0d0c76d83471db21cf41c68edf018e02f419e8029005e07a41168297051e244c14c874d05963b547058ee92a7651f4475845f22ee4cf4771839709e649620a9c17702a50e6e14882c924490e3606380bd071a3b841cd84a71dd50e6e018802f129a1b6438e83c50735129e014833d004607a41c68ee10a66039c05e802f06863b6c2538297051e1b341cb9458894f0e347708533018e0d1c76c872300620f14850438d817a056c1c6439b9ff625021c6c4c9018e02f419e80310036008c014802f03d20a5c147894d0d2a4a8436686db05323bac39687310e663ba41a182ff1db60f1cac1896f12260b243ea8ee31daa382c834803d2326129c76e40c7817a0cf40898023005200bc0f480c71dd60d1c1a18ed91db62a24869841f081a0c947688ed5045a0a3c14c82cb071a0b2477480e71c1623ac01e8ee309e6396476f88450a7221944f58ee6845b02f40adc3f11d9e471c0bb94ae824f0e6c0ad40c7817a0cf4089802f045a14ec29e85371dbe3b9c77080c7052e0f940938ecf0b6e36fc1cdd0bb23fd049e01780bd067a031c1f88296818f08b429d8edf0a6e3b8423b853d1dce02f406381130062006c01180290d5612c446c8867073610341e389eb0182049c768439b845a1dc435585371dc214f4773853b1dbe02f419e811303d211842fa83e506032894767422d817a0cf40118029005e07a40738301060e3b6419f8edb26d6382c1cd822d1daa564c489439b8eee0e6c148430180520cf401180bd0062006c01783c70b0e030414b844d0ef90306368932c817b0cf4018801b004600a401781e91dae0d241a083451dd63b6c76c905b1dc602f44ef80e726d6)))) (q (q (ReplayFast.packedGroup 6 0x3b5c05b8ed504560f3c7759219209e382c441807511463b4c2338a30816f0d0403380f50a2a034c03e81e9245e3bac29b853d1dc23b9c043847711a653a442e892711b61ac4897884522a23ba4257928b07ca02dc8468e0a91a701f40f481df03ca3b4c76780750daa382c8ff88df11c244bc4278855016d0f3e1af80e503d20f3c9758e0a84733bac29b8ee10a7a3b9c23b808700ce03d428a807d03d208e476c833f110e236c8a884af251616dc9ab48878f2e4a62436cedb0f0e52dc29d85331dd63b84436823104723b5476c82b326f121b62998ee1010e14e4773853b1dd652dc03e829705220a643cb87051c1601d4769916126ad1e5e0f293568e0b018404383430a2a3c7c42c937d006e11ec859423b898e3b9c28d80f5276a3b5401e87050a7614cc7758ee104763ba415c878100e2464c4278edd11fe11ec2a786611dca130c2e7837884770b2c11d947a8e0b51bc0f48704898f07a429c84c7069a51bc382c86b0e0a234a263d3550a723b6c3cb84c70bb24dea3cbc0f5006611bc23d84831dba3b8428b879705324edc68c8ed91dd61e1447c479788f63b7401f84831dc214e407a807123261e14775835b0f2d21ae0f4952090d30b0415a8ee91daa1b249da48659dca45fc773485b868201f40f488491106047c9bd885587ca0582412c47b296e56442a78ee90f0a522c77543079dba00fc1528307232656aa3cbc84f11fe21144678517210a3b749be803f232611cc8d484cd0efe28047754757807a0d0ca5b809d00e23b5c422806d22d207a41a19361013a3b64a2e8ed68e3f0d6c36494468de704343cb853123910dd63ab8ee90a820dd48d381090de6382a1bacedb0f2e14c40f4871f06ba2154073808d1db20dd476b86c910492156034806b2b410dd61518ee506ba1e5c298885506ea119c8b38ed290ab20f43558825a1321dea1bac2a3068252dc44188a306ea0c2c76a91df12fd1c7e3cb85310ace158c76d81e90ce619fc7738ed32b32077c23388551dae2094355885b06ba1ddc38f80e690b701a4035937e90ab3b6ca5b81e900da0d6c364944728ba0b1c3bb829920bd2096a5b81e92b4e061476c8e0b011a0d5c03480e68eaf3ba43cb8531021e51fc705874d8ace062c772867f0de51c862b186250acd1c7e2fd89a48e0b0b2ca2346d580fa07a491946cb83d203a407a8ee327f652dc76d916d1dd625bc0738edf0a564d7c23b8ee08cdb0d3c23590ea8c771ccc19d45e182c63b3a2eec10f22d9176e03e802b003200b404793fb1dc23ba428f8edf0d8e51aa2dad44322ed104639087ac881f1adc9c783f3a56e539c25b433d88d62182116c52d1dc501f61168e0b00ea3b4c03e91a2860f1dfc3c295b8845b01f41bc417580ea05d205bc0b700e1047e1528997016f001413d407d80fa02dc089c35d1dd502de03e80b7017b0d3c76d40b780fa02dc05cc3591dad02de03e80d1003602dc14c82a5210102dea5b80b700fa039408f8ed1010602e401880bd1dce14a40898e0b045a3b7c91594b71f7a0b161aa8ed8845b52dc35b8fb51daa48bc091c85b1dc5044e05b8065023e3b4404180b911b6454442e912f03d2044c76f86b7209e221c00983e5096e16b40b34113816e047c7688083017201f407280f390aa2164355803f2b5102f601880bd0a3a149c771833d1dbd02f603294b7016e01f408f8ed10106048c09080b90062217489794b701ca03441aa89ff1db23ba41178a27209e382c05e8ede816f01f407280d1023e3b440918121017200c40118029016e03140f181db1dce3b4c852807513be0d647758e0b1db63b5c15280bd013a3b7a05ec1e905d6176477486cb098d01f608f8ed1006201f41838edf017a078c9068ee6817b00a401181e900fa039c0898ed3234e0b1477585e11db61e1428e80f301d202f476b811f1da2020c1f9887082270b14775822d02250cf62ec907e8227047c76881db07e60b1477580f30052008c0f4807d01ce03a405e8ed700ca020c05c8113005e032442e886b12320cf47de87571db21c04a7b43f3860e3b7c03e803124550cf608f8ed103b601f41838edf0062206c91580bd1dae019408f8ed1010602e4014802303d201f407380e9019221ac0798113110e0f9419e4307858a3bac0798029004607a403e80e701d202f476b811f1da202e435b8527060d0cf68a78192860f0c1c76981db29d10c1e0748075013a382a162c0f30052008c0f4807d01ce02f476b811f0246048401883070b6a17747708411067a0b143ea871f2aea3b641f2815d22522204472840e867b0c1c03e84110ef61dfc0f4811f024216d407980290046039c0748ed10172044c1f9833d08c2117c206846321c63b6c1bd88a110ce27ac77385db10d910460f4811f0242048c2da85dd1dc21aac36a84111dbd177638e8721067a1f522dac30700fa048c090811f006248f43bc86ab0daa3b7c2088ee1073619b43008818882303cc014802303d201f407380e9017a3b5c08f8ed10172147ca7481db1da601d4a3c8e0a860f03cc014802303d201f407380e9017a3b5c032811f1da2020c09181210172044c018802f1036209c41587d51dce078c2088ee10a424e6c064885d10be227c4358917225e23a44f5863f081a16b420783071db23ef489486ab07ca1ddc22b877f08c6438c1bd8eda881f1c0434a84d11282) (q (ReplayFast.packedGroup 6 0x3b9c258908b130d02f676b804d00c63bac0088ee927f601a40f482a7017a039c29880b71dc502f60318112813f013476f80111dd2020c76b86b100c63bac9fd806903d201ec76d878723b23b8a03dc04d1dbe018c775800900223ba49fd80751da601a40f485dd06a2128477180e71dc203d428c853d08ee3b9c258866322a223ec03d85488107018c775800900ea3b4c1ad94d9276e34648ae95691db2007476a8073010a013476f806700223ba4074810702123b6c771833f06160acc28c8c0c809b018c7758009013e01340418ed5017a3b5c3438d18817b004477480631dd61c5476d809f02123b8c3c380831daa0acc05e88fd114a23ec441804d01a252dc29d81e9068208acac6837b06ee09ec76c846306120f940d98cc108ae1314260841b1a41020e02680111dd2018c77587151db6027c0848ee30f0e03448ae8ed706820a9c05e88fd114a020a05ec04d00223ba40318eeb0e2a3b6c04f81091dc61e1ca5b853b01861302026c0111dd2018c77587151db6027c0848ee30f0e52dc9fd806900fa1aac36c8ed706820a9c05e88a3114e220c47f827d045208ac76a804d006a030e23d84831dba534477040bd80c63bac38a8edb00223ba436c8ed7054e0d0404f81091dc61e1c041409f80c63bac29d80111dd24fec03481e92365018e00480111dd2018c35586af0d5a3b5c76f80bd1daa4574068809e817b004477480630d5a3b7c3578ed70d56002405e80d10d0e0a4205ec0111dd2002403186ab0d5a3b7c357809f1dad02e61858376813f01cc9ae957c80c7018c032c09f1dc5018e0318edf00223ba449e8edb020e1e04004908f2aee3b5415b82da80c700240088ee900c6034c29685331dc63b840328edb211e55dc285937d2ad634ea032c0630a663b8404380751da614e477381df0a5a3b8c33180111dd21e0407a851501a61cf4004835f06861ea403289c50a9a01eeabb937c80cb034c00480111dd20acc03d406380223ba403192bd00c6004477493fb03d2041c8ce82a11dad018e0088ee927f607a40328ed700c63b6c083919c80c700240328ed7248e02e40318ee6813f0024a7d406380223ba43c1835f0e7a00249fd80751da60d648d7828f1dc61ea4ab480630a3a027a05cc0111dd21e0c1af93fb0e7a002403a8ed300d207a429481df06b2039c147810900c63b8c3d4809f938e119c892406580ca3b9c29480111dd24fec03a8ed303d2462c0618eda80cb004477493fb2b6a01d476981e900ca03140ed8ed12b06027a032c0111dd24fecada80b91db652dc3c1808300ca004477493fb00d201f4451889f11064ad413e94731dc208a476a8483009a00d205cc0111dd24fec0f480c28013004477493fb03d2002476d80b901ea3b8c9ec80091db607a40088ee927f602f4061c34f26d502f676f829900123b6c1678ed505923b5c0f480111dd24fec03480b901ea3b8c2ee8eeb0d5e51cc44488e100fa14ac2978ee11dce4e844bd85ad0bc102e60048edb059e3b541648ed70456041c14c80111dd24fec03a8ed300d201f40f480b926d6145405e80c320b60d247718eeb0e2a128429e91e91dbe3b8477384770cc612c446e88df122e44bc13f83e5251618e205ec0111dd24fec0f480091db602e49b5851505923b5c14c80751da602f477587150a7a3b7c77386b103be53a205ec0111dd24fec0f480091db602e49b5851505923b5c03282cf1daa0a6403a8ed30d5e51cc44180bd11b6077c773852f03b214e477194b91dc902f67748ed70d5e1cf40438a5b1dc214cc37240b9817a00260048ee30212452c0088ee902463bac9fd806900123b8c08481e904ce14b40738ed50172004477494b70456287418582c48247004477493fb00d20024771810903d2099c29680e706be0d6c09182d884cf0024771810900223ba49fd806903d2099c8ec8eea84cf3b7c0048ee3053200447748783024646e416d41238246002603a8ed32346002476b817580fa07a4186400980223ba43c3829900ea3b4c03e81e906820024767866500163b7c04188a711fe261c9388ee6810752dc03a908280170d0428c86b12b2223ec8a88883244100261a094b70532004477480751da607740048edf0a322612004c0751da607741a0806500223ba43c394b7053200240ba8ee5231e145c28d9196801301d4769800b010e3b84299848301063b440428ed900ea3b4c0ee834100223ba49fd806900fa550c8549327217a16b42e186ab27d6002476a83e5110a16d2008c7a30dd206242d680111dc6477c1ba8ed51dd6099c77285cf20ba53ec8dc8edf1db60b3476e86f51dad099e03a921e8023062403a8ed30022077c0ed8ee71da2176476f82670e9d004600886a0894314dc1a8936a831301f40f48162802301d40088edf1da601f40f481630b9e0624772401180ea3b4c1338ee111a63b7423e804f011e14640338665290201a407a807d03d212840068011124e3bac47b854909ca058c0b0945525f5199603a8ed300fa198c3328864894301d476982671dc201f44698edd009e11f428c8067290207a42509151246612ba250c0f500fa07a447d88db0a92293c0c484e502c6128477248d38a32520403e81e908e243240b181611daa16b41f284af11be44bca56900090bb14648f743cf80ea3b4c28c85370a7a3b8477382670cc6564477440b79dbe) (ReplayFast.packedGroup 6 0x247058075096e23648a0959321820d4c92740758b6e01d204fc30928e608ac4409141111e20641938ed8809b039406f80d91dd2002470581e905320b441658ed51dae00f40268eeb28e6222489e88e1108a396477191b10a563b9c770897b274201d636a8ece809b0024705803d00fa07a41ba853d1dc63b9c07a86cf25160f94032400d80163ba40048e0b00fa07a46e78dd1001a3b5c04f829905a23b5401e804d01863b7c35b86b90d6601ec77583750f32143477183090a320bb403a8e591dce211442388d7227a233c43c89e5079a048c29b8ee108ee47fc2d9928b12ca0f944a4912902b5048e35b8eeb06a21aac95d87768187002c77486ab01863b8c3d0852d2a4a50242b340c3809a0024705800b1dd2027c1688ed5007a0a640068ed70d56030c28a85390a6614ec7738ee11dd60d240898edd08f6130c04380f50012382c72c8859108a079446b8ecf0baa174c2e785a72af228e2089c54109d6464c2398e590e7e211446784cc81871aac0f4834f0021013603d88170012382c0058ee9013e0b4476a803d0532003476b8dcf1ba2030c0728515009a3b8c08983a506120ce417181231dbe1adc35c86b305da3bac72c80751dce14dc42288471dc2235c467887908ee47fc4f285b3079a25944a4815b9a5a1342091cee30a2a00247058dcf1ba214e42998ee702b63b94091837882b700f43308e5900ea28e442384eb2aa221e41e889e4824701f40f49476822703d428a80091c160b4476a803d053201f40f4877f0f323bac35b8edf0a723b9c05ec0bd1dca05dca3b8ece8187027c0068ed70d56002c77481e901861e641c38eeb00221adc76f40c3902e002c774809f05a207a40618edf00de467c19c834f0749030e0618ee3102e0024705800b1dd2027c1688ed5007a0a640068ed70d5607a435b82ed1dd63964773850d108a0ce446b919f2a5a01ac7708ecf0b6e47fa061c00b1dd21e84390409f801a3b5c355800b1dd201ec0418eeb0d6e3b7c993809f1dc61e844f090870a5a0e843909290813f002c774807b01063bac0068ed70d6e3b7c35593271dc2148c043806f06920024705806100fa07a407a809f0696467ca38839f074e14e4192877f1dce3b5440c829f045600f405e8ee50186236c441827b27520f94acb8ed28187077c769867b28cd02f633092571cb1027e07a800b1dd201ec0418eeb001a3b5c35b8edf0d564c9c7708523010e0d2476c822f0e06027c76e847b210a130c90480e525ae3b9ca3883090e52223c94288911dca5184ad8409f8a4611cc90788f881071e641a883a680f7002436d4075853e08ac01e8e5904ae21f4426401180de0044073404d8d5607a41ba8eeb0d6e3b7c296896f002300b4260400d8d56002c77482cb001a46ac771400d8d56002c77482cb276e3b640f4800d1dd60d34a2380751dbe0024705870b05863b9c1768535242a3b8438180091c164ed476a82cb056a2e2a006c2cb069a511c06c94bb00da1e649248765203e1ccc3b9400b8012382c0f493fb00161aac008800d1dae01b443593b51daa01d476f86ad1dd617740264075869a0024705823b0459003600593fb03d21abc3588eeb1dbe0d4457b400b80162964005806f00da01ac37494b518c20032032cc0b007a4592006c00b00da3b5c03594931d9d002e0048e0b0582002c77593fb03d2019476b800d00e30d3c07340658012382c03e81e902b605841bc406391c2213c72c404fa2260a42026c4f31dc500361a493fb0012382c0f480e50a2a0034a3c8edf12de14e42998ee31dce3b843c089510c6e078c1178ed11db2107c9c3822b1da900360048e0b00fa07a41bc86cb11be44bc90e816080174fec0048e0b03d217741a88ee301ce03d428a853b0a6e3b7c770919911be44bc0068011255600f476a93b51dae20f40058ed90ede4e1c20f841b294d00460048e0b055a0ae476b93b51da900360f493fb0bba3b8c0048e0b0a6e3b8429d8edf2332238442788df225e14f4773851501ea0d443b8800b1dae1b5c006886900e100360048e0b00fa000c01f803d1dba3b54489823114f20f941f7830080170024705807d03d2238c1f2959708be11ac769400981061aac004800b00f63b6a005c0650012020c355804d1dbe018c77580111dd24fec03481e90a3202f41ad80e70a6e0f3c77088fb08ee2a62004c0111dd2041c76d82bd0106018c775800b1dae1b5c36880111dd2041c76d81091dc6013476f85190d5607a40048ecf0cca564447d9151096a16b4ace400980163b5c0088ee9020e3b6c0848ee3009a3b7c28c80e901061aac03380751da601a403e81dd0012564447d88f722a212c442e84b5001a11dc76e89271dc2013c49f92c88013020c0318eeb00163b5c36881091dc6041c76d80e901a61aac0268edf0012004477480751da607a432f86631dce027c19f8ed906a620ac1f592e70cb9027e0ee851900ce027c46b8927001a12c204fc7872319002e0268edf00223ba40848ee30a32041c76d80e901a6034404186ab27f601d476984a70682030c0054083809a3b7c0088ee927f601d476980831dae1ac404f80d101a603a40838109094e3b6c771800b06821464061c6650f7253a204fc04d1dbe004477480831dae1ac40318eeb27f601d4769806903d2027c05e8edb0bba0d442508ee301ce3b8428c853d08ee))) (q (ReplayFast.packedGroup 6 0xdd4775403d80223b8c0f4914500223b8c00580031dae0d040048e0b054a52dc04e8eeb06ea0d5c3588ed9107a222489e88e1108a12cc0038996802312ac00580031dae0d040048e0b054a52dc0f49219016e146477594790d561ac477480111db202341ab80e700d63b3c01e899100c2236c42c9201110600140ac827a8023000c76b80091c16002c15283410a3252dca3c86b11dd21aac90c8eeb095602dc03e835d002200f476792590116023c7688ee103c611dc773882b22fe48f442d870111ce134201ec1e103ca3b4477392130f22180c40c401180063b5c11780850a320024705800b06820a94a5b806100fa07a446d9201110616b413d81590bc1000e1ac8002801b027c6678abc800701b400580091c1607a40018ee3228a3b840088edf05760032008c0031dc601b40f4852d01ce00b49fd8ee90d9a4982006c0031dc601b40f4800d1dce14bca2e80e71db24fec1ba8eeb0e064fec1ba8eeb1dd214bc00580091c161d5c0a989ba801b147c04380031dc601b400594b70012382c0068ee906ea3bac1a18887106e2164355803d274a3b52006c00b296e002470581e927f6039c2988eeb0d5a1e0cac29588800701b4005835f0012382c0f4800d1dd24fec15f80e7002221b476f893d1dd608e429e8537052e3b9c77083e50f2e4d5c2db812723fe000c03140118012382c774800b0f0e0afc2a094b706be01f40f480111dbe1b6429c8533097a3bac3d48ee71dc22e34145828702d201c438240118d5614540048e0b00161e1c15f94b703d224f4775853d0a6e1dac7738ee12332237c8a888a511f656444c3865f1da6089423194fd06fa3b6418490d2801b002c1af80091c16003476f80110d561b24775958706861e1402682bb296e00247058e59006e001c01e89691daa237c11888a504d60c241bb404d8f0a14640048e0b296e211442788d711fe02d2008c00d1dbe002c1af80091c1607a49d28ed5007a0ac472c884d114a4d6c00882910472511a008c00d1dbe002c1af93a51daa002470582b1007a396442688a526b63baca5b85b10efe01340088ed8809b0cfc05c401180da002c1af80091c1607a4975945c801b002ca5b80091c1601f40f486cd28d2131c76a8ee7007a0ac428d800d1dd61e1405e400d8d9a07a429d8010801700247058edb00163ba402680651dc6003476b834d0d9a08ea038c1e51d9d00360048e0b05523b6c026806f001a07a403d8ed500ea3b6441e8881228203d40418ee1011e01c2041c07b1daa01d476c8edb001a20f4440914101ea020c026806f00163ba40f484c9069e039c4e086c10d8e1cb47758703138503d611780831db601340048e0b01ca14cc29d8ee11dd6223c95f918080eb020c0328ee31db60134037800b1dd2002470581e9233e01d44d885330efe3b74770803f232501ee0328ee31db60134037800d0012382c0f4807a810701947718edb009a01bc006800b1dd2002470581e905320b441658ed51dae01ee03d8845227a566ca398ed91dd614ec8cf407b8012382c01e8e5880cb3b6c026800b1dd2002470587a10a5a1d32026c00d00163ba476f804d00ca0dd43d08eeb01063b5c2b1872101be03d409183a3053201ea091c4e50a4e0d2c76c881909f23b8438184cd234212c207ac47708e20a0c77040df8ac61c8484d40838106002c0268ee9001207a403682cb069a546c1f8833c8107002c77480650f42020c76b82cb29e9020e76f800b1dd2013403287a101063b8404f8edd08e20dd4775812300f5027e27b856281073b7c005806506ea3bac2938ee90f42003423b84b111b201ec8a08299074e0e841a583091db208bc447407b8a4e4fc4a1f822f1daa274476c4065809a3b7c006800b1dd2002470581e91dc603d428c807b1dc246648a888fb01063b64046919f233a3b5c04f80650efe1e642a58eeb26fa0d240ad89b1053e3b5204fc46b1479020e171807b1dc23b7c771804d00163ba40f480831dae0b2c385871f233a1cb4a8e8eea810700340048e0b2332237c89782a9107901ee03d8ee280cb00340048e0b03d20d2c8cf83a5074e01ac19282991d9e3b541f3806480f701340f4808f233a3b5c76f80091c16076477583512b6e039a03ac34b2171013676f800d00163ba4072804d013e205c03a807b010640141d38eeb1dc61dfc06f8ed70e162be480f40df861214540048e0b0692056c14f8ed5064a3b64161822f01bd07660048e0b06920aa40adc0091c1603d404e40c38c46127a03ac00b001a013428a80e51dd20024705924907463bac3d08ee301ea056c4188a95209e3b5c0618ed5007a1b3c72c884511ae4664770853500ea3b9a0adc0091c16048c76b80c30de1048e00485f4818753bc489409f8016003476f804d01ca3ba404f812301860e8a091c0091c16206419686f081bf224c77387030da5027e005800d1dbe013477480091c16027c77180df249214dc770919911c2213c72c803d24863b5206fc5151dbe0024705800d013e3b8c07a8831152a002c0268eeb209e3b5c06f8ee10a6a3b9c1618ed928ca206206fc5151dbe00340048e0b013e3b8c07a8a9510623bac8278ed700163ba4264853f1302030e3ce8818813f002c006804d0a2a039406f80d91dd207a41ba87a1236214ac77583a31dce3b8418480c31dae027c76a89d11db21c0c4b040c388ee) (q (ReplayFast.packedGroup 6 0x1a74026415b805e006c13541578dde1d14a518ff082a71ccc17c8338824f15143c441238e6a41b208fd0f9100a04ac2f58594818f04fc06341138e6e0e4c3d540f5893a3fa2079d4ed230d031e132930a818b0dbc87a88cb0f1502f605e8133026a2b6205ecb25026231ca005c00b1e7e3c9c1858f38817302e47ab81811c9902e60b781771c6502de05b8fa702ee39a205bc18502e6394205ad0bf0cb9027e52a86931501021e043809f1775021e87c90b5048a021c5f980b517ba10e421b8bcf08022d04a5f8bed0eea2fac8ab8bf10dfa4bc41cc914905bd02d60438bf321f242d402b824513aa276420483ff16822f3c18a844b0fe22fc45f5915717da1bec1458cb5146a2cd43718162813f10141fd8bdd086e2f3a043c44d087a2f3c1ff8bdc810b020419f830f22b5020e39b87390ac501f6375868d298101ee2e385391f0101d6087909480e3545c71e4065871611b2031c73305f21caa030c0350d3a0bf4026c4d924a500fe132814507c100f639c8da880230f741f1811b00a2073405686290291003e71a817b0316060a006c35d2721002e0059053062640ba005c319061e40a2004c5c50ba2444a003c7730ef614dc39540038c762a22000d39900060024705946f0312000476f85d91dce173c77280091c163b6c0ba8ed7000603a442d88fb000e3b8c28d86610a92153c412959126fa1e14ac58ee8800f06240008edf0b9e3b940048e0b000604340c38ed280033b6c0ba8ed70682002470582a5031216b4000884511ae44f4003804d04fa004c2594007831216b4000884511ae3b6c0ba8ed70682002470582a5227a01f40f48ee30a3212bc009885504f5000603e81e902c23b6c0ba8ed7031216b41f280011dce172c03240018682002470582a50006149400081df1da6469c72c811f000e49a44444001800603a40048e0b00c20fcc0268ee32402000472c400380fa07a40088edf001e000c29c8ee703ca3b3c0b1800f00223b7c00185391dce079476784bd007d000e0088edf0012382c0018ed700163b3c0f4806f26e23b640318845227a498a005c071001a3b8c01e80111dbe01bc00580031dae0d040048e0b054a01f40f4816907ca018c422913d225209ec1408ed9000a1aac04694f123ea039c7708edd06ae044c775406380e2003477180111dbe0024705800b00063b5c15280630ea901c60088edf0012382c03885cf2b1d01c60048e0b0016000c76b82a5001a3b8c0f480111dbe01bc9b88ed900e21aac41e913d108a018c76e800f1d9e07840f28ed11dce022c2e380e72b4605e2038c00f001a3b8c0088edf0012382c00580031dae00fc76781e51dce4214183403f801a3b8c01e80111dbe000c76b800b296e002470585cf0bb23b947738661264e216c77088fb0a9220949be400f807a004476f806f0016000c76b83410012382c15294b703d201c476c800f1dba00fc03a8858801f01c476c803d00223b7c037800b00063b5c1a080091c1652dc03081e908f6003c46d8075810e3b842999370801f01c476c80111dbe01bc0f4937111060034771803d00223b7c0048e0b0016000c76b82a5296e14ec2998eeb1dc21e14043800f09861aac438400f8012382c030800b296e00f40018ed70682004476f85331dc2021c42b8867054a14e4773939b113e0034771853b1dd61e141bd846301ca01c476c81e900ea206c22f92ef07ca103420f827b1da2003c0c940758b5a002c0018ed7068252dc0048e0b00c200f40088edf0a663b84043885f118a246c152800d1dc614ec775878522b60c2429c8ee701ca01c476c863d0ea63b9438085c30b9a54f2038c00d1dc600f40088edf0016000c76b83410012382c15294b700c207a40428fbd11b61aac42480631dba11ec993925b09823b8477580e50e06449423182ee80c700fc72c400d801a004476f806f0a5a07a41ba93fb236500360088edf0a5a01bc0048e0b0016000c76b82a503d201d49b88ed9001a239c4418063225100360088edf0a5a01ec35584c108de54940068ee11dd607a4037807526e23b6438180711dd200f426684e50ac6482c3cd80831dce077c8448ed28107176433b8e6480f700347708eeb00223b7c29681e900de4dc476c870300063b5c01e800b0682002470582a5107a220444488e5118a1d443bf856309ca133a03ac00b00063b5c1a094b7001a3b8404380091c1600f40088edf0a5a0a9407940719dd6004476f852d007a002c0018ed70012382c15281e905d50196772800912fd00360088edf0a5a01bc0048e0b0016000c76b82a503d24dc476c93270d56003441e8edd227a00fc4228996807b0024705803d26f600f4767851500223b7c03780091c1607a48e78eeb00ca3b9c28d85211dc63b848a2932702e21d8c8e48ed280cb473c775803d1d9e03140088edf001652dc00485c7018e11e49c5403d80223b7c03780091c16002c0018ed7054a01f40f4816102c60f942ea85d91dce146c29485211dc63bac77083750bb6120c8a283571db244a489e8845132e4a8c01b8edd1b8a2a94843401180fa07a400880c50079018e1f2807d03d2055caca401180223b8c0048e0b001652dc0018ed706820a940269478807b4e64919803c809b1adc026403da73201ac031851f007a3b82031c0111dc6002c0018ed70682002470582a5296e0fcc207804d8d62) (ReplayFast.packedGroup 6 0x1f243e881e086cf0d9c3a3878a8bb71884a1745d98e6e49ca2ead07d00ed174e5e387768ba30e5c98d45cd8e6a43ca2dac737136916ce32b925c861b1cdc1c9830d258514be84a852f019e19722d8c1ed0169162e10685f30cd115c614682428ad31f649de454d8bf6169a2a5c17f21e9150e31393448a7714f43bc452b8fb24f3a294c6272789148e31193928a3f1a346ed450d885e25f227bd4b10d0913ce21a897c83cf079c4db44e98c4a2a5a267c57914f6480a266cff30ac61a02265c49f094a015485144c78d4a22bc13c412587820494a4244bd8d261d2435e44b78cb212dc0f88614896b039c32b876f096a12de40b939e896b1854308927d0f9e10f422693510e5912ce9bb84b18cae4942255d32109be039c253c655227d0c8e21a809520e20c8a0abc36b02ad12863fb953f07e911e63eb87d91a9111d63f7857f0fa9103626c94990b0e052402c805113cd0f663468f4312761aea19fc94f0f110afe6c386e11a8d055633f9170822b0afc7778ef2802b00545e7815507f62eea00ac155177604ac08a833f17e62a14374840d17ba00545f883150dee2d045f58bed049e4d0c49988b308ea09e61d7842507b100568848bbb002a17dc2fd859b17d2278c5ec842517ce18cc3f08279218d00565dd812b002a109423ac43717b100564058be5221217ac3748279277a15ac3e089e3002910360aa840517750fce0cd89ae867f05545dd840508862f7208ac3f302aa2eec08a840517b904565f8868b150a1ba40438015880e2f645a0828f17da10941d7880f17d60f9413c89d313ae110c5f987df0e8a37e48ab8989131626341298249125623044b3893908b61a8c908841508ea1af43c5833f022a00548978fd487e70c545a08155080e2eea0aad18702a90ece1fa834b86b2013a0aac155179e0fcc37e8b9682ab10345f8834b17ca0ecc5ee9187074e0f745e785eb077a0fcca048be90fde200ca5f815506be11b48a4847385ae112e1ac8296881f07c422f440d8696461c1d390b507ba0eac2f58be717b2203c5e78be50ada04ac5fe81590fd209e445a890d10720fa42de84010d662d04a5f8bec869709e44ec89d5028a050c55b8ab9102e0ecc5ee9187074e42d41ee85eb0bf62f647558be9101e10a4102840d17e24414796862f06961354971440d979e52f41f9c40116810ece8c383b2874f32541ee43778bf6202213cc7d717d50636111886082ab1ba414c86fb13aa27645f68beb074e2f741f98bf302aa07ec1028ab708da0e5c9bb8bc71b9105564eb83f317e61a343ec843d08862f645e787e7081a19a4337862f0a86151c969873d0f16256c4ae892b261e0ddc431893912e2125424885710b161af41158279245205540c6440d9246116c3c5873d29850fce3a283ef8f1625641e7d06b1bf10ece1ff8bce874f08341cf808717b10e7e3ec837d901e23321bdc3fd179d0de6398907a86ef203c1d8896686b7194c2bf92f886a7202c610434b8a8a2f8a19ec251125622ac3e186a4864b1f6c2f98135064a1f6c58c43258f8a4ef2186c26904da1cdc8be41d9a3aa48520c9c1d9032501ee1ae81f9105618840e9807b064d0c1e2c984931a850c061d98d4e80f70cf418081f9105618840e9832503ae04640c7808b0a7a1cf431784370c16183403d8f81061a20643fd9503060e1f541d583ed07860ee447a846d072e041c08793db0d122a14363834b06a609a409582c306f20d6c5b28b51175a0a841bb435b86b6101c5e5435b98ba092c21883d9115241ac8b18823082a1f8467743538dd20d7c21b835b06a50dde128817086b7257c410407b83f220ac31081d3064a075c19e8301011614f432087fd06b623d4909928f25ce0fb41f594b50dc601ec97d804b00e10d6e31090e10ffa07e4415862103a60c940eb8119086e1904306860b067a0c040c7808b0a7a1cf431792132a5e4a3c36386c523a20eac1f683c30bca0d2c37494f3262a279c2af8111072e4f6c1ad837686f3325c2038bb286ef2e341bac40718b90d6e1a988210ad250821a9d42112b623046738415141a109c5e6434b82821684562433d8c42074c192833d019a18844158819061a3f94a5f8733249211b219ec06f00da188441581f906ba14f4186846d05de485c3fd832783361182192c35d03f220ac31081d303361172186c82b0a7a484c994923c860f300c947804b0f261e5408843019ed64292177c79510310bb61c787a485d71364a4c42db8fe6193c3b8882c85b30b6455a842315650b66216842715c90b3e03790e8859b1f6494e42c99d6213a475742c59dee3f2a161c0591ffa129215fc0911dde3ebc18c8fbe857b10242008c9c857300740178148856f034461241719cea402c0b88fb28567315c158cc4f09263142150c2a1170d0ab609f813918050a9e02c9226854b0c641879020854352945c0428f8df62a12143cad5026604c4637428381fe02c20c3c4d9030e43449f787d100aa489a140d0071e2a0c4c808427f99ba0834669427d8a42132a13dce590a324122133c1d300a2074212bc05700a6075211dc2e5177908e608e9012845b1c24461841284531cdc55c41e981fe014405641e1a4d6130a0edd065117e11a20ecc2ab1d1d064e74782a9053a39f20c4c647227d061e3988e56830700cc17f830506ae520a0bcc4d9249905d637b876082d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52fc861882b01d61a1202fc023004a0f8c01383a70bf625ec1ee87cd100624643ce86ff128242d42f5812b2812292450a8a4313aa203c2b684270ad1008e0139409004e008c00b805f00d217ec33a814d147901a6013891b00d601a40118017001e257c038405f804e017c00b8023123603342948147130903363f8802500da01a43ff82dd1365017e40280270bf61f745244027804e00941ee805f0c5e42d44b283a707c617f40a18484804f017c31780dd127e4102012c025004e017c317802500de01ac52487ef0afe17a2013d409149100960138025019a036c035806912fe01c400781430442188c40c88050f964cd43f69099048a38945378a531356299a4bfc91b004a16b42fd8a4d00be25fc21e92d092ff00942fd805f0c5e009c242862b127a20647ed90d8890b017c31780db004625fa013c0250b5a246c011801701ba121440289c30f96086c0a38e22804b009c122891b0046005c3ee89f11302290c503856d02b2261c51e83db029227043138a5f21da00945378a592672299c8ab8a52930f290c48d806b0046005c10d8149133643e40998a151bae10a429549818b5a17f484c944e8fbb005c011814d0b5a037448d806d00d6290c4fa8a3d0ada101c10d83fb1372266c50394bf08661fc4221843707ea29645298a6f24760eac3ef9418804f009c2f58eba804f246c4c385eb0046270c10d8017100a1f341ef81490c46206440487cb266a123c3f687dd0dd2009c2518fb923a6148c31789c5215a2624495898114a527162f5909914dd261e48d85eb1386086c4c349c3923620143e688092212270489189b29383246c1ef846d05a2009440b8623123126c60bb8fac935f394c0c28fa8935b4d3c0eb49aba2ae29621a4c17702e639aa04ec3490139265e322882c932311c424b498780d601a40118017028e003a4c2c06b00d2003a4c1c73120d92606a1e8a0f152525fe0d089b692f7246c011801710fe05224a6c94d07c125a60a192dd0fa6169a012c91b002e00944b4881892df0ad4154901c92d311b4196826a92cb01bc0358fc892c307249674941923601b4034838b1281257e10d814692bb1bb450749518bde2a1a4a7c61d261925363e985a891531e2c39f87431151250612f82d6927f01bc036806b0bc24c1a49ec143254a54a2493c7d91e39246e515891b13e2523248dca0707fe28aa242c5fb090a037248cc023002e32e40a448fd854639ca47dcf9f1c8e05cc72f48f98c364ca247bc73f0f1123ae34686eb0d450bf63e9851905fa1082472c7d71e95238e55f8bc5086a2b4a2f3c5e70e4d238602d928091bf40e41548e9c91bb109c2148ab691b7488c5f548d98e4a1cac1ab951491a70d543ab48cf81ca22fa466c4272161232e66b854519c916ae31585aa835b486c983400380060cca0d4cb331785069678981a9035a069478248c5820a11b2461c89d0639230604a8000917f20b423048b39fc60d1c7e0445d81aa288c22e47078e821c1a457d0690b5122a623888a89157345c99f48a980ce149c8a9478d8faa14662c3858500690b1677b82c51df613b47ee45178a32147428b90588a9f14743c2854e8d134bf4a5346818a8a1e3c3c686e90e7a3e8c96985eb0c5e15920f6c68903da1a02341c6830b5e1a02452c60d1059227e03187331a2a4bf2449c55d0f4d224664584051a55223e6878b13040e3592444c2f92359221e12f83e28e431c84956927e883b07c420e957281d71e8408792490a62037a04ec0eb013922168688c1325f1220e43684c1264e1ca440b929690fb10945594879849a093c5e648718f961f2430988170e4d21a6432886890db1a6c270872c90d7137c43148699f063e2c3c28f8890cf1f3c38b861690cb440c00048638c36190c30a485d83ea058242dc10f0acd21669c6846c90af4bb4546456f892615bca024855885e26b2284c50f1eb21422427c54126e91a7617b869d265d21363f2941884871a7412148498fae4b82423c4c10bd121160488332906f1da4950451181221442418c1eb23f1209656d8b27026231d2094c15d0251208e61e8af1026e33b2076c25904c200d204dc0ed01352086ab990e703411f1e2f98d388ecb1e043b247c38aae1eaa3dcc20d04062ba22f1c57f0ca652ac3fa92930bc51e1e3c987868f5f194ca6a87f503e247e23d1c2cb15120cca3cbcaf3041a2c2a3cac74d09991e4ea2a86108f0f15fca5590db03e255ca3c1c76328711e06204840516c11d96622840716f11d8e2e5929326651d863ad94c28eaf1f343e995048eab30ec212843315dd0486090816483e707cc30b44bd8fbe12f22eac3790ba90f6637583d885db1bf4176423d891608f23a9c7e117fd1d4626a95608e9f03bca87474d8c3641da3a3c72f293518e601786388a9b188c2a647218a3248d238fc73921e50ca61948c168e2b18a45fb470b8c36557a382c82b2a5d1bd639a92648de30e4ca7046e380721eba370c34f226d1b6e29b8a108db31cbc4fe46d78e6e4b0a36ac62528ad1b4e30e92e283d3071c0f446d18fea5532365c72f2a4d06be21a81ae8d7300b482146a18fb21f1a343c57f264119de1e290548ccb1cbc7b24311901a0c42330c80b151d18f62168acc8c771fb478446398036460a2acc80d0ab118de39792da8beb0f0c58f40bb8e0202ea2f2c057220117863e594b283c3) (ReplayFast.packedGroup 6 0x38121a2c0170966202c58a8d43101a35e453982eb078e4bf45f980b3012a374a0ecc0171c06203440584b31af201843978a7114e629b417586cb0c3237f40cf819d083e14840ec87291bee007ca69925b01d237ec23b84d111ce23a48a891ff0b5a16dc31a8ddf10be05941f883451be911fe406880b096635e4994806085e312cc405880d1af201840c3c72f136902d626590d080c3202c259880d1af20bac17881870af2018438d841f29bd018640584b3030e18742bc82f103f201846b38d7b101a35e453982eb1a86157c2a280b515864c4c2d28d950c2e04ac02c848f162a063c0cf87b909ea190205ac80b0966359c4068d7905d617dc32e84df1b2a2c5405a82051be1061e17881f900c2203440584b31af20bac23f861f09b21cc438d841f0c2e47148e187cb0a7a061a38dc73109b20134394869524250bc640584b300c2359c6bd880d1af20bac27b8d430abe1514704871b0c3a26dc36982f1033a2b0c259880b0bee357485481631c0e16dc6f1471b80c20bac40584b3101a35e427b847e8c83018c5f944f7a5f240d424cc7cf123511fe259880b1ade35446b38d7b1a86157c24f849880c3203440584b31af229cc175861b09ee19042bc85fb2656169402c806108fa365430b841d083e11fc43687ed2425190640584b309ee190465d84b3101635443208d5d0c5e20346bc87bd0f66125c6a18d6f093e124c9468e01120219d44868b371bdd13de40584b30c3620346bc84f70af217ec3ca44f78966202c6a882eb101a35e438d8b150c36206424b87331a8635bc24f8bf3092602546e9828309ed24fe122812b261512662a284989237187c26c804d2a26185203ecc57056601f248cc0170a32525c01a4795a5f21e52456c61b0c8a1f3c3e486110e3a265a38dc9a1136a1c6c45649158fd615e496989b70da61c7420e87d480fb3154627807d18b9018600b84a329be067c03048278f721f52408c7eb0c3a17ec35a47b9802e475235ac0170c8a4fb4341899689670bac226880d0f7212cc1ff8cac89671ad43ad87b909660bac2268915104e426440185eb0dd20ffc408407d8a8a01f244bc0171851204624b873d195e328440887330e2632a45e786d318d2328c18f895a902326d440c8add0c36329c2a28127040e34723dcc4b305d6113435a8915104e12cc64e87b90fbb0fec61f47b9802e12cc175880d1a1a28bc1dd83dd07be015c15e8b7304b6162428c878d033e1c7430c46b589661ad44068d0d0f761fac9dd92d32132200ca618d070c5e17ac3748d05092e340468487b91572340ca028ff525191ee64068d0d05d6204439787331a1e2f742b2891f2772091412890b5187d1ed62498d028d6b0bac22693bb29860ffc35a840518451ad64068cad141642643f584b305d60eec1ee83df00ae17f415e813d16d2162600b825b166a1a6c3c6450f89be12d2259c43d05d7005c40782eb19a648ec2c48cdd0a1e07ec9ba880d19c6285c3f593ad0965162600b880f05d6334c4068ce3247616242218c990e5e1d6c50b87eb1afa05d496984b116d63384222844704ea0a5487187a71be646bc15d8dca8b13203c4068ce3092e1622335c8b1024d162691d858910523a9440782eb19a648ec2218c990b1218bc3298cdb19ae33943de8a830ac9162640788cb0cbe157c91d880f101a338ca9b87eb05d6334c2218c99088e143c1028ae70c4233240b08de32872056466d450f802e48ec40782eb19a620346718a170fd612c42878ce50b124b4c9bb84470e7a19ac66e87b519ae157c46586b5020a200c6e686e9284e258c09347b58c3e136439892f90c2a41ec2c381a08d6b203c2af88cb1be119ae00b880f05d6334c91d85890886326450b880d19c61fac25893770a1e1b5430d84cd043a17e466d94d702b237722c4c80f2476194c66d864519ba18bc28782eb19a6203467187bd0886162464c873111962a0c3354589a476194c3228819213218742fe450f802e203c91d82eb19a6203467187eb0962285c2218d7d0eb61cbc0ba8c9916d64b4c670844526ee09d414a839d1bd24a9c3d342eb901e1014619923b0fd60ffc2048c9916d6200c97483150dd22f6467282eb19b2143c66e93bb28121cf466d8c69018a256c0bf88968a1f203c1758cd9080a30cc2048b6b07fe32649748bd9247642642f583150fd6200c4068ce30cbe143c35a85fd09b23722175c80f080a30cc2048b6b07fe32649748bd9062a33941b7923b0fd6200c37490990bd6118c4068ce30c3a15e4a6685fb0f72088c66e8ded0f6a0b4446582eb25fd143e4078ae70dd22034671923b19be162435a861f0e62143a2c4c75b0dfa1bdc9698b6b19c218bc7f88c7126e5143e4078ae7040e16244068ce319ca1ad426c87510f6a1504868850f00aa12923dac66f12c6419a35ac80f19be197c2c48cd71196157c24f8499892637fa24bc61f23a5121683e8bd885eb1fac89f91f88593005c45692f705ea1462113c735044d04be30d861f1a71037624d911681b708cc3da4043855e010a066c499092e25c49a0812f04a901be23586b480db16dc390406b802e04fc78b40698df60a8202fc11702c5009e8168162804b1a54399872d017e430a011c2c91c35005e00b806d00de036c48d8025004e008c4f883e3074e0f7485a85fb0f9a1f4491c897b1006189c10d934b00be)) (q (ReplayFast.packedGroup 6 0x24bc458854b9b1e283c42f4521880a314223bc01701c6542ca28406993720c7c23c806100d218bc322865308ee20fc48f85211a6a351c1e485648a43018423c80690c8a26e418f865308ee25f448285211a02341c545928d1a09148618f89b900d21914329862f08f20f24030847712fa241441f891f0a42162c69c4521a51a15946a944778846340c6808d07151603de45889b280d326e418f847900c24b4c39e854b109a20fc4ad80691a6a19ac6a34069879201a203ec2fb1ffe358a034c479063e26e42a5806125a61cf4426897722c625f4482892d107e256c48f80691a0228a468384930d02049c2b289e917c216544a980f70dde077c3e294350a4253fc2094069863e26e4969873d08f2152c426806105fa01a423b8d3717c615fc23c831f08ee34e4969873d11e618845828207073e297c1b98b7f0df634f420283ff00fa4ba465048f38c22206426487331ece34fa23bc06112fa24b42498be10f8222c4a02406980c20bf44be8905251a2f8c030897d120a2a1c946856d107e256c52f86e90f160dcc5bf806908ee34f48118c4e909b108c1a284291a0634046838af30926188440c87331a1a1a3c45886a3283e049a2a5d2d30e7a018430d84cd0bd617e44e0854b1a0635144bb9163107e256c1ff8ca3109a0eac1d78c5114be1ba44798c6917c923ce40c93b30e66461c5c08d4d048a23ca426c9c50c36018420a818f29ba18542c28bc709c654dc4268d4a8a97018441f89771192458c4e293bd17c2124c6808d371386152c5f149c58ad61f14a2694dc938701844be89050ada4a349de8135189e11dc3f382bd16fd270621183451032340c6808d050e66124c2b68d0d1162269a4dcc31f08f201846a48d6d1a763424211883f123e26e431786450ca6357c6aa85ed0ac926e60308d3b084635b44be8905107e256c969873d137219ac6af49b98846018426685f91aaa15b454d8c570fce26ae1ff8ca8926b191430f84d9115a18549a8804c8f231c7c5f445b78c3e43443bb84d30e96142c0df927c8a3f13247b344cd8c36191435a84cd08cf1f2c3a6431f88ce173423387eb063e35f45b585b319b2337c24f8cd709261e44619824f116216dc66e84930fd635f45b586a9125224c449a890917a6336c32984430a3e32623c8c0170fd635f45b58a1714be110c9bb86f71932111c1ce8ce104ea23d4aa2903b290e0aec741431f99be119c23c831f0b9a335a18fccd911620f24669831f126e16dc66e849312962dac4d592d30a3e1d6c64c8ce3150a3ffc3c889b527cd26ae18f891f0c5e194c9b98cdb15ce15b43108d8f2652338a28fd2d3288a1cf428f8ce08b6f1fac30d93bb0d6a1d6c2f585f919c6336c2b688b11b1d119e66f8ce508ce285c66c89ab19ae1b543f5941d21e61c7c398909917b2338c2db83108dab005c30f864523e21b5422393770aa22f1c4318a1b24f926ae3f5941d1356337475289b389264c3c48f895b0aca34cc09349ab89261fac50b86450c3625ec35a8cdb0bd615b45438907125e23ac67094bf2a6e2dac67184858dde363a233ccdf19ca336423c848508cd266e66885b78e7a530c2fe448580c2334c242899b19ba20fc48f871f11622f64668873d0b6e4b4a4cdc01719a6121430f87eb142e018432293bb0d6a47c439e85eb0bf2336c2b6852b15ce41f45ec899b08aa15449ba945103f60b6c06286eb19c1266e66983ff1931119e6728cd319be336466b899b19ba22c41e48493261e247c4ad868108ce27a24cdc01719ae124c6728cd30fd6285c03086450c364eec35a91f10bd617e466d856d251a2f84483902527ce10b4497881917b223ac3998ce119c61dc49c09451048a542c8c391f8930b261462a498786d20e7a418c7eb106213a24c2c403170926061ff8c2292ff1f441de90d50db125ee00b85f924d9259621384251775258e212907492bf0ffc65149419a1e23a62028c5c9187366468448998d424f8242fcd772a6e35ca42cc423068a10a483e8af288ef097c23b47e7a212363487b4485a7ce10b424247b3925a1f043524795884e10a45f2907d160d1c6e39c80a906710d9e22d94070f1509564b5845b06ce3344a56906104a91b2e7f8824d06d21a8646189328ce31bb47ff46418d1a0ec43f386a1075a44c2307c3b108863282303c017088e4ddc9ed931a8b6f18bc2c545a5991e351a27ac25f07160f8c17084d1a29211b2265c01728860b6c39e835d1ff25142259cca107f6313a23fcff117c511de1f183a7025617ac2b443c784a204d42634345884e108c5ee4307802e4ddc1cb885885fb0dbc41f895b11621e2a178c6832321076621188e480c3202c259880d1af2076403082eb8c3a4ca20ecc4b3101620346bc806103b2187c99441d9802e12cc4058d511ade350c249849f00c220346bc8a7305d607643e9857f1aba0bc497e8bf308fe186c31082fd0842359c58a82e317a602544838dd31132014487c8a7718bd0bc63e7860f083e48520ecc4b3101635446b78d4300c220346bc87bd0f760bc458a81d90ce21ba4a028931121204cc18341d985e2127c259880b1aa235bc6a18493101a35e4175847f0c36359c0ec84e10c0e0d1400e83c70fa21c8c21043c780c2203440584b31af20bac4f183c7199e1fb490343c7901612cc65880611aea4c9c2258dfb1bea09d43588b8f0dfa) (q (ReplayFast.packedGroup 6 0x5c32293ed143615742aa93768427108c2148af283b7005c07280d301c6143a0eccd3d1ac22f4c6ab41ad9942329c5e98ca483231fd43c185e2819b005c3fb84550ecd0316030897d17c20b34496856d286a094462940698eb6265c45687cb0fee1b649a894dc809b0c7c034861f009a353c6a48795018a426c0648be5019a06446a6855914be352c37494bf1b7a3642066c379019903160268d4f1a9201a418f879508f2018468180c5035a25f452f892d0dd206446a6943d1b22011c0ec871f17c9076679482e514662a420c8cd4f0c3e018426c8731106e352c472848f21a20764a75865724fa1d2a062c04d1a9e340c034831f0f2a4eec39e8191160e080c1008d4d0e3e2f941b780c505ca076ca678ca284031914456891a83231fac32280690c3e1ad42fc93bb0e7a47c40268d031a920c7c3ca8a4720fa2f941008d4d0d1e0b941ff822d19460ebc542819118a1080600b8645126a1dbc22a8218809b01a402680c9092e03320ecc73109b2187c56b90d0835f2adc5dd8f0f17cd033684c8a5f088a110c2fe861f0fd615fc329945b298652ac3bb86c7299503269f686d4809b01a4272831f08f2018442c80c9042601345348a651a1e35944478b130e3e2fc4aad8977102a232484c916310ea17ac796839f220a0db41b0851b232a078c0d78416809b0324034831f10b211e4030909914be1ba40668d09102a25ac44e892f0e3e2f740268b730df6342c2ac8d0d06b617f2026c24d181e364435282e31a1a1a2c02640cd94be1ba484c85eb0192084c034831f10b211e403082e9107e25b4487895b1212132c066836f1e5233441cf85410a8e1cf410386630402530c584899d150e123c8688b11244622a42dc40cd88f201a418f88590192084c84c8a5f0dd20ba426585eb078e018455b82071bca44141cf85410c5e1e141b992d323e22d0437d8bed03b2123c248849521a203343bb945b17cd132e030899b17d10f1e6af8b0d17d6081c1b7839e85d31c7c034421380d203240d6d09914be17f42bf865306b6516ca6182f523e21ddc36386bf035904be34687e5183d0336247847900c225b4484896b125e25dc4a1883f12b61ba427293d519a21e2c2a08be913ae274c1b990d116822fbc37d8af529ca2fb417488e710f623540668834819301a418f88590c3e1fac32293bb0d6a1cf42fc80c9025e343c6ad82131626080c09993dd120e242c4a48875036a063c30a84c909b231246bb42138fd601a430f86b51a1e297c32285f923e24eec0c888e8825f0c7c03480c90fd6187c35a85f90bd6216423c8061025e084c584852b12ee458c4e242138e3e084a153c4051595084e00b856d0c8a187c9dd873d23e24fb442c82a715e62f7409993dd120e242c4a48875042611542a8937503f606d40c78615099213646248d0c842724d464e8d0d0762084a153c7eb0c3e1ad42f593bb0e7a01849de82fd02662ada097c31f00d2032452f86e90fd6191430f86b50bf24eec39e91f110b211e483e8191054e04bc1b2c40518a504be2b6812e854f2f741b28c3f0d1a0f1a0c8c0170c8a33249f6861f20f6064400b864527da115487b83b90aa20a9c25093750d9216da097c7eb0c8a187c35a85eb277647c442c8061025d0d965ee8c3f1a160ebca9b8d0d04271a3c172822c832347e407181f128a213e430a412f8e7a4fb4322883f27aa2f844ad8541091e132c9ba82130b6d032600b87eb0c8a187c35a85f90bd64eec39e91f127da21640308d6d1a1235542b6852b161a41f45f58a5f0dd203140fd93750aa20ffc22a8ca880d3133409780c91a9e13346a38d35191e01a418f847900c24b4c39e909914be1ba49ea8429160e13bc2fe40c9899a0324097c6531d2d0326266806908c60c7c23c881b00c24b4c39e85250bba16b42bf84ef0cd6152c582812f147628fc6a087c70c1e10a4102813327fa25b44be883f12ee4ef4a44851b10e624b44ad91630f82151c0da8413031e064452f86190c7e1ba426489170f161a947b380c906ca46922a5c0690bba13bc29284cd0926426452f85eb0dd216f44d98b13026615bc2ca87c1120e24bc2a545bd961604cc2b7868f0d1a16f2335c57f0f0e4b4a277c57f088e110c96987eb0c4233242778dc88bbb133474b45bd9ac254dc6b1452580d2111c22192d3099a1fac18f84791ada34ec6af85451d2e17cca44857f161a33343108cc909df20640b0871323da17a2266c069063e11e432293ed0c364eec2218447099a328c2c5840117020c1c5e39382899b191422384cd0bd6110c9f6861b12f64eec03085dd09de34dc3078ca10ada05643f4858b160a10a44ed813327ba240445a9163121a20e41f484130b7a1a343488401107a149489544ef8c8a111c9f6861b12f64eec2778a5f0b161ba458481330ade1a3c3468d592a6e355a277c4930c8a111c9f6861b27764a3448388f109de18542c5927c89df005c9f684c9178e13bc9c6884e8bbb01846aa8ca902b215b41d887e90b162c34099858f120222d4486883907d216f420086b3170e52fc6b4458b802e286c2ee887e80d30c7c23c8061137201a46a78d410602343c211858b1aca25f4496890517a6356c33585f3080a4f945f08c5d02564db4a1a466b8ca6530c2bf87eb23f207c40fa86190bd2560452f458b9a82191426685eb0bf2356c2b6928d120e) (ReplayFast.packedGroup 6 0x4cc9ee8364841301845848a9b159505e6215842f159504b603482c9009a11e451181790c4a426c8368731043204b40fec0170c9617e4178412d80c225b448487eb023e124424a8061107e23244b6890903fa22c409641fd840604cc87a93dd17cd04b6030883f119225b4484899d13322adc5888b091e5243d46688d9127ba14740fe82090e86091c096913882f301a423c831f160a05e4099890527ba502469b431f80d2013416487eb08f20184249831f03b60d6a18fc0690592124c02687eb08f2018418f850d120a047a18fc04d07764ecc55186ef063e17e484c431f89262c24ab8856d12a2363c4838b11125e227c345940485932c341648c57009a0fdc18f42c9809a080c1dd842f00c23c6446490f505910d6e4b68909023d0c6e2028c4e80d301340348f0085930c6c5f54069809a01a4063c44d07fe32ba034c069009a0d6c23c80c700c225b44848627019a50246178645002e4b4c22686830bd612cc249928d10260d82063c069009a189c0668cb9018e1cec026844f144611e432282c886c3254465242c9802e0184969873d0ede22c49eb9450818f191402680c714460b22034c04d085610b41b08a6b18ba01a45f84361809a189c0668361038a53e432289a1178e32121b0c04d089a01342168087009a50241dd862706b60334a7c93b307fe32946508cad16d215b42f7848486b70134190c3ff063f1134654431ba76636b2179cde727c108f63c284688433426c0ed41f7982201320edcf4d15e610d45ee417980c234042868b04819b426c1bc809280fb10ac4e54069818e1914164404d809a0334034807d002e1fac2d9857f0ca64f243b09377288a110c06782f50322186430f91ed09c617a4018816080fb05e403e41878bfa442203ec0cd009a01a474b93ed27761d6c03e41798c363a5a03ec7eb0b66191436a944505ea05e2034c01700d2340c6a48a47063e0334109804d08f2018403e881702ea252c6a58b810dda25f4496840326860ff46288245230e328a03ec069019a352418f8213009a11e4030894b1702297c4be86f7125a352c7f8835a80d3033402687eb0b6601a430f807d0afe194c3b094c3288a0bd430c823d23da138c23a85e900620fb442e407d80d2187c24f8187063e0334109804d08f2252c87781db06d211e418f804d019a084c0c380690c36187c24f894b21de076c03e856d0bda0d842f6856d019a11e4030813712da2f84484849308060ff462787e71941076e00b861f0c36205c10987eb0b6601843ad924b13de4b4c374862f0cb217fc301860104324934392950d26e21a2c1ca87a70a8245c408181db1a0a25e458441db8bda0bcc6808af309263c2c2b74069819a01340ed8187063e0334109804d08f201a40fb894b00fa0c6ca9c83211a0a35645c18d570d961c7c5f343218bda15b439a821306c634345b98d0b0d1e1bb44d3848f0e3e2f74172824d1fe224a44998943113a1c3419084c90a210d8e030897d125a04dc1b68363161e3edc103898717d90d8e030897712864b1c34784030bda15b49de812b17c21254248896d124a1f9437690791b220eac12283e1076a0edc2f68061159627cc1038de526e60e7c28d863506c60dc489c436d9ae23edc7f88bee826f01842f6856d277a04ac5c58b8915461a3c3f2813720f2297c5ac83ab0dd20f841228d90863711e418f804d019a084c0c3806903ee01f44a590ef06360da669b8d591706355c249867086c334046868b731a160c763768d8e863717b42b6847900c225f45f0892d09260a8469e8ff11f6e2f8a03ec0171296341c5288d6300fa1cd40ba8d61170a1b2c3c8407d9aa615b403e41f7802e1fac2d9864523e2511417a94dd02f216142c387350aae13a4418899303d60c5495985130bc207dc25242f583e206842c3882082f31914a6e8c830c2901a600b8187063e033402684790e5e492c4f7806902f205d437486fd0432084c23c80611f6e12d2179c5ed0ada01846f28be109262c1210cc0611aa634e417d8d610ada283c3208931194e242488485eb251906b652f86fd1b59061e0268d0907fe0bca066c04d063e11e40668d49030e18847db8be506c201846818977102a458c44e93291a9a0b948328ca3062a2e0412683690639033602680cd030f21bc10c8e970ca613ba066c04d0c420c7c23c83c706da21bc06681870c423edc3f581ad0afe194ca618dc9288a0bd4a2a921b287106b61a2841700c225f44bb890522c60eb40d68d371ab20c6c62941ad97a6340469f8c4f03560fdc3748a8503590eb64a584b71a0a34dc6ac83ad170512de2b68bd30fce340469f8fd103590db600b8479063e01340668621078e061c7db834500c21cbc92589ef0ec20db40ba86e90dfa12d620b845592fa24b448281d91fe20a84507441780c22f8c4178be6830f18847db8d0717d2061c6b1841712962e1220bc01714a21b2c1d68d611a721cd40ba43ad849a0da4350938080fb0bec0308be1075a01f21e3cfb7068a01846848beb265235ac172897722c64194179cca9062a36b2066c0170c421fac2d9864527da01a43b391f1019a07c40c49451106218542c28f3c83b7194ca22819082f3005c39a875b249613640bc81db06da12dc179839521e212d21b6c7350eb613640bc835504810d86213835b90321cdc5f242e9a96202c408087a68433)))) (q (q (ReplayFast.packedGroup 6 0xffc65341d9823e41f439981d90846343c6808d071a1a1594638943c83b333946718cd719ba09fca1e8c7113d103163f580c523f107564d58d08835f050c31585fb0a9a25a42d5857b00b6128c28085070a46182c0ea41ad97da094462c4175841a456209bcac30da504b60fa85e8823f0d14669842d17b103de06a80e101c607c40f5847708d21414a9a40c583e22cc200bc9cf028618ac83e826504ba36ec00b40bb828618ac2d489cf0e2a12741b183de809b038c3bb4049809a10f4024409385720f82043c6d107190126024808680d30404058404987920124034804d012630fc4a58b73089a0fe464e409380d21734026806901260124684894b16e611fc23c80611a02124c05d81db17ba16344be82cd049a24b4a1a40bb8092340402680691a12252c5b98a2f0e6e11540ba8d0501ee342c2b6831d1a1901261e48049023e01a402680bb0ca6187c3b0857f2a9d02ee0268069012601242ea811f089e11e44a587810c3e3edc22887eb0b66187c0bc873500c225f440a8905113a26140d780c5091e4d640ba80e70ab6434428985df026d0126049811f00d2013423c806103b207dc0bc80bb025a25f440a892d120a21d43b086530afe511422680490c32063c20e90db0592132c277837b0a1a06b431e8d3c85931b443f586fd1f464b2c243412d8da2113c03087370ec2194c9e4857f12fa012430c892d08a2107420f80e70592436c19b83350d16040c12287b10f5502eea258b0d1abe05e4026847900c21d846b586530afe02ec096861883b3024c08f806908f201844a584cd02f21e044be892d120a13bc286953903b11436376895d2686093c15944ef95460a84a168b58899b024c034804d08ff26d439785da823f01a42e6811e835b2c3c7f88ab6826f04dc5c1411f80d2252c02683bb08f2018408f81ad182211540ed897d125a194c2bf944521b61a2c2668493054211fc69e44cd859a24fc35344cb970a0bec4ae8d6088ab1b442288a2307761fac39b82c902ea194c3b0857f2986113486d90df28aa558c20f833504ba1a7c935807e823f024c3f58069009a11e403084cb08aa13344be892d120a200c85a811f0dd21bdc1228493268634f2266c94b1446076c217873701ee2c245828aa302ea2c442b6831d161d115624f804d08a2252c22685fd02ce3e8c40086e90b6a1334216847900c21152266cbe717c62f3c24981591f9d132e049806912962e1c6aa804d08a2113c22685fd02ce32a40ac88011ad20a548884017802e22ba25bc0170f1912d600b85188957005c4554495802e1792076c01701d9124600b84aa890b005c2d74475802e150a11cc017047111a600b9450882f005c60143c7802e301a156c017055905d600b8174876f005ca6943b5802e45121d6c0172921003600b800c873f005c87f4395802e4f6a1c6c01726ed0dc600b8c7c86db005c3434369802e4b221b2c017198d0d8e00b8eaa86c3005c2a8435b802e319218fc01711e90c6e00b8b3485e7005ca1b42f1802e1ae2164c01707290a9e00b92b2848f005c9584219802e28da0fec017214906d600b90e281cf005c0734035802e00d20d9c01720d104b60c7885681ef1d6c96682f90fa21f2492688a50841024ea048092819b2dcc1fc8c3e812701a409180cd009a01a46848cc501262bcc0998d050ada163c483892f1a02124c4a58b7312ba54e468540cd819a01a4026812d0c8a005c2ab87350fd655ec22780f725a504b606681b3009a01a4096831b092604cc04981790fd6018440285eb059906ce066804d00d2024c15340cd825a013403480932812048c4a595390366355c5848d3717061a343768133040610bc24986a3126221cc48480cc836754e4091894b036619142b6894b07764b4c226873d0eb606d45bf8d3d194234fc2f7868d0dda26f449b8dda836b10bc249813304062544483890b125e252443a81b5031e10841718d2d1ae225745c541b3960a2a8cab88b0f09264a347fa895c825b06b403440f789d211443ad92b30092428a049c627274e4ca404940cd8b2606d42b5818f29b901a603480879a060134226895e80d311e40348d091a1e021c68380cd15e6081409985f300c222c44d98d0101ee076c295896d27fa15ac439862f036a187c5fa40f78be622c44d9871f1a01033603480871a1e34240268d070baa34042f980f6810f01a4687804d010e30fc22680c787f63272043cd09145e0134458808715e604cc06384931a02189483681fd0e62341468693dd120e24bc17940c7818e241c4978de70d51031e579813327ba50246824087809a114468488b10c4e50240668d05198a127c680856d09264a346c789071a1a24bca7c844d11d61aa45ee8cc302ce342c1268fd30df62dca034c069010e031c0bc822302960a9c030847912da2494101813310aa063c09681b30be6443c295862f0ad60e320d9c40518a904b624f8f6d080a0aca043c069018e013423c80871ada2c4c6b2888f085e04cc2f9812d0be604cc21783bb0fd6018442b91050a56063c317856b08424b4c3ea871f036504b603083010599021e0268479025a0864030842f107e232410190f5010d08661dd93b3089a0af4104c3ff16d104b603480c7009a11e40308797025a076c8998ab6825b0eec9d984091545031e02680c700d211e4096940900c205e44b689090412) (q (ReplayFast.packedGroup 6 0x297c62a8b39040a4ff431781d4860f10f40e2423d87f630ca117c3fb18ad08ae10383e50092071400b843d2132297c88a85fb29ae08f40218307134607543178657105610a484c85eb00c208ac10293fc84570e3452f86e9213217ac6a981590fd20ec421487d700c221244bb881512d622dc487916310ea24bc1f485bb0b7e104c200822f0f8215cc5c286a52a3e08ac1cb8fc706162fa2183c043047a1f5c0e28a5f0dd2081c1f28049222a4264a6b85fb0bd610f43f58463002e018450b8cdd19b608140ac8447088a15e430e81d50c5e195c8879105071a247c490843501d224ac4888bd921ae1c7c95d83950f82157c46595050d4a3f0c7e082af1119010e11e87d7038a297c374820707ca012488a909929ae17ec2f5843d0fd6005c0308b0b16122b9c0ac83b1088e11142bc861d03aa18bc32b882b0086237455b941524462c1424b8b1080872c2c4cf84630e3e4aec1ca8b050abe2c44a82846d0a8a159445982a71f863bf448f804312564f8211ec049038a42642fd85eb222a297c21e8207002e01845868d5f19be3554102842903aa18bc8878419220907562bc87eb25a624544db81d505e9081e02481c5002e10f411e909914be17ac2fd8307088632646538205085232bc65387d700c245649fe8ca10af218bc24b820725a50c1e2218ca885fb04c42634255872e0e14073423d88862b72115c38b04be0f74443846d075604ac0fd841303760b8c42241c5a132005c02485eb038a08ac6848a2f1a1e2bcc3f585fb1a0e081412a843303b630fc1dd8a5f21f24ecc01f86ff0b3604f411e42558fae018488291590c5e3404969873d09ee1b4c28f8d0c8457071400b804900c208ac3eb87eb14be1ba412a842f12d6113413f892f077642d487c82450b3632cc352425587fe113456e423d882e1f52115c321038b17ac00b804900c2084c2fd8a5f038a34245798d070fae0814882862f25a615e448a8207936e0c740eac41d0d89071602485fb0bee005c10985eb00c207143eb81d5111e35941ff8409195e2e3414791050c5e09520eac049002e07543eb8a5f0dd21fac1098061060e081c6f29105107e18bc464895b25a608f417e878b06e60dbc115840516b20a3c12ac915063908ae1f286e900c21f5c41f895b0f160dcc4be892d126e01241e583b9043e1bfc9748be717da1a343f288e512e21af4023822b04a90dbe31791f9068b07c44db43078fae337410183ff080a10246538c55170a4ba41838be883ab1f5c5738b130f2e0ffc202840915ba2b2c55192e9060e2ada0e2ca5f009217ec2fb8017038a337c6b68b0d1abe075410384050812315c5c383b925d22fac1b783071bd60b4416592ff027a1282183c36f06f9092e2d4894d0afa15ec132825d00690646329819084274f9c1098cd2838b005c0e28048843f1b2435f9440838b17ec111407581a6038c10f4017802e10f403a9098835f092c1268c5680eb005c024862b035e17ec0e285a1060e0d140e9837b0c1a142c03a846c86f7012400b81c5028606bc1bc8443063a52fc162c1ff05890d1602481c50b36070c31581af103213f430b4307838a005c02481af0b42085c1089283228626dc84b89a30a162f1c1c641c5835e01243158819038a41340e8850709fa16a430586d2838b01240e280168593385c0bb8114858b2d64105c3fb16d106be84c8049002e082c0a182c524be050409d87eb0c5620642cd82c903a611b422281af0c1a20ac32b86070e765454173c7b90e5906be96981af0da60e44389873a8593012410582c50282005c3158b2f10310b1684c80170436157c0249115041650048a481e9042e050c2d089a3071a110c5e384b304770b140bb80238046387c27384ed1c39082e00b80490af207da0ffc4071e2107de31588192a5207140eb8055165d07163158aff042e06bc32b838c835f0e345e386d282eb110c525838c825f06bc5ac40c5884a10c45ec40bb85b60c1a00bc0490176005c2268c9d17621f7200bc0490176005c2268caf07ee2ec462e4017809202ec0ec85d5222a005c062812f038a1f5c0ba412f81762ec402440c5809202ec5d88d98802f012405d87eb002e10142268980802f0eec0a18017261502ee05d90250fd6012403080c50fae07640fb8cd3145e343c61f8d07075e07fc5ee825107f6101c84c8a5f222a32745b986e91a0a0a3c685868d12e204bc26389290ad605fc4a1823b0bd645646868d01204e0dea0ffc0c503ee343c0ec8d07017630fc5148a2d19a61f5c812804900c20c2483e92730e6644546808d0d1a0a327c2f8883f12fa3cb4885891f12b624b40ff820b0c5e18c434089fb25a6449c39e82e715e907de05d88e9080a0f2405d81d918aa08341a28bbb13f2012406282c903ee1f5c81287eb00c24564627840914be2d64374828f18b215e4813837b18b60b9439f8bbd200631a21bdd4df09b21cc40cc87b911b10d1606281d90fae02ec812804920fa44540bac40502e90c7696991f10ba61b4a0bac06118aa313c59c8174859302ec13fc405130101363f592d323e201348fc41f7880a30ca0ecc811009106be1288b40818b230c05dc0490c56050ca668819035e07543eb80c50c5e2b7c30585a70b5217ac24780bb03ee22c40ec41f7828618ac2d385eb00c207dc6878d01282a341a0fbc1430c56169c2f58061220e) (ReplayFast.packedGroup 6 0x238449e469191362d5c1268bb889cf139c0a44687826604d45654683802e354231fc2450c070cd419d906329c5080e31f820320ae348a2a7c7d30c0513de30d84f6840f1cd4103433d8fb650320bac43d02e9032621e80c881f703ec2a7420f88620cf207cc0f9041d152e213854a844f155c11346818c5625a233ec81710cd0bb639b82ec8cef187c3a84639806218e2338c0171add106e20d88d282430fb4090466b8392167c0a5406780ce480232cc80d279910360408e7081df187c206408581de021204fc749013d195e1ae95748c970ee47d846418dde3d02248c57f0921083e0ef820e8c7f2bec1068b2c8c7b536c9d581648a8f221c0a29389071618fc31e86411512151a323c737266d190e028804b0f460b5a320c38b110e097c96281450c7a1e8c89d80ac86371fe43e8831b06c518fe12f9147151218f69d9825f05ae45cc84f941101a21d5a31ac7d10f9a1f4c2468f870dcd12ce24384e301c60544259441d8fa61074a6e44758fe611d22a3c25f0a8e5042318c7710719150e1cc86f90a8515ce34c857288eb105c23a445d81ae117218dc4bb0dcd0a2e1dc87fb05160fd40ae8a45063518563e987150c05183e1fc831b07c5180e1de83f901ea0d8a300c98926610a2614483a48afb1f4c2be857b112d17fe5b2842516e117e632d838c8bcb2f7c8db4423884633542128c448a774e2403b407fa6ce14ec03f4195819e065228fc51f0bc70cac9a6458d8b1a2abc2138ac68bbf311c219842b15f9177653e8a60833b067430b45d99cce0b7a2dec6d10b79174e7af8f072ade3fba2dfc80f101a2dba2dec087019e085c18f45bb894e194c8fc45518aa22a842168a9c8b7342fc91e45b787320b8416f83590ee916d620e81f102a20f7a2d9c5ab04c6096c2d445af83ea07e42f445ab87ba0f8c09f83628a5314a461c8427178916a61b1806b07bd13de10a84f6881f0eec85a840f219916961ee83df0b27056c7d24093877a024a2c6c43508522eda292c61b0f921492209c62f0825161e39c923e8707040c1c1457786c615ce1fc83de8abb15dc30e86110c2e114432a95728aa74d9c2304551886a10bc59f454d8c3607ca2a5c43508622b1a2a3d17305c1150e23080d1051230c2294c42508622f6a118c231052114963e786450f26265a291cd250291147e029805703ad14663e883b28a27192c34245118ca64a52287c38b10fd143607080cf074513ee11d8b7e89ef191c34244efa76e34643934485901e33b2089d3c3090a044a274c55b0aa6039a273d0df1a49108e211842b1871133686f8db8889f0e3c50942d985b2113c214843517ad132e01984c7803e09aa259c9b70a6a121a0cac2110c420654a1944a78afe129a120c2410e51115622a8431084a2cf224ec94f2a1226da243c5790c3a11fe0f981190c2d11dea77811688eb06cc3ea415f8afe19540af445596aa109c59d417d819e05f202ac05503ad11462bc87d4873f06cc1cf42f1803e0bc208bc3f50772058c08b83de87f305141fc444f885e0b62222d1cd25e110662178f228827132436943af8af20eba201c80b23f50fe609e803487d315b429543c98c8618443858a1b09b6137c79e43af94f647ca1bec67724ed0dee18d918686e71d8c2f4417982f22bcc2198c3e80fb01f45da436f8b020f1a1b3c21d068b0e5c236432187760f7413190cd21f20c7608c81488617169469a430783d6447c11042f58e6a1f0a133c627043621fc967934b03f207c450d84e903a6099c98e422f89c21c920fbc0a90c5a074a0d7c74106cd012610d93df08ea14a2021c76b0eda039a00bc0430886010c21e8017045e07dc00b8043149606bc3f58d7d0092426488a89bf29ae111c17a82710b66133c0da831f07c6521c14182c900290bd64bf9329058b167c1ef41f78092005c02181af03ee08be3f58d7d058907de39b9337137e3edc1c99099259e167c4b990bf0cfa0f8c07f89cd04ba0cdc3ad87ac835f010c21e8017009218ac021932910de1fac88a85d91afa0bd41348579045e07dc0b38015060e06bc0ff8b6b16d22d645c18b8b04a20c2a0d7c0490fd6005c2ec862b00864ca42bc83071afa21bc17a826903ee005488a822f02ce337c5c38ca91ad635540d7830b82b20b947d74307847e0c12062c0c512ca30ca17ac143127a42642cc81f68087010c226823d0092005c021861d1f6e1fac4a583bb099e0f72115c7d727a107562cd93228087012400b87eb0616010c2bc822f03aa133c0ec910907722a142fb92ff0dee04f40b183b283b30bd461f840716e503362028b5880870c2c021822b019a09fc021c0170fd60764024822f03aa0c7418587af099e47e43178043258a0af4183431d9b660c2e4a58016860f1f5c0308b85155244345c142f5880a10245ac423d84fe1f7464e422f8cb20d12115cc9d1846100c5b44207873a43c20eac017045201220e2c05b0365010e08f85d90425005e1038043002e0fec62e4017809207140218017162629ac10383e50fd610f452f911529ae356c22281590af2187455c81d50cae20ac1c68401171a52fc1cb935308da03fc115950505ea185ca088bf10e7604543a884fb063604f42d4422ba97e35cc24b92bb1a822fc4a868095022a3c0c77c82c70d6e3bc2021c049222a005c1158049040e07640218307047a258c117806107f6))) (q (ReplayFast.packedGroup 6 0x9140208d77171635ac00b84011af232b48ab87f1150a045c6b840b7816e0f7a08bc517022d1d8606880e104411c0e51183bb096d1afe33c83610e750ea68e693c6824318f41dc870c822f11041dc87fb022d010602087870242202440187cb0f9a0f741ef80571e6a052408c86bf08da19ec1d446bf94be2a1440488030f9a0f7479a83df00ae052408c8703294e3cd45428a5f09ee4d2a321c6430d7d1c0e33c867f08da529c19686d08d7f1eb4155827c8c870b0415488df20a21c0c82541218082048437f455385760ad415490188a931e5c262c67f08d9048609084c5083b42d41ee9187074e17f43e887d3083a149e1ae8552898b0f8c91c801f230e0e9c2fe83dd0fa21f343e990b500820b6eaa0863b05b61d42090c041098a1fb440285fd024211b410e852709cb1fb423b85a50fa61f441dd83db09c9149e26287ed024220142fe846d0cea19ec29390f907be16d405b45278fda20142fe846d0cea19ec132952b0291048602084c50a4e1fb4235812102b611dc2d2816507b62182090c46b0d7e1fb4132854907b604822a4c52307bd149e3f6834f0a2e149c263c3a30b4a034c3e883bd098e18ea090c12110c1149e19687ed100a4b7c2fe4517a23a1b0c87b8d250c951406a1593e089f346fc75687031d25134606c84d089cb44743f692811496007c268800d0c7513463a88631288614e4aa344c580821bfa01dc7670bf900e601d803900010c165c7912d1705059e81b90452079010602088030f9a0f741ef8167211e13420b3d4bf002e0a0402084f510061f341ee826307be1e4412d8a850ee63cd4190863d029200c408c84a503ca059c0c2817708d63eaa0b3c017050220243b981671caa19fc0b98e6c8503466c3b0427da6223a1a0b3c8030f9a0f7496a87cb150a005c3b9846b26961d443e281f9073608ec0b387ac83cb112c16f41679a8234f43758d3a8083010404dc2d3010b0f8c0259238808352fc00b877305320104a928643064202140c5818502ee1a5c31e809b074e0f8c04985fd0cf2005423983050cfe1cec28282cb0501026e14c82d104c60b1c236810d060e02ac33f8eff1fb23eec04e8fe6810b118c0208643064252fca9280170ee60a641e58085074e461c1f180930bfa19cc33c863d247211cc182867f0e76140427c8505006e0b2c272809a810b52fc32183212a4a005c3b9847905320b4413192d508da425c08681eb0d2e02ac0b38221206609f433f8e4f1d363b2c75c8ec91d5238843b8852703ca0212020d4bf002e1dcc14c80410c860c8434b818b030206140bb863d098a0f8c0498015247211cc182801f00a20b2c261846b05030a047d08fab013a3bb2262c6430d2e18f41908017297e0a641688263058e11b4183875106ce131405583130e9e1ffc7ef8fc51fb23eec90c8fe6862700047ad8f55013a3d42020d4bf002e1dcc14c8463008244241d3880505a20b1c12f87cd08da0f7ca0083210ea2131413e87a31d963a2c75c927b114509f665d817b1e6e3952078cec302f63932020d4bf002e1dcc14c846307961ffc13e85fd0c860c84020918707c6024c31e80150e9e11cc182801f006e014416584c308d61f0c9a587c50ea203c418981f909c613b404d43139cf20c4c74c40f19d2a0c4c73a40418c860c841b3865f0ffe52fc14c846305a2098c96a846d01561d3c10a867b0b6a1a5c0b3881901721ecc04c873b01e2228445384e510a223fc02085490a3a38e213ed4bf002e1dcc14c8463093e31dc02c84a509ca00c423e85fd0c86192c0a4865f06ce0c84055863d07c6060c16887af0a2e1ecc04c80f12b66229a05bc7d30c25026e3e3809b1176102c725817307ce397204dc85311ce02dc3e1827d02e6026c71f83131c8509f67308e6308e209f23e3ce951d6a1c0c75747c58c4a1a140fc864526951f0e70681731c211d3e0a483bf023a439a04cc74f0f6501060b78041013238ea3a7c7c302de390c3a78e4480b3016402d83e28f8738b43a78e2e8f6738340b780008f630c1c23647af9d8e3afc3818e988f5b3b0474e87031d991e8e7618ea914623b2a3cbc10f24f11e563c7873a8f27452c84f814507c50cfe3a0833e8f2344841a280aa8f1f1684352c49b0d491e36314857d222e169c24d813d0a9e225a3c3d16b22de0f8a3c2c0e501a642fca09460f8d86551a297c57d0a8e42d487c826304b604f42cf85a10c1e206439d852f09aa1844285817d015514ae51183bb21f215cc2954477a30e0ee422084768f03461c1dc87f1087e110411881168d2f461c12d86f88ae71f4434b85728eeb32ac3758ca88ee3466c374864306421dc40ac8d5519b62f9c34788dd05ca19623b8cbcf062232a23b3c67b10311d8679b8d7a8eaf353c6578ce5208e2fc23a8c0e522bd1d2e0fc8f8101ca11823a1cd290f1d1c5638295468e1b0f741ef805721391bce84a85670de6233a385d0bf1fd51be654287f1077203cc8c3826b08820b1c08b46d9a6aa1232297c4f90a5e1b4a295c59b0fa913ce3ec8435049a13cc3d9852a8c870e2c443938904be190c91c46d59e1a35e2368c46d0a1a4d2a365c6eb0d731a342b745118a2252ac26a8199833200d235ac01718bd16ee60885ba8d67023404483388b771fd42dd441d8fe610743ea46a58a9e0f7a30ac61507bd00f64d4803d04ba0da2350d2c50286) (q (ReplayFast.packedGroup 6 0x1b6022800f04ba0994047857708fa01b41c9808480db003c12e8265011e15dc23e932500da11b40f5881701b502164a78381065a0974132808f0ae642a42a3813d07b611d47c38f2f21261b7437287fb12250116132825d001e011404293d30e6e4b3c0d98113266e07ac39b8761217e0884153810d066e1e9c20d86c4810b42440228099010a1ce4007854704ca0974ab281b3094611ec23681eb0ae616843f690f90e2a1272042c00f266e0212075c5a309362fe41fc4099808a003c04c881708da07ac06d94c5001e11b433a86d281b7099412e8221019615cc12581b307b61fb43ea4099801e4cdc022808584ba4244036c00f08da1fb43b090bf03d60a9c19b852b25810116007832d1571003e00780850752003a01dc36521aa1cb4006846c801f03ac00780450e5e4bc401d9522808b11140758045230e024c1a340458a2e03ac0908299001e0914131825b04be036c1ab801708ce01b404c80b30d2e112c07d823b2aae062c0f280f102f6392472380451c1907967598e2109da3b0a07dc01709c9026623380eb04be003c131825b06ae4342036c46701d6003c131825b04be0d5c222851701b6048414c8463079617f434b846d03ca197c4c183671eba112c0f586750cf61ffc059803b0b260d541ae843927061c5c29180b9062601b41cd80991146229c45d88ff08160f9c07d8e5480db01b4740431382ee06041894467888a131400780eb08e2157c1b3856308ce20120c5c4f5031605dc7ec8fe7013a3bfa27ac18b02ee3eea238c98308e1131626285fc86af127c252847d0e62520c018869b0e560d5c27a40dba152130c9c581e100621cb40a480da8b27164c38b87130a4643e445f459381ce14fc388876f0a46147687c84608a2f52fc07544f98e66405227ac2ff029243e2238c70b08d91116075800f07320e5c1c28445230e0f7485a87cd074e17f44c1847102ea1dbc223864f117d1116075826305a2200c3e683df029204640078f351306297c2228f5d070a0e5c1cc847110d60d92272cd431a8234f48ab8d3a898f13d474286ad1d2111ce1a4818502ee3e843588f9c88e31d44230856309ed111607582d115090d1ea5f84728653127c1b4925283cb2a14a5f81e485cf158c29883b501b20b9a182d38b0e590b6e3e5869b043b138424640eb8f0e0b6c10e80eb02261e4216dc46d01d60e4c10e8790857f1c9c3e885a4843b0afc10e800f01d61cbc01d83a6857f087404980eb001e1cbc967846d07ba42d43cc92d9057d087616d80eb001e1cbc10e90f721f20f7c3e8830503d612043d386370eb61182182c2db01d6003c397839300760d1a10ec2db01d6003c397812b0572015c0a48029060a07ac24087a70eb21d6c68c83b7043a17f405b43058726164a16dc0eb001e1cbc967846d0f32164c87c83df270e0afe3e8872681d70afc8c3800f074e2e5c1ee90b507c61ffc2fe87d30fa248e400c801f0dfe03ac10e821500860b6a075c2bf172e003c37f83e32472007c1d385fd07ba1f443e987ff216a461c236834f05b603ac3b484f708c10afe182800f077643e402b8149023255242104007800e1c9a05bc2bf016d0c161828328881b1c9c394808f0f710ca60078809100643b452f8a850f9a1f241ef8057065217f40a4867b2576056a194c46d0da21d449c387330bcd0c168498305001e1bfc2fe867b043a4aec272430588da424c1a78121001e0c1428b86d1223a1bfc3b484c6860b1ffc13286ff0d2a148c4304041a2920f8a007c041001e2e5a020c00f074e003c02085fd0cf6085433a840d07b90106007804108da1e7440c83a70c3617f2160c6f108360f72007c041001e11148b7400f801e0b04020880321da2a143e685b70b490b0600782c102260102007c4710082003ca918346801f010439b826504be11c400782c10dee44244029099024244643e681eb10320f7c0958149006204642528481139a0d7491e8dd5291e14dc4ba8305065208ec69a85ef1a6d0c1604d886306091206844848088e30b0402085fd0dfa19ec10a86751f6e1694206c7d3250e184a007c2c100820e641c9879d024200ec2c9800e868f1dc440242c18582048443042c180824bc41ed92cf0b49044e9e9811285571e7c33c41dd85820aac72e8e851d063a4470a8e411cfe3a24238851d0d5a0d1c0ee840c89eb1abc75e441d80ae480a1cdcea11d4e3a8c7568e1909da1adc69e416785460aa427c406d9d0638547468e891d0a390473f830f00d9045e13e82bb02cd02de182809b81360a8c1548ea881373a2c15d903e8083010404d811710063cd43e6836722960f7204dc0410136045a020c041022e02dc27a8321100643b452f8a850f961f341ee83df04c6096c0a481e5006204643a8934b03f20e6cab34349869226ba05bc0410bfa2022020c017022e010485a9187016e0f741de94bf08e60e141f19239003e0efc3e985b50ea211840fc839b0a9902de02085fd074d010608b826304be0b44190841d016e010488488050f9a0f7c0a4861b2a5618bc5888d591a9a276c65640b7822e0b4412f8321083a098c2da846d0cf619d4a5f87ff0e9e02da20ec5fd221242643d84117822e424c4044117822e0f743e688030dfe045c1f19239003e0f743e687d10fa642d48c385fd083a0b6a3c8c8030ee31f342d24517a1ee03cc15c826a822f) (ReplayFast.packedGroup 6 0x162a01dc00f017602dc2fe94cd139e18ac0a1893d02f64b145d883df0b3248143ff87d100da20640c582170da6071444382d10f2a00ec258874a838b18ac0a183df127a01644e782cf0fa205ec35086ff25761c520c5c62b0286206449e8059135a11b205dc00f009220143e683df0f96442484c83a72122202405b86ff05a211b40e481bd017617543a586128177201440483a7016e424437f82d108da1f341ef800f039220640e391091eba086412f80490c7a091405d855f0e760b6c85480fb847603ea09bc9cf02861a9205dc0fd093e559490281430d0207142d340b7816e003c05d813710de127a09bc0fd139e05ec962878f0dfa3edc5ea40bb816e003c09b818b02861a0405d85a6831702dc918849e826f02dc00780fd8c5618b424f40b7816e03f4994800f21de24f42fe821b27be4ce443f92cf073a0e243c0863d052a0aac34281fd03f20c7c32785350ea2206409183bb216a43e4866841f0f3a070c0f440b7901203f4007893d009220643ce83a7002e43bca919109100a0a4c3e68cbd016d03f6310800e817715ec02d89bf094500460d2829f0ba5003e00780110f261e1c1cb88c480db0164047847d0aed018ea8582e6802302ec0318011001e2e5c40190ed02f601b4131825b0f961f24a0d92b90aee04f4270848d26a6246205dc0fd001e04dc05d83e2826f03f402c8063001e0044a5095012aca1ee42be920506d2097c168846d0316426409b83670e9a00ea0c5d5010b42167487c81f281fb018c008800f297e03f48c383dd216a0f8c1d38f5d0fa61f441de81450b3e15dc1a392bb25b20874089d0a9060903f6007801100c6098c12d82d103163d740d9846d0aee1a6c99285fb0ffe1f54075c3bb0495018e008800f00c60f8c07593290b3e168c99240eb80c600445cb800f07c605141ee83bd0fa21f343e990b5230e0e9caa085a10b3e4aec40c86ff1eba15dc07590a90d8e543439640eb8fa21f4c24687132185021608992ce80db200c036880880c7003c00882eb002203f4031805b01d5018e007828101fa016c008873300c60214989417b900620243e685a107bd03f61408011001e085431e824506ee200c40490ed2942297c88e855f0f9a0f7c0a2859f25762064135949d016603ec0bd823b0e260b1411a860d08020bbc5a080fd15450bbe20082df170618cc5c742c58da24a0c2d8887085030854140800f00220b1437f42df994e10045c242c5a23a1a543f690910a5617ec26587850c761da4160c3070da10a0600780110e662ae20b4c545194d03ae5ea826b293a05a2031c00f027a1ccc12e933701d60eb4ab287b900c6121a10ac00f0022062e87b91090fe2167c2cd90ab25761be2008c01107c6003c14080bb8b420e9a022c4db01cd004600780450582062c7ae8011073215f405d80c18dfa0b7a05dd2f1042a0e6412d844b06b202ec2a183bb06b60b1c22580c10f51004600882c1001e0a044df8bd4844f1e7455c418b801e43dc0c585a12211062e007932505820114007818b25e219d421b85b5136d062e00780450582004487b818b044e132c21b84b2858300441628f5d001e011414082c10c460bbc3c6843a85df0b048498376858b003c008804505024424160c6230b4243dc7ae878f08750a060079325008a17ec007418ba29a45d2022c00f008a461c1ee90b507c60ef452581450aee062c23e848683170114007818b264a003c1f19187216a167c5cb88190f3a11b4125c017060d062e02283a7008a003c1f180110b3e20640c5873a83bb0ad415489b08317011400790b507ba0ef41f18145230e292c33b857682431e6c0c54045808a43bc09086fd062a16da090c0450022003c09088050f9a132c4df83df028a128c992418b8f4235fc240846c824301148778011001e04844018a8514be1f3431e8293137e0f7c0a285a10b3e02cc40c84cb04d65274015818b03ba11b42dc87a883bb43bc26189bf073a0bbc2598365217e07745c4834908e6131a0eec1dd069107a60f2864309f5079611d8d3e83171e7c23690bf22e10486008800f0ffe133a022c121008a003c40491092132062c1688f5d08da1e3409bc5b1026d062e37f880882430044007812104c6096c0c582d110062a1452f87cd1eba14bc1ef85770b3e079440c418b801e004423681eb0442032c2bb8697031610f455c81e58cee1cea0c5c00f03d60884065852f060d048602282450dfe2a1452f817b080204820bdccab196232a48ab8cae8133032c06b83a2808b004400794bf0fda133a008c00f0a8e011416080110dfe2e5a008c00f008a0f8c1ee80110e720e9c04c846d03d2106c1994099808a0f741de9187001e151c860839107020f8c0a287d10582168404c808f215215dc86186310c690266022800f07c642d4243401187ba0ef485a93690022106c19a401187c605141c8955d0022426a022c00f0132191c0078099008a151c37f837681330114132825d048a003c2a380db0dfe0264047857708fa4c940428a8514be0cb41498d8102432e1c5c78b8922ae2e3206dc3930e6e4b3c0f58761217e0884153810d066e1e9c8f18dd48133011400785470dfe026406d40f185021b5206dc00f08da297c2d886d28133003c2a380450dfe0cb4404808590062064036c7cd05890116007804500da099412e808f0aee11f40d985fb2669))))) (q (q (q (ReplayFast.packedGroup 6 0x5a4064850b262e173c11d81dc81931f34401805712261f343e883bb07b63d740648137010e23841de826b00a605a426484cb048a0d7c020800f0dd2522c98b85eb0b8e173c310947529864ccc0fd818f05020de40c8824b03ba0b7c14f8ca91ada15147e6429f8d524c3c494891f22c627a414f41dd83ba2dfa14fcbf1195e255c6724281850232a46b58d4919be411c5f5428180fe0a7c5f7828117e50a7e23c82950a0222643a08ce6852b01846718cad0527109c421895685031d04280424b854206440ee84931abe02e66b68545017107762008ca083230c2c05c418b884e10520b4c04110061bfc8619249042e51d209bc7cd05a2200a064c041001e24f43508059026e128c23e8385072e0db202bcf5d0082003c85a83dd0b561f4c3e6805707120e740b485bd0ea2032202bc04107ba1f343e983e3027e3d742d590b5001e200c02b818b0dfe0c6c25d829e80af01040078f5d0b560e141cb805702d3120c1b6405780820f743e6800f1eba42d41f18397070a1f4c02b821123ae039c32885e880ff1d5c6bb4057a3d617a40fc85f902cd01060209409001d010600787ef222a200c020918721ee03cc1dc807e8083015c2e6800f0fde200c88a931700ae010424b861f0e3e1bfc19081910ec650e432a830702cf4d2c2364041801e015c38f87ef100652fc88a93170b4a1f4c3e883bf07760ef4160844721aa05840b380410b8e1b1c96941678e621da415f41218ab603fc285411782ce045a075c2e10d9a0b5a064c5af0369021e0bd885a80af003c02b918721ee03cc1dc87fd222a2a1403fc5230e1a0fd416386c32231015e043800f0fde200c02b807f01d61bfc00793170b8e1fbc40180c909761b1c1dd882d060e0eec23686d12696099406a836281d7021c02b807f001e1fbc40194bf05a211b485f84c101d649aa03fc00f262e171c2e787ef1006445485a83e32472007ca45882d0ea21304a5f86cd00fd03ee09082b50552406a03fc00f216a44541f1812b262e17ac07d807e821701846578add1932024c214931e81f7157c0ee81210802024e6578169194101fe03082a117022dac55184290599015e00787ef10064454043855f00fe024c07d846d217e1d840f5822103a20a9c065801708c20eec87c8057219e0ae4291814904721a2c94780310232056c2f486ff28a6108431784e305c60794085823b1a86280c6a0410b995e32c46548741183903ee007911501f60eec87c805702920464344815a81f7447400787ef1006445498b80fb07020e44132849f0dfe15fc08585e90ca619549a5410b8afe4b2c9df85cb0e1a0c6c30c83630c62138431a40fb801e1fbc40186ff223a1fbc401911502b616943e987d10dce49242d7810b02c20a52049c07f048a003c3f78803222a021c2af94bf05a2097c131849f08da2ac40f581d104960eec87c83210a46052408c84210e4603ea03fc00f0fde200c04380930dfe0f743e887d307c642d43f7954700fe11b48eb8281060d01fe1f191152472014400c83dd077e1f4c85a87ef06a20a7c1c886310ea201fc1ca87330672195436d8292853f1fbc40192490b5e042c89a82958da20a0641585e8812744541f19239003e00641ee87d10fa6024c85a93170fde52fc1a38385072e0e2c17f8281071a111c32d91350bd10a063f7875101ce0a042718655052717a496586188503001c40b865506e5048673c829d1d11036e06580d51e75021e00787ef222a43bc6be80870772192c38685830765021e00787ef1afa43bc88a80db07260e742d28f5d0fa60efc1dd80870ea2048400f84cb13d904860da84c10b5d036e236876103d6036c87c801708c1036e877800f0fde35f4236876103d642fc15388030242445406d87d1050255f429140db85720f742d2805701b61cdc4e683370a461d6c8bb8656850307ac0e8800f0fa60eec2f4865308c108563fc84170dcd07a602c82ce83a3475c9d5816081ef189c92280f7143507162d090ce83170d34a31417b81ca034c1d140f78c9a19240da40118022383a064c6c10bad02de34a80b681771cbc3d540b79e560dbc01a406d89d63e647c840418ff21c542f4403ba39a0102007c00f00760ea41f1400f8076003c09f914922d60d1484f403da30e42d4230403b801e02ec01d862d00da17f410d887f007a43dc87c80c903a100f600780b7017600ec03685fd027e05ec09c887f069e4f7c07b87f1150a11041688361007a11da07bc00f016e02ec01d806d0bfa04fc0bd83db10fe0d3c31691d30316070c1958101294e0e8c1688a5f08c232e40fc80f68317003c05b80bb007601b42fe813f02f621fc31691d3069e0f6c9ef821b03a607c41b0906f0d0a062c52f8bd108c1062e3ff82d1244e1074304850a82f721fc1a793df043618b48e991870b5642d41ee803325821f4c3e8871b1972032486e81d30746225428384fd297e1b6434240c983e203249a5406d939e1e3c49e403b801e00ec036887f0c4e086c1f1851f253d01b6007803b10fe4f7c05d80b7027204fc036918707722a142f182d102f6105c37f406d801e04fc09c80bb007621fc1a7862727be086c05b806d07b6178c0e981f110320cb439d87b902f6297c193417b90fe1ffc168887f0c4e086c0e988190faa0cb42a4860b0d0901b643f93df043642d465c934f2a6a07c49a593bb0c8a) (q (ReplayFast.packedGroup 6 0x12c04986fd1e69024e025801504c6096c0068223012602dc0778363006a0f7c08c80f31912033c8a5807081e7003422c40ef8062052464a83de816f32543864093802a0034131804b04b60d5c12285fd0fde03bc0798363006a0f7c05b858302323494345811105b2018423c896b125e024c1ff8d091a021ed4353409380c232746538093179d044664480e303f2211a085c7d722a903de260925b264e039412040f3801a098c0188149031a0b4c79a40ef8bfa1c342e787d106c6138498440eb8e5e1994392404b802a096c1318577006206cc006804b019243e4075803b02fa187448c40eb8062059434d81b304461874270819d1232197429c853d091a520c0e28070819300c430e84e103e5012e00a825b04c615dc34d81b300960eec0a7405181c2033c1d2404b8aee012c1ef87cd0d3613842ae404b819215da00ac3dd0f9a35f407983e32472012c0068223002a536c2fe8070802b03cc1f192390096014400f800d216a0b641ee83bd0fa21f343e9811b0446005406880cf01a60584077855f02220d7ca5f829709820b742f486e90c5e018423c810b12ee41ac09b401585b203bc07b80eb022e04b407284c10bd218bc030801508f225dc8358137193a329c049c093163a328a09bc3ff12aa3442096c3a52aa5045e02186fb0dbe0a2417040eb81c2038c32a83a501d617a207bc16125964954070933305fe0e9440b82e105ae001c364872681d703ac26040f387ba0f8c85a83bd07f2032627084868173194ca6184b52ac6138438e836321b502be3e8804906c50166299872c80a74fd4255404989ae494a022cc010c250106253804506d900f64078cfa8077452c84f804b07c5003e199833b0e665412006c00f001a423c01d846c801f00341f1914908da003493383e2801b003c020800d00a610fc220887f00924f7c1dc9187197203dc196803d0b660d9c68b80e70d36192435f8a1a80a7010400690f700a601644b08fb680b3014c00690f7001e1ff41dc80f3230e4c5c6be91bb083a17141fa4053801a43dc0959187048a003c3fe8041299a0ee4079805325d2489c02c808f18ce4c5c54285eb0dfe3fb45208a57148e2b445314059801a0ee4007804100a64ba402c8a45013f1bfc5424053801a43dc095800f0ffa0104a6683b901e6461c91380530056022404780cb01b209ac2b3850b262e52fc2f58a6b1482297452b86cb148d014e00680f30772003c3fe90f7230e014c20e91bb0f9e0fd4715910880a700341dc800f0ffa010422190f7230e09141f285ad08c60f2c14c85b3051611bc68b926b28be1a6c29d92d50ee62a1416882c7088210fc23683f52286085c8de851501e201fc20588b9117a235c89e884b095e014c3718f4480ff35ac6b88d7722ae35e2029c27d22523a7a006c00f2812003201ed3df10fe03dc1a780490c4e086c1d1810f0202286c289929f0b82172420e803c801b01040078053001a3edc1c992cf27a607240e5953304220d542de851c801b014c020800f21f641f42af849f001a4efc02bc08f011208ec520400d8082003c87d805320fa127c76287ef00b2015c018801f0b021bfc1e3841709760eecaa393090a6e181c03f8217001901fe3f7846d02ce0e440fe812c80b316ac12e82650b51015e02085b304be0e2c019834680a73d74020800f00ae01642de846d042e01fc3a8800d00a61e947eb87a880a7015c02c800f1eba01042de846d042201fc2308359042e1d4400682f303a21ba487d87ef10de35f424f85610f4e1cbc04f83e32502132c0298116813f3d742368041042e003c2de807f0ea200342b087a70e5e205c87d849f21de1fbc6be9317042211841ac82f303a207ec09f81bd038e027c1ee84cb022d027e2f587d30fa20f6c1b1809f0b8e4cca04fccff093e1fbc2f49309002a11e431784c91c2e027c0578553171d02be60d91050fc6109c64c409f9ac6359c6538d61170a1f8c13a809e80ff43e403b81c92651016602b8f5d0082003c02c83df07ba04e409f807f00ee1ee409f87ef08da1f540de8235047101fe0078ec5008201641ef813f028604e41ee80571eba003c3f7931708da489c10882170392071c379881900fe086424a86ff223a170c10a86310086149a03fc58128be1f54285869b0e7501660078ec501920eec3e887cd07561f4c02b8f5d0082003c37480af0dfe4c5c23685eb03f6084410b81d12a1a551437984d102ea003418d801f027e01642d58053017211e408b813702d201fa08bc4e309f6045c0f2416980a60914316850b04ae13240c7816927c21404494874122c62fcc0c58ce682d30a545f740b9848a0de43108257031e11e40c8816903ba02e469d41dd83ba1aa414f892917c6335c650916312ad0776030849317c6335c1498ca082d3018466e8d5f17d20bec46640af81920ef41dd83bf0fa21f343e980571eba010400782990b66007c1a383db058e52fc2368211042e0744a8680af01fa127c0f48329103217a438285070bf203c41898e3902de3952057d3170fa602bc24185c7199904de6b588db19bd02be00f87d10f9a1f4c98485e90c1a188426a80ae8193010487d800e80af003c76280570082021e3ce89b480af015c020800f010e0f7c09f80c904d61fbc2bf90aa8193003c1688ec4810f015c489800f0f9a1f441de83db026e09ac04388e100a6) (ReplayFast.packedGroup 6 0x1a0a0c4cb01189505b62bc894f250601120b4c7cf0a3103862bc861d01c211420b3c21b0c4e50ca0b2c58d0a9610cc43e4161878615c20a2c4372581047e19e890082232b3c9708c34820f258c61940e1aae60112058c0b11baa0ba206ec5f10951032604480cb1995030673c8e7b0cc6396a05cce2b07e90256015802d0d3d01fe007920280e32aac5a580951729014e9a18cfc809b093408540498926554201fc03f07ba09742bb403b86d62262007d4bf001d00563998174801f0034007803b281201343168ae30b6600541dd81112766014a00ac015150a00ec3f7804d21f60034007862d28122b8c2d980150772461c05c8d7d25d2012412285810dd20b1c1fa921b0d1611e4078811f00fe01c432c8cdf05ca2faa05cc04d001a003c316803b28122b8c2d9801f0066059a00ac04d001a003c316803b28122b8c2d9801f0066059c00a404d837a005c00a804d00761fbc05c81cc809b445401dc03b077642d487c8107009a0304083819f00750306083803b019243e205bc5fb221100ee01d8107077243dc8c3804d827206ca01dc04d0182032401d80b701b903263f883b9027a49dc05c9186818343dc026403b8076013452f83b90316062205bc04d221217ec0e4404d802a426405b85fd001a00ec00a894b0c8a013205bc0150fd6426401d800f0c52268c05b859b0182096c1ed80c88183268c00783dd0cee153a05bc615001d00ee01d80e1018202dc06ec7f10bfa07340c588068077003c31480e1018202dc3f8831507721cc45fc80dd027a051401d40e19306003a060d099018217f406080b7062a0ee400787310c522fe40b680dda1ee02da060c201001d02de00a9099001e260ca5085fc815718b425a84d5255e33346c281c325ea4ffa029c69b00ed003e00783bb276642d405b825b00a60fca007c0b7001e00549748053062a0372007c053016e003406092e904be4ecc44387d30f9a0ef4007841b08960b5c055832f06fe115c9c281f12a69030602980b712960372029c0b7001a03840b08165002a0ee487b9187027e04e412d805301821ee20b2c0e10fea02dc0b4813f027206741dc8164833b038405b800d0b7505a605b80e107be0f8c1de83bf04c618847b086531231058607080b702c2005487b91870ffa04fc09c816881c302dc0ce80e1038a00541dc90f7230e04e42fe87f1034e201a0e2c0e1033a3a5a070c19d016e00343138161002a0ee487b9187027e04e412d845d01c216ca0d9c7f11006069e163927682c3058405b419d816e5334083c017002902e61638a84816f02dc85a83bb27660674866826321f20c740ce80b707764ecc05c8015062a041a0cec19d0172005405b819f838e42d2070c4e10b12246424f935301c1067605b90b504b6098c0ce90f8817302dc85a826321f2069c0d987f509ce1fd4131825b0776288c2c4819f017106ce0d380b7216a098c12d90990fd61c0c29285fc834f02dc85a826304b60eec9d990f9033a252c083419d8776288c09e81b30f721f544f187eb0029032623f88ed0fa902de00b80150fe20ee4064819d016e06f413184e68193005c00a81c50192071c0d340c9802a15e44d180c9027a0dea0e8c7e10fbe36aa0e6c01507721c341fa403b8f7200ea0e4d187038f1fc41dc870d22f20fd20e2c017033900eea2087d5050a00ea0dec017034f461c00a419da1ee00520c1c183006906463e7869b27e502de05b84b2831b3c2c0d3800083170b1c8c341898fee128486f837c830712d410e4175881a02343dc822f006905b60a2813d02d904de405880f0f7a33ac09b8cec82db1fdc3dc87d528820a140d941698772003422e858882cf4f2428841658c420f74006816115c616220b0c6270c8a4fb466485b30066007c48c4049801a18b45718048829f01849f44143a6061e2a09bc4931fee5012096c18901cd046e590845e8227078408940f7822a05b470b40cfa64e03dc01980ce81e7124c69b401581e60eec85a825b002a4ecc1f980f3002a288c2d9819b0c4216142708616822f039462041118b02053a077c3ff1a15024e0498d9d1b4103ae49d8df881c31f2c3e4848c81bb1cec4da40d392d60b345f0892f286901262d9869b03060122068c0d101a61dea067c69b01d503063108ae281570ce40e68818812736946cf8da280eb202c8c240719b2201fa028cd91216218146a6403b8f9e4fd40d94015802a00ec0068cc0802b005400680f3077642d487c825b04c60144a9180710292046464480cf01c607e40f5934680e320143e590f923d6288c31183f901ba01c403a82b7238207b422f4051802a03cc1dd90f9216a098c9d985fb0292046486688f901e60eec00690f9216a098c00a85fb0292046464493b301c2108486694bf00a217643ff8d250e324b7a00ac00d04460054065803b00424efc430401581260054055832101e502ae0068015044602ac07990f9081e47ac068879300e2003420790b501a21e4c1c3825b01de112c06040ab802a003407990b521f2103c12d826307f2034407281b30156159c08880dd020d04462d0811109aa041a088c50b020f1cec55c40ef8fda14aa05bcda7090d02be346810a802b0054049d3b3077603ca007c03b22e6041c068800e809717f43f78d7c802b012c00a8263012602bc1ef8149023a0464a6f40af87760d8c0c180ae8127))) (q (ReplayFast.packedGroup 6 0x1ba42f5843703c633fc049883f02ea256c1ea8c5b18aa316462e8bc911ed024e3eb8093107e06444c4828b092603c49ca81c881271f5c049883f12ee06444ad898912860a2c1808d4d272a50a46c14075814e44242f58a850dd252fc03a8443000a01dc67f80e5001e1f5c0c5897d125a06b46c893431ae106b61ea81ad18b62eec2ac8c5c8387316c6398c6f0ab22efa0c5c6e919fe003c3eb883f1312070c2b487c10f6e03c4085881d055501d618a94bf014e03940028075040e110c54280650dd210dc21f8441217e33fc07382a7020a062c0014207a97e110c0078a85221210dc37485eb19fe081c05e8abb050e01442ac825118b5081e67f819102ea070c302830109260aac79b831117c501d6072800500ea029a0f9c975103101d600794bf150a44243f881870dd2110c0f1843700ea02f455d82870ab245ea03accff0bd61f5c2bf861f099a1d8c0f99439099218bc4b689771212250c0e1858f01e21edc62480751af1078e1c587391032019411980a312e9070e62881b9840e09445f241918fae0b3485795511b35001618a8191014e0a54002418b848a05d6858810b0d1a0a2a002c1910afe029c22187fd297e2a1411f8437000a1ccc032843f088242fc15391fd09f20984163817500270f149a44005814e0644a5f857f0ffa125c072849f150a1ba48848443001e052c14c84412a1a062c0028825017a06e414340058b5a00147b681e302e606145858f531c624a4c8b9818c800b3e142af8f930e02118c85f828308d608848fe80011f1a03a408281c3061e222c7188f8f0026001413d41e38abe3db47c986631f2a05cc2e58f5280cf3e4c7c78f8d1ec63e5c718851b03c60d0c033424389324be20c8c18701cb029ca5f8315150a1fc488a86e90422039421b84430882051467f81910c3a15e41408821136a1cec1c5846d02da06fc24794030665080601390df02c5064605384410886445407284370fe20844a5f86290af202ac410828082ff264c86f802681cb029c21b80a70886528407287f1014e445422081518c3a038414081510342006c0c84113830a05fc71b40458c3a011407040e58fe2029c88a821122122a1437494bf088618ac1bc85d108824aec21f90d501ce044c02a846d03f617ac00787d70af205b41d784df091e477412186d307d618bc3ea868b0d4624c4496892512fa19a4405880f19ed01563158443042211ac072820102820152119c337067608cc0a242898e5e039c1db870f0481079e2d881e6850b0f0c144427d90fe11041c583850d7e11acaac8254808b1f3ca0781ef0089066685482bf0c2233240b185e0815715e422090270156011424d8198832b5024542887f0ba20e14165813b0259039621b81a7032a4d4c32e853d0402039413e84a2848711ac16b423f87860a14855823f04850afe29c865c852b174421f8490814f005c053828f062a003c3eb806105ba03c49d782d883d726246fc41cd8fae186c16e880b128220fc4c481eb039a343424787b50e820b642ac93d51ece2f742a084c923960b3a0f5c4051bf2316209dc7f10f9e1f4c1be40ab929e15e430e9027027600d426a80ab0da6185c6c481eb25ea142a053c017014d08064a7814102761ee40c140a7862a029c00787d7051e4454160894100c20b7416c86eb0e8a012416788e5091e08049ea41b990162392053c7f1062a003c10882db03722014401828f0dd20b644a082dd052a314c405804903660afc475848f059e029c56542959016012420282951306344a14ac135080a202c2f5856d03660a5424782cf15e6029e86889e70ce6029c0d342dd98be10146884295852a23aa16dc7f1001e06e440285fb0583148468141b9851e0c5400787d705b20b042028d0f1a0e34440dc8d048583314c62e8c550582317a167c2cf189d0b6662c84051a150b3e2028d00858b324c2028d3080931f5c02442c18fae06e215fc3cf12510a5614a8930833f0f442128433033e455c57642b790161212155cbf304a2317a14fc25102150a5e31983d8852b24242c840d381a61eec3de88ef0d4d06e640581b88527343c2158c5c83170184145868d06021f5c41f810b131237e435a818b04a22fea145cd3d0926352a140c61d05010a2612c869c850315e4022427d85fe21b213ac251040d09b608780e70aaa0e8a103c7d7040d083e495820f15823782135cc9118b5098e22080e08253160c094425f811a022419b425b89ba12e498442578f6e269a08ec7fb0772192c386811d18c21b24366860e849708bc359423b887e039a11ac7fd07720f74386911907e908be015801904d9087e6ea80a9044108766c88c5a8433202c40788231bb1084601783c3050a49da05ac4d90e6202d20d3c6211992069a103c97d1652042a100c54121a107f6253945b04a907b625f907f0a72286a0f5c62d0a0e2c6a0f4c24f18b507961989318836306c439e874528a6177a0f0c55709ee4f8c3128735040e1e9c28484d30369077639e8500807b202c01e41cda15e554469741c9802e350a0e3c00f18bd000e1c582d7086e000a0cec19d14e904de3dd8136838b0a7415041c39106044a020c02d0081058634c8160837b1fec10f41b38bde0fa203fc07f23e501be1a7806e834f4fdc48c4025804a4a820cfc433084a2bc2096d3df0c4e0f24096419d88661094575418b8926) (q (ReplayFast.packedGroup 6 0x2a1400286ff0d921b0c36691090bfa1fc42bf954681b310dc3f8911501b2110c220804481b31fc421b9115150a001437f86c3088600c2067c7d7035221e4126824f23f62f02018c1e701c1009e018872f136a009a04ac24d049e2eea048c44108da085c21f8288804f00c43978a85086e009c1c487990482110426f81b4804f009c2364065a0560aec73a4027800a19b4002948704d2019402180310e5e43bc21b80cf004e1d8485f8005290e44540a5870104d2118c3f8815f0afe0a9ca8a80631c262d02036c155021a07ca032c005004e00c487787f10afe0d2a02cc2af056a38ba02bc96f1cf5009e018872f1fc24422011c0430e7a015c0119455004e0b245a48b47155a2d4a011c06d0302008a021c091012900c6002826922122a143f8803106f2157c029869500b24454032804320ba19b404980d901b6029c05e40db893e0a840b840d9893e09a40d488fb05420c0407d824f1791010e34a844108da085c21f8043162e039a032c05900ca014a02cd10900a600c42218441086e1fc42fe80d9027617d4a86843f00b2085c0be846d020251d40a081a680b31a5402180e700b21b9a06cc0530d2a1fc488485fd018b0fac22840bda00e0aa472d40a782e6061471f405f80be51d204ac55311fa39ba048c2af053a0ad4740405797262e642018b908063110c88480530d2a1fc402b80a7017a014c88486950062015c0539115029610dc002850d03422a1482e817b0fe24b6403280910eda1b1c04985e129be127c04a8182814f1fc434a80050a1a10dc88480e10bf9015e029869522121fc402b80a7017b0f0c14680b8814f015c88a814b0b5a44240298695006210dc0028269150a1fc421f844121aa068403280910ed61b1c04985e129be157c24f8183012a4784a438097014a2aec0b78114814b00047ba8f7b1efa3de44328720812f127c54f818d038a174a04ac49f04d2017415388608127171490d40918d2a1b9c39385c7102e4cca032c69507d64b9a031cabb0302385a02bd10900a617f434a84370fe2098a018c02f003600c46dc839f0bf9014e54280050dfd001e71481771e9d001600280d901ae0354065802d0032003c18a87f1000e4c044e480532812201484f94490bf6129401c805700c9014e0028007001e4c044e4831500c60e2c22192e500a5018e59585dc800f001403193ed000a018c18a8007001e0a3c3f888050bf600e49fd81cc8073006401684a50196035c06a80d92812512401c4063800e0c540028029001e006406a80cb044a497c0a380d9011e0224016856700c612944ca850b00da0b3a031c9a30009001e18a800501b2035c06a80cb005a00a400c800f297e442484f800727be50242fd8147289212944ca80390886018a02bc1e301be015a031c0d701b21ddc0788f5b02ee38e201cc0cb0032427c06b8029011a26940318056800f0014044808d0886001c1c59533246d001e002844314e60014a5f8007012a003c01c925f08d6001400c800f005609bc22180cb213e44243f882d707d61f54ab693f880eb03ac25e4039800a00640078315000e10dc51080cb27f6035401487d7028e08840e7803906be298c3a088408073036c00240078886001418a80d9297e022c06b808f011a1dec9fa867d0e51001618a8039000a01942268039000a001c0078292800f001401c800700ea0a3c0078c5b00ca0f040488b03058a3134375873f08ca1e2c4ad8945177a0b8c0cd84208123003c1358c3f08ca316437583ee80eb0014147842b07a2003c16e91571a1501960079024800f019401c8005001e1ccc03a83c125fa0be42268449051e001c04881891606177c0d880930dd637e4122898d2846284a049c2f90e66003c00380911606455c2ef40918d36065c3dc80ed014a054a03ac0650e6600e4002800f136a1772032c039000a003c03e4039800a00e40328443001e52fc21b80750eaa067c0834075a212189c13e4065801e44240ca843702ca019433d92ba8073001422180750072014e00794bf150a442403286e90bd610dc0f181fb00a6317462a8bc90cde248c22d86b504d61e22029c3d1084a014c4988925012233d4465866e8123014c4988925012233cc4f48ce88123455c6734053a7c2014a01cc0750e6610dc0028443001e2a1488492bb00ca17ac3358039136a10dc00781068073019495d94bf0e660e2c1848463001e0a6421283d3086602441bc9273039603f427c82d3058e00e4180828b19ae1b2c66c4039800238c47c68f7f00720d0404b4091833e1d5203ac005001e10dc0624005862a001405381950fe20014a048211014e44242fd85eb150a1ba4a5f8443001e1f5c03a838b00ca10dc1b38441087e07ec33d86750cfe039c95d8773028a33fc0f1883f00a22624122833301224a6c05682d7003e0fac34f84c30faa14fc2b584c90126209405e8df9050d024e3eb896d10e606440dd856906022c9c3838b2280eb001405391090bf652fc221800f0fae01d441280bd06a60a1a03ad1090bf617ac54286e9281252fc221800f00ea10dc67f80e5124e024c6ac81ab18a503960dc81c280eb44242fd85eb150a1ba4a048443086e01d44c18137124e03cc1664093924e2f9a03ac443221217ec21b82b7001e2a1437494bf130605d45f2825118a1001618a8075014e110c00280e5001e1f5ca5f8a852212) (ReplayFast.packedGroup 6 0x313a057d30f1b16316c12b8600810f202c3eb896b18a2021c2498c4f0e7206bc24b8c5a810f2f843e0822a807f2e145ac8b8f171a02bc40587d7107e25b448f8909007e2e040db8eb70ad6123c44282a0807f202c3eb896d121220fc5c08b8b036e1edc3004033800e001404383b921ee00fc01980b907721fc454291150dee00da05cc087299a001c1dc803f21ee00cc00282f10fe21bfc4a38036810f005c0038229000e001404380b9018a101c2048c4c818b2d9c5be40b9800e021c00280c5017a001488a87d701722d642158b728173202c4bb80df20d6207c5ae40878172001421b8375010d02e60028437010e02e42038c5e8173001421b80870172101c62a40b9800a2a1437491090bd6445421b80870172033c203810718a618ac3f086332576306462d40cfa22a1f5c04d840718a502e612782af15721ccc39c8c5b17921a3c3a08f4908261d0a043d1150fae021c5d98ba7174617fc04d4087971e44545ac87d715721ccc04380af884a2daa04dc63304ed021e405883f17062e2c036c7e10c01015e1dc806b00ae0f840ad911924ed01ae1dc918721ee04fc09c91bb24ed001e0368007019e026c05780f7019e001404387f1100a17f41dc85a507721fc48c390f7099604fc03591bb046e02e2043c00700da033c04d80af0fe220142f580050fae533488a8087081201846888d0503b61efc5794087950a1bdc1dc8453010e056c11884a0815f00145c287f1100a17ac54286f70dd200140728b7301e601840578b8881e72a1437b86e90aa210b487b886f168a2d3409586b91685034e3eb80d3056e42c2072c7f1100a17ac54286f70dd200143eb94cd222a039400b8061171e2a8c5c186330831021e04392fe81cb44540028b7b15422dd49a18931124a037400b8b7c8137033c00380e501e603dc2048017000a0e8468783b90fe2001437780611a0634445ee85f302ae19842798d0b1a1a2bcc34a918721ee1f548b7813f23760df41fa85c5013503ce0038005170a2dcc1068061171a2d0421693e9119243d2072c017000a001c03680cf01ca03cc07bc4091a0d03ce00280e5299a088c1d08409299a0ee43eb806103b6343c5798d1117ba1bbc1b5820502ae0c8c83990170cc2042c6858d0105c606f4686868b26dd03963eb94cd0aa22dcc5548061171a2d04551955b2235033e00380b1819e102405880ce81bf10145b940cf800a03360668b72818b03142048407188503165af840516ed03062048407159102f620480b1880e30fa043c3b90fe220142fe8037027a0754889927680db09140039187000a1a44204812e80af0ae401bd2411e4a49da003c00d150a01b401b8007004f021c2364007950a00dc877806d0886009c0028269290e001c88a8057012a1334058866d000a010c21f8291003a033c0a680da816300141348087014b0fc40214057800e44545428005086e33fc374845500ae21bc0284057816221bc15090ae800f44245428005290e43bc220843704d21fc42fe800724e605fc3ce8169018a010a003c5fd290e43bc134812f24e605fc3ce8271019e015c890800680af0b245a0403780da110c013800504d22a148848463014a037c236905d02f610fc3bc83a3021e00dc0c38095014e16b40d185cb0b9e0fc4818805701f602f407c81df0cc620ec43b403788da001421f83a30202043c542910920ba09a40c385ad0dfe1aac07280a702ba172c2e79475029a00dc079818501822e12079d00f1cb61b3c80640e5800a04ba053c0a71cb605dc7cd40df80da009c06f8217088226d439d945b0475037e88480a50bf9033e0c0816f1c7d02c662d8251169d0296002806d004e10dc54286ff222a09a41388161012718ac22189b501561cea036c027086e001454286e922120594036905d0cda024c877879d0886033c05880df014900262e5800900ae03ec33180bc8013002414840b18bfa052c134812f10c24a4c2e5939d0162069455140cf950a1e74884905d019e3cbc43040cfa22a43bc3f881f50401024e0028a8500da41743368093019e037c013843702ca1ba405240df829606a454f824d056a081455d8e26819f024c0028027150a442421b81650bd61ba488a844319fe033c052c4070439024e002806d0cda2a148848027086e0294002814b0b7e05ec82e816504d21ba437f85fd10c205742e78443087e54641f8809324b20854345810100ba123c11540a5800a143454284370fe2445437f8443014901b6036846c81b300140a5826900860fc443040cf83522a7c10280ce814b011436180e080db009c21b800504d244243b09487217e0c0c06c90ef01ca17f40a585ad01e601b402180df248200740198009094a13042208221021a029407b8aba80db1d8485f80d921de009c079806d08861df2079c441054d01b60029109004e03640728b41086e1d8418190bf290e09a403180eb0e6a01b43d340eb893e0a8481582a51e41018e0a580630002219418c8f8281cb43bc21b80050fe244542218441006308040b4803081b73ddc15d8e2881b3009c06c80db088644245428005290e42fc3b085fd08820a9c13484370606010c5a08e1702963fac37f877901ca03ac30f8763281e318486181250b8e4e72075c49f054206047bc40e5829609a4031825110d22d9206dc0d901b5037e0a5824d055e0ad455d8e2e81b7)))) (q (q (ReplayFast.packedGroup 6 0x3a40138187029600aca2585ad000202042bf807f0052006c00f805b034213044be8d5f21ca3cb488288cb00ce09e41594029807a17ac30f8763287218bc41f9105131200fa013c7f1075d00260048029150a009c0148005088610dc294831500121fc48849487006217f403780910066010c05283eb02d24b9a018c315290e00143f8843f00de15e40278043170d008e26f8240801300a418a9109150a001421b8037087e1104011814b0bfa512c018803b08da1e8482e806910c20fc4949809700122e1a01dc0050cda521c85f82a7007201c400040318b9a00a2011c029150a008c113846c804700140148315137e44242fb8441087e10dc3f884430cda521c85f82a7006242fc0aa81fb007a238c2f593290e5e165c335859d0f4e54341a5804300461f6c5b0402d84e601d2014c09f007600b41cb8385005207f44da84910e7500a621b802d088600ec3708a850596110412a82d5221217dc00282990fe2052ca25857f28b619442af849f00d2357c000805d10c200a41f6815d0b9e209c3b980490cc6061471940499c4e3da47b9809d1edd00b6884803b0bee110c21b846d087e110401685d101ce011614a89b528b61cea01fcdb71b6a37e46d8402d800a052ca25822101a203fc086810505ae02fc1f8802d10d22faa01dc443150a1fc4108818700760b2c220803f0c56024c055819900a900fe2208187086e1fc4022403b830e1fc410884370886001488485eb08da10fc22081fb0076174431580e70af20a04049818f09be1844317867103a242b401f8989190250c4678403f83a2306a01dc2110b6218742bc8ab901c20a040b6861109161a7ca8394848073016406d40379902101c5d24033975e2d845d591e7175100b61648c1480571f643ed8c6c8053044c7b8402184a210c4192400788661222002c00701ae035404480290032022c3f8800500560ee4511800d134643dc542814900425024313880524ee00dc0e986c90cea49ba010d0f7001a03540658225004100ae01980bd000e00b4a0480d50052058c06b808f0056001421b93df007243bc14885e10a9900e6003802d0fe220142fd93df086e50242f5803327f600e4221861b0076426c029402d80660014003822f0196006403980d5011200a4045803f029a00b411280c90182069415a8e0e805b001c00c803f0066001411780cb00e6035c047808d00562a1421b804927a60f5c87789c90522010c3ce87990f421ca404a808f003200b425280890a164fec0284049809200fc01980070196001400c807301aa4f0431088170442092c04c80d8809344242fe803f9346001a019c007000a26ea003c7f1000a001ca0488050bf600fc1dc8033006d00fe01f80bd0fe2001c4018049007e20142fd805700ca001430d8fb704d2052c091849f080e02543438c4f09263de2024c03f017a001c3f88805100600fc30d86e90bf617aca0484370886012440c92bb2136014c10d887f087e0e44197812d03ae15ac095805700be124c2038c4e80bf1644483892f0d5250f40f44057880e3142029c053080e316c565868f026615bc627405380a61f5c2038c6b18ea04440368c5a8093001c3f888051006001437f8443086e00fc30d86e90bf6502401d8cb90882086c43f843f074609b40808a1b2a6a075c03d860d1ffa0b0c0f6850b004a1cea01dc03b080e2b2a01dc049080e31742f5805700be316c04a8bbb007630ca02bc133026e13cc5dd404980a6101c15b804902ca2efc63a86612162316c02f82b0807f001c30d803f1f6e00143f88007281220142fd8803007e1bdc01b80cd0fe2502440285fb10061bdc01b86e9086e015c032ccb90f3a21fa02bc5eb1546015c24782a10dea078402f812f171613240ee405780ae04cc032859480bf19dc02f405796b62e745b68b45154e1a3412882fc807f1fc40038803100a17eca0480050dfe015c1dc8033806643dc01f813f230e0ab412e84b680bf090c33980b480af00140668057000e1fc44028803000a186c37485fb281210dc95d909b0542127c02f8441043621fc31c905d02c623ea02fc2a100be16fc5518b59170610cc0d9405f96b62db45cf8425215d015e0038005019a001413487f1100a200c37485fb0bd6502421b844300ae04bc0358441043621fc21f905d0746040402f80a680d7115409782690296086455181b31705015e22a8b5b168a0adc12882751b22034c0988b9f05420de455340378772015c87b803704ba461a032c907125e283c5b18de1169900ce1dc803280a7101c6394049849e555201fc7f1100a17ec08e8802806701ac2d24007800a001c019803f030e0194003803f0066061c3f880531006461c12e826521ee08e40028048810f10246874065950a1cdc37b89b50469012608e82ad23a100fe058800700661fc401f880510061bdc37485eb000a4b3c2218437290e0124043849f0726101c6288c59189e1a34249856f03023a8415782a300ca44647414087888210fc1c9873709d22734043821f0465021e27489cd0eba0edc1539363061a1b5c17b841100b60482024cb8516b24b3c0fd88030dee1ba440285fd0bd61cdc0308b81171e2dac5c484250fbe012460d8b7f0c5e187c4da8782807f00140ec8033000e110c00291090bd610dc01f84070d6a317421b91090bd62a14374808718a2041c057849320fa) (q (ReplayFast.packedGroup 6 0x1bf42db87cb0096427c86280f4806f1a4c3a482e5076208b201ac52d006a482c65c80ac806b1414041931c805f13fc061856080434cc44c6845b1cee30140a1833e803f079413440038776000a00cc817011a0064047825f23ed007600e8acb0266314200ec68702622c1a009c0e30ac24e9ca85400b885a10c464e800d18450016018800d0002004c00294bf1e35001601880130016009c37f800d0dd2005c62b801b001a1ad462c87450002308c1e789590f160d7c49488eb091e25c448e89010042007c0ac800518aa21fc565941714323142002c047001a31643a287890d1a27dc2f880dd024e2f240028633196e0a5c56589911206262c256837911a215d449c93a30039008635a8c590e8a000461183cf12b21e2c1af892912e209143c48061281231545e4802f062e2eec39c8602802700c400080270026007ca049317222a17ac01994bf07f6005c0308cab195232c46538ca3026a00843658bcf19420e2c39c863f22ad00ce00084070415004e00580270dd20004030840707f628145048b69297e32ac00b8ca9196237e43a2868d0fca1f6c4c4898b131a24ac49c845b12e21aec35e878b079a092412984ad0026259c419888080170004013880921da200c2f587cb0fde007c00580331312263c463892507f600d41bb94c7194500d652f800107f632c479a8ca70c6603742b28add194241f43158bcf0eea083c65440338016009c8768a5f00020fec6588df91955002e018800d004e315c0068001184610045ac8a5f18be43b462c87450dd60f3c494895912e21e2c122835f05c252548b9800b06662eea018c001005300a411e402f8fc64f2a016c00104fd00a60008029001e00ae15e8b6880530ffc000800f057a2dca013c027001a00a2013c029001e009a014cc5d00020fec6574027810e2e3200fc025003e314a012c00107f63292011c6fd0109007e000800f1706003468283fd1949006e3eb8026802b0004611401386820a6c7ea401183ae074c08c94f2800b17b4319856d0ea6240c4c4898f118e24940b593dc80070d3c08d40018002001452b40018002003c00280031b65002615088fa80070034000c001000a007a000c31500225024018801b00020e2c22180110ffa10dc88494bf0bee10fc220846d093e000c2e8823b001213342bf80410c421944a828613037e03b41994009a2120a1495d81cb038219ac27c800904c200d43dc825a80070e2c23681fb000a44242fb802b088217ac21b803d297e2a140ce8221020a03fc068800304b2098416380130342005496095331abe4bcc88240138ffa004a00dc0010e720e2c01180a90035008e1c5846d08821ce411080a3092e08ca008c315002100763f2919b0d79006e1bc8232802300440008005003600ec3f880b7100a200c1478057005617ac374801d004653e433880051a4e22446b587f10076014c2118639078200b493b40239122512c338802b02f2015200ec00120de004200dc0110002110c1c5887f000a10dc0ce803d08da02dc88494bf005619ec95d867103a2006c0278c8a803720fc9e586010e8a3702008c001000a004400d8029112200cc2a28017000a00a401d85f1112200dc31980450039006e002838b221252fc23685eb03f6357c6aa86710c66006a008c00120fa004400280290076080c2f88023103619c2011c005007600dc0148633112219a448e906b196e00761478d268023061c0088443297e1fc421b84410af20a040a888208037074460d8d5e8023061c2c3800080130f1409440018002502400d8049007e00040028437016e43bc2218529007a00440048627043621fc3cb843f136a50ec1d1873b02024a7c0e9807b1ffa18340f6802480130164004801c802343bc00080b72212004410d887f08820de40bd843f0d7e0e8c12384690142183494f82c30a1500460008625000a02dc02c8443086e00f42948a8504d2512c0a5801d004611b482e92890202218420381ef07e200445694023886e521c3708038803b2e840d98aaa8037012401f8049013e016c0008269000a1fc4542843700a2006c397879d10fe11042368201290e0a0c13882c8803726d400080b7150a1fc40a5805d00361104236905d0402218200dc441086e2a1400d8389036a1e64011401b800202dc002944b0296017402884370fe209a421f82891126006c0d0816302d2218403c91e1003a219427790d5012e3dd200dc269005e006c68c90d500f202cc021806301d501763b3910880b7012404f8123000101665cd840718d901465a5840717890126000940900a20124002802b062a0a3c01d80570ce2001444885e500a7202c41f805303d6321a02bcf331a3501564058977124e41ac6fc8d9280a30004a048001000a01440ca88e280a30124028405390162a6a028c0010886001488484370bd600f40ca944b1a92249c6aa404f9b5e365c6e18cf91b8e531c2b68693023d012605b8000808b199c99d8f42807f00143b2403b98f2101468f403798123232019ca7f18c500c600288c2805332042028d22804f1f6c62b4001800a230c0028001297e007e5c38009880e315a000c00900020c541344001801209a4542800905a211b40048443087e110400085d101ce009c022818680032a141688441087e10dc002803d03f614a414c9109219209142f587f1217e08848fe8feb054e) (ReplayFast.packedGroup 5 0x37548da94250ac100660058017002a001400c801100463442009c01700260024688801980020054658801107ee071a009c005003a00a401287d70fbe002c00b800f004600dc1c782ed062a098439e875d0ebe007c003881905f2222408d80190a06040c01a8013005e0dc2014c0250fae1f7c00580150022003c01182ed089e1cf400fd025293d002e00e800b001e00b2005c00900c22f74012800b00fa30fc01d8033002200e418a80c6801700945ee800700c2003c008800b136a2bca003c01f006200a401380250fae1cdc397800700121ad462d807d27623162018c02921de009a010c7df0e82008432093948057316c2198b10803f003c00ec011002b100400a800d006100562038014801710d401d40078796001a004c00d000f001c1fd800521de007437e8001003e16dc0118d7d0fd61fbc005865f0012316c01f802b007a317a015cc7b18fe2f040158c36807f008c03b94a925e100f600383fb000a43bc62c800b0c66001c1fd801f000a00740048c5b0046197c278898f124a03745dd8acb0056176c619401d807a0042005c03d002200fc00e4007800e002c01fc6fd000900f614c8401001500ee34686ed009900ce218803280731bac01340378e6e1bf48f240338d1a0a7a004c6fd001100c600082bc8057109c01b40298efe0012008c01100662d62008c00d00210096014802518ad00a60008ca9001e00345c383fd1a1100960008f4680270e0c0818013076900863a08020803b001c1fd801c8013200c3e490ed001200041cc85b701761d1c08480390ac1007600e800918a90076007800700120ffc200800d16ed001e0048001194e00a400688030fde00040038025184d002e00081ff16d1001e00e8009000e1f5c000802b179e002c04d402b810a0012003c8090bd6200c3f787cb1036202c0008cbf0c66003461587db000e2b8404d84252012326a00ec00114be32c2004c009000200ac56e802b06ee00c48768009001a052c0008005003a07fc0428b69179e0e642db82f522e62304650402b80120ddc018800d029643b400083fb0802001400e8b5915960e6404285b705ea2eec8b988c1189d00a600f800f000200aa00fc0010479002600080290012189c000887f04364f7c1a7801f143607e4073810103a601ec01d8829132d00ee0fc8326803f007c43f834f27be086c0048001021e0e341b280e704ce1b440f881f70ac5007e43f93df0436002431385d10a1e09540fc81f11436074c8ed8166802300041048b728013189c0008a5f260a0ddc08b94d710061fb443f821b001a004400285b710de52ec24f801f03260022008d173002100e68778d7d2a46))) (q (ReplayFast.packedGroup 2 0x6400580150022008c01380250dd60082001c00500062624014801c80072514000801f0032004c0058017000e0094346802d042605e400780110dda00bc3a4870928160b8c001402f962210bc686402d829e0092014c01900160bb439e9394803f004c00580170d5600540028011071e00dc17693a70a62) (q (ReplayFast.packedGroup 1 0x1d2400287df0036527a003c0050016000c00680190fbe004c00b86ab18b61f6c00e802301e2527a002c003001a007c009802b0006003400f896308c6) (ReplayFast.packedGroup 0 0x8031000632ac00480ee8007001c001800d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40029 : (runProg 6 (evenMask 217) (s40029,get4 s40029 0) p40029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h95 h100 h109 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7337,(R u1 Z4 1)⟩,⟨Z768,Z4310,Z768,Z768⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5273,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u109 Z2323 109),Z6615,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z4587,Z942,Z942⟩,⟨(R u65 Z1695 65),(R Z5397 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),Z6807,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z3707,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1072,Z4988,Z1072,Z1072⟩,⟨Z1962,(R (R Z5587 u36 36) u100 100),Z1962,Z1962⟩,⟨Z2719,Z6914,Z2719,Z2719⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z3878,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1210,(R (R Z5128 u36 36) u100 100),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z5713,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2884,Z7101,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3235 u31 31) u64 64),Z7504,(R u65 Z24 65)⟩,⟨(R Z806 u76 76),Z4408,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5311,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6727,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z288,Z3546,Z288,Z288⟩,⟨Z974,Z4908,Z974,Z974⟩,⟨(R Z1760 u100 100),(R (R Z5443 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2576,Z6831,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z427 65),Z3760,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1101 u54 54),Z5016,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1992 7),Z5621,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,Z6951,Z2761,Z2761⟩⟩,⟨⟨Z646,Z4083,Z646,Z646⟩,⟨Z1230,(R Z5159 u114 114),Z1230,Z1230⟩,⟨Z2177,Z5783,Z2177,Z2177⟩,⟨Z2923,Z7195,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7585,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z4472 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u95 Z1585 95),Z5342,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u109 Z2428 109),Z6751,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 Z312 7),Z3591,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z990 28),Z4932,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1814 u100 100),Z5476,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z6872,Z2642,Z2642⟩⟩,⟨⟨Z484,Z3800,Z484,Z484⟩,⟨(R u7 Z1135 7),(R (R Z5061 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R (R Z5660 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2827,Z7010,Z2827,Z2827⟩⟩,⟨⟨Z682,Z4172,Z682,Z682⟩,⟨(R u121 Z1274 121),Z5199,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,(R Z5853 u114 114),Z2216,Z2216⟩,⟨(R u57 Z2945 57),Z7233,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,Z7850,(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R (R Z4499 u36 36) u100 100),Z902,Z902⟩,⟨(R u95 Z1605 95),Z5363,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2459,Z6786,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z330 71),Z3651,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1022 u92 92),(R Z4960 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u109 Z1914 109),(R (R Z5527 u36 36) u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩⟩,⟨⟨(R Z540 u76 76),Z3830,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1184,(R Z5082 u114 114),Z1184,Z1184⟩,⟨(R Z2078 u100 100),(R (R Z5688 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2856,Z7056,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z716 7),(R Z4231 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5243,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2237,Z6207,Z2237,Z2237⟩,⟨(R u57 Z3030 57),Z7284,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7399,(R u1 Z12 1)⟩,⟨(R u12 Z775 12),(R (R Z4323 u36 36) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5282,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u109 Z2332 109),Z6679,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z950,Z4607,Z950,Z950⟩,⟨(R u65 Z1703 65),(R Z5404 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z6813,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z3713,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R (R Z4993 u36 36) u100 100),Z1076,Z1076⟩,⟨Z1971,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1971,Z1971⟩,⟨(R Z2741 u54 54),Z6920,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z3882,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1217,(R (R Z5133 u36 36) u100 100),Z1217,Z1217⟩,⟨Z2136,(R Z5738 u114 114),Z2136,Z2136⟩,⟨(R (R Z2899 u54 54) u64 64),Z7113,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z3256 95),Z7510,(R u65 Z28 65)⟩,⟨Z811,(R (R Z4421 u36 36) u100 100),Z811,Z811⟩,⟨(R u62 Z1510 62),Z5320,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),Z6734,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z293,Z3563,Z293,Z293⟩,⟨(R u28 Z978 28),Z4914,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5448 u36 36) u100 100) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2586 u54 54),Z6835,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨Z1108,(R Z5023 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5639 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z6958,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z657,Z4107,Z657,Z657⟩,⟨Z1234,(R Z5178 u114 114),Z1234,Z1234⟩,⟨(R Z2187 u122 122),Z5801,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2929 u128 128),Z7200,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z7615,(R u65 Z62 65)⟩,⟨Z873,(R (R Z4478 u36 36) u100 100),Z873,Z873⟩,⟨(R u95 Z1590 95),Z5348,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2432,Z6757,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z317 7),Z3615,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1002,Z4939,Z1002,Z1002⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨Z2646,Z6878,Z2646,Z2646⟩⟩,⟨⟨(R Z488 u76 76),Z3806,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u7 Z1148 7),Z5066,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),(R (R (R Z5666 u36 36) u100 100) u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2836,Z7025,Z2836,Z2836⟩⟩,⟨⟨Z691,Z4192,Z691,Z691⟩,⟨(R u121 Z1280 121),Z5204,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z5859 u114 114),Z2221,Z2221⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z912 u114 114),(R (R Z4503 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5372,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6790,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z334,Z3670,Z334,Z334⟩,⟨Z1041,Z4972,Z1041,Z1041⟩,⟨Z1928,Z5537,Z1928,Z1928⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨Z545,Z3837,Z545,Z545⟩,⟨Z1193,(R (R Z5090 u36 36) u100 100),Z1193,Z1193⟩,⟨(R Z2082 u100 100),(R (R (R Z5693 u36 36) u100 100) u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2862,Z7069,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z736 71),Z4244,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1367 u31 31),(R (R Z5251 u36 36) u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2241,Z6299,Z2241,Z2241⟩,⟨(R u57 Z3034 57),Z7290,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z3183 62),Z7411,(R u1 Z16 1)⟩,⟨Z787,Z4366,Z787,Z787⟩,⟨Z1464,(R Z5298 u114 114),Z1464,Z1464⟩,⟨(R (R u109 Z2342 109) u125 125),Z6716,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨Z966,(R Z4691 u114 114),Z966,Z966⟩,⟨Z1720,Z5409,Z1720,Z1720⟩,⟨(R u57 Z2515 57),Z6817,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨Z1081,(R (R Z4998 u36 36) u100 100),Z1081,Z1081⟩,⟨Z1975,(R (R Z5597 u36 36) u100 100),Z1975,Z1975⟩,⟨Z2746,Z6931,Z2746,Z2746⟩⟩,⟨⟨Z602,(R (R Z3927 u36 36) u100 100),Z602,Z602⟩,⟨Z1222,Z5139,Z1222,Z1222⟩,⟨Z2160,Z5770,Z2160,Z2160⟩,⟨Z2905,Z7146,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z7547,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z1518 62),Z5327,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2406,Z6740,Z2406,Z2406⟩⟩,⟨⟨Z297,Z3569,Z297,Z297⟩,⟨Z982,Z4922,Z982,Z982⟩,⟨(R Z1788 u36 36),(R (R Z5453 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2623,Z6858,Z2623,Z2623⟩⟩,⟨⟨(R u12 Z452 12),Z3782,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1121,(R Z5042 u114 114),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z5646,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2806 126),Z6975,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z669,Z4123,Z669,Z669⟩,⟨(R u57 Z1248 57),Z5189,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5838 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2936 57),Z7204,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,Z7632,(R u65 Z66 65)⟩,⟨Z882,(R (R Z4488 u36 36) u100 100),Z882,Z882⟩,⟨(R u95 Z1595 95),(R (R Z5353 u36 36) u100 100),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u109 Z2438 109),Z6761,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 Z321 71),Z3632,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1009,Z4943,Z1009,Z1009⟩,⟨(R Z1897 u45 45),Z5505,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩⟩,⟨⟨(R Z492 u76 76),Z3821,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u71 Z1165 71),Z5070,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R (R Z5671 u36 36) u100 100),Z2058,Z2058⟩,⟨Z2848,Z7040,Z2848,Z2848⟩⟩,⟨⟨(R Z701 u94 94),Z4203,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1299 28),Z5217,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2225,Z6031,Z2225,Z2225⟩,⟨(R u121 Z2962 121),Z7269,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3455,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z916 u114 114),(R (R Z4511 u36 36) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u1 Z1663 1),Z5378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6794,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z338 7),Z3675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z4978,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5566 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2689 u36 36),Z6904,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u12 Z551 12),Z3861,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1199,Z5112,Z1199,Z1199⟩,⟨(R u57 Z2093 57),(R (R Z5698 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2868,Z7079,Z2868,Z2868⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4262,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1384 95),(R (R Z5255 u36 36) u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u12 Z2249 12),Z6331,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7295,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7490,(R u65 Z20 65)⟩,⟨Z799,Z4383,Z799,Z799⟩,⟨Z1472,Z5303,Z1472,Z1472⟩,⟨(R (R u109 Z2347 109) u125 125),Z6720,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z269,Z3531,Z269,Z269⟩,⟨Z970,Z4712,Z970,Z970⟩,⟨(R Z1735 u36 36),(R (R Z5419 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),Z6824,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,Z5007,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2752,Z6938,Z2752,Z2752⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4073 u36 36) u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1226,Z5147,Z1226,Z1226⟩,⟨Z2164,(R Z5778 u114 114),Z2164,Z2164⟩,⟨Z2911,Z7158,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7576,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4467,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u95 Z1581 95),(R Z5334 u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2423 u45 45),Z6747,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 Z305 7),Z3581,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z986,Z4926,Z986,Z986⟩,⟨Z1802,Z5466,Z1802,Z1802⟩,⟨Z2633,Z6865,Z2633,Z2633⟩⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,⟨(R Z1127 u94 94),Z5053,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6980,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4142 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u121 Z1265 121),Z5195,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z5844,Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z7222,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,Z7822,(R u65 Z70 65)⟩,⟨Z891,(R (R Z4494 u36 36) u100 100),Z891,Z891⟩,⟨(R u95 Z1601 95),(R (R Z5358 u36 36) u100 100),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2443 109),Z6767,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u71 Z326 71),Z3644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1018 u92 92),Z4949,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u109 Z1905 109),(R (R Z5522 u36 36) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2658,Z6889,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z503 12),Z3826,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5076 u36 36) u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2071,(R (R Z5676 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2852,Z7049,Z2852,Z2852⟩⟩,⟨⟨Z705,(R (R Z4208 u36 36) u100 100),Z705,Z705⟩,⟨Z1313,(R (R Z5223 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2233,Z6115,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7274,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3489,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z935,Z4543,Z935,Z935⟩,⟨(R u1 Z1675 1),(R Z5384 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2491,Z6801,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z343 7),Z3690,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1058,Z4982,Z1058,Z1058⟩,⟨Z1953,(R Z5574 u114 114),Z1953,Z1953⟩,⟨Z2699,Z6910,Z2699,Z2699⟩⟩,⟨⟨(R u12 Z555 12),Z3874,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1206,(R Z5121 u114 114),Z1206,Z1206⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5704 u36 36) u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2875,Z7087,Z2875,Z2875⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4268 u36 36) u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u28 Z1396 28),Z5264,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u124 Z2274 124),Z6471,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3058 121),Z7326,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7377,(R u1 Z5 1)⟩,⟨(R u12 Z770 12),Z4311,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u28 Z1405 28),Z5276,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u109 Z2325 109),Z6619,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3501,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4594,Z943,Z943⟩,⟨(R u65 Z1698 65),Z5399,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z6810,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3708,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1073,Z4990,Z1073,Z1073⟩,⟨Z1965,(R (R Z5588 u36 36) u100 100),Z1965,Z1965⟩,⟨Z2735,Z6916,Z2735,Z2735⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z3879,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1212,(R (R Z5129 u36 36) u100 100),Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z5716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2885,Z7107,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3237 u31 31),Z7506,(R u65 Z25 65)⟩,⟨(R Z807 u76 76),Z4412,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u62 Z1504 62),(R (R Z5315 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2386 126),Z6731,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z289,Z3547,Z289,Z289⟩,⟨(R u28 Z975 28),(R (R Z4909 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5444 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2581 u54 54),Z6832,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u65 Z428 65),Z3761,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1102 u54 54),Z5017,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1993 7),(R Z5632 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨Z652,Z4084,Z652,Z652⟩,⟨Z1231,Z5162,Z1231,Z1231⟩,⟨Z2180,Z5785,Z2180,Z2180⟩,⟨(R Z2925 u128 128),Z7197,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z7586,(R u1 Z41 1)⟩,⟨Z859,(R (R Z4474 u36 36) u100 100),Z859,Z859⟩,⟨(R u95 Z1586 95),Z5345,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u109 Z2429 109),Z6752,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z314 7),Z3594,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z997,Z4933,Z997,Z997⟩,⟨(R Z1815 u100 100),Z5477,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,Z6874,Z2643,Z2643⟩⟩,⟨⟨Z485,Z3801,Z485,Z485⟩,⟨(R u7 Z1139 7),Z5062,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R (R Z5662 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2829,Z7016,Z2829,Z2829⟩⟩,⟨⟨Z683,Z4176,Z683,Z683⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,(R Z5854 u114 114),Z2217,Z2217⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z904,(R (R Z4500 u36 36) u100 100),Z904,Z904⟩,⟨Z1606,(R Z5367 u114 114),Z1606,Z1606⟩,⟨Z2463,Z6787,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z331 71),Z3661,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨Z1920,(R (R Z5528 u36 36) u100 100),Z1920,Z1920⟩,⟨Z2663,Z6896,Z2663,Z2663⟩⟩,⟨⟨(R Z541 u76 76),Z3831,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1187,Z5083,Z1187,Z1187⟩,⟨(R Z2079 u100 100),(R (R Z5689 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2858,Z7060,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z720 7),Z4233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5247 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2238,Z6215,Z2238,Z2238⟩,⟨(R u57 Z3031 57),Z7286,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 (R u57 Z3125 57) 62),Z7403,(R u1 Z13 1)⟩,⟨(R u12 Z776 12),(R (R Z4324 u36 36) u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R u28 Z1416 28) u60 60),(R Z5292 u114 114),(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨(R u109 Z2334 109),Z6713,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3517,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,(R Z4651 u114 114),Z952,Z952⟩,⟨(R u65 Z1704 65),(R Z5405 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6814,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z368 71),Z3715,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,(R (R Z4995 u36 36) u100 100),Z1077,Z1077⟩,⟨Z1972,(R (R Z5593 u36 36) u100 100),Z1972,Z1972⟩,⟨(R Z2743 u54 54),Z6924,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z3883,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1219,(R (R Z5134 u36 36) u100 100),Z1219,Z1219⟩,⟨Z2145,(R Z5739 u114 114),Z2145,Z2145⟩,⟨(R (R Z2900 u54 54) u64 64),Z7117,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z3257 95),Z7514,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z4422 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 Z1513 62),(R Z5321 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2393 126),Z6735,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z294,Z3564,Z294,Z294⟩,⟨(R u28 Z979 28),(R Z4915 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1765,(R (R Z5449 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2613,Z6837,Z2613,Z2613⟩⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨Z1114,Z5025,Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5640 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),Z6959,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z660,Z4111,Z660,Z660⟩,⟨Z1235,(R Z5179 u114 114),Z1235,Z1235⟩,⟨(R Z2188 u122 122),(R Z5802 u114 114),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2930 u128 128),Z7201,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,Z7621,(R u65 Z63 65)⟩,⟨Z875,(R (R Z4480 u36 36) u100 100),Z875,Z875⟩,⟨(R u95 Z1591 95),Z5349,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2433,Z6758,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z318 71),Z3617,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1003,(R (R Z4940 u36 36) u100 100),Z1003,Z1003⟩,⟨(R Z1893 u45 45),Z5493,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2647,Z6880,Z2647,Z2647⟩⟩,⟨⟨(R Z489 u76 76),Z3808,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5067 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2840,Z7026,Z2840,Z2840⟩⟩,⟨⟨Z693,Z4195,Z693,Z693⟩,⟨Z1288,Z5205,Z1288,Z1288⟩,⟨Z2222,Z5979,Z2222,Z2222⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u114 114),(R (R Z4504 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u95 Z1640 95),Z5373,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6791,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3671,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,(R Z4973 u114 114),Z1044,Z1044⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨Z2667,Z6900,Z2667,Z2667⟩⟩,⟨⟨(R u12 Z547 12),Z3839,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1195,(R (R Z5103 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2083,(R (R (R Z5694 u36 36) u100 100) u114 114),Z2083,Z2083⟩,⟨Z2863,Z7070,Z2863,Z2863⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4251,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1378 95),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2242,Z6305,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7291,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 Z3190 62),Z7417,(R u1 Z17 1)⟩,⟨Z788,Z4371,Z788,Z788⟩,⟨(R Z1469 u31 31),(R Z5299 u114 114),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6717,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨Z265,Z3525,Z265,Z265⟩,⟨Z967,Z4694,Z967,Z967⟩,⟨Z1729,Z5411,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6818,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z387,Z3722,Z387,Z387⟩,⟨Z1082,(R (R Z4999 u36 36) u100 100),Z1082,Z1082⟩,⟨Z1976,Z5599,Z1976,Z1976⟩,⟨Z2748,Z6932,Z2748,Z2748⟩⟩,⟨⟨(R Z625 u45 45),Z4055,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1223,Z5141,Z1223,Z1223⟩,⟨(R Z2161 u46 46),(R Z5774 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2907,Z7147,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,Z7551,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4443,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u62 Z1519 62),(R (R Z5328 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2407,Z6743,Z2407,Z2407⟩⟩,⟨⟨Z298,Z3570,Z298,Z298⟩,⟨Z983,Z4923,Z983,Z983⟩,⟨(R Z1789 u36 36),(R Z5458 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2629,Z6859,Z2629,Z2629⟩⟩,⟨⟨(R u12 Z453 12),Z3783,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1123 u94 94),(R Z5043 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z5649,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2807 126),Z6976,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4126,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u57 Z1251 57),Z5191,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2200,(R Z5839 u114 114),Z2200,Z2200⟩,⟨(R u57 Z2938 57),Z7207,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z7641,(R u65 Z67 65)⟩,⟨Z884,(R (R (R Z4490 u36 36) u100 100) u114 114),Z884,Z884⟩,⟨(R u95 Z1597 95),(R (R Z5354 u36 36) u100 100),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u109 Z2439 109),Z6762,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u71 Z322 71),Z3633,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1012,(R Z4946 u114 114),Z1012,Z1012⟩,⟨(R u109 Z1899 109),(R (R Z5509 u36 36) u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2655,Z6886,Z2655,Z2655⟩⟩,⟨⟨Z493,Z3823,Z493,Z493⟩,⟨(R u71 Z1167 71),Z5072,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R (R Z5673 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2849,Z7045,Z2849,Z2849⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4205 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1300 28),Z5218,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2226,Z6071,Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z7270,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3456,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z917,(R (R Z4512 u36 36) u100 100),Z917,Z917⟩,⟨(R u1 Z1666 1),Z5379,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6795,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z340 7),Z3677,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,(R (R Z4979 u36 36) u100 100),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z5567,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2690 u36 36) u60 60),Z6905,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z3866,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1200,(R (R Z5115 u36 36) u100 100),Z1200,Z1200⟩,⟨(R u57 Z2097 57),(R (R Z5699 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2872,Z7081,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4265 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1386 95),(R (R Z5257 u36 36) u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u12 Z2255 12),Z6407,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3055 121),Z7299,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z7496,(R u65 Z21 65)⟩,⟨Z800,Z4395,Z800,Z800⟩,⟨(R u95 Z1484 95),Z5304,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6723,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z270,Z3533,Z270,Z270⟩,⟨Z971,Z4719,Z971,Z971⟩,⟨Z1743,(R Z5425 u114 114),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6825,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3757,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1093,Z5008,Z1093,Z1093⟩,⟨(R u7 Z1986 7),(R Z5611 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2755,Z6946,Z2755,Z2755⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4074 u36 36) u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1227,(R Z5151 u114 114),Z1227,Z1227⟩,⟨Z2166,Z5779,Z2166,Z2166⟩,⟨Z2916,Z7188,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z7580,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z4469 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u95 Z1582 95),Z5337,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2425 u45 45),Z6748,(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨(R u7 Z308 7),Z3583,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z987 28),Z4927,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1805,(R Z5467 u114 114),Z1805,Z1805⟩,⟨Z2634,Z6866,Z2634,Z2634⟩⟩,⟨⟨Z473,Z3789,Z473,Z473⟩,⟨(R Z1128 u94 94),Z5057,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2821 u114 114),Z6981,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4144 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u121 Z1268 121),(R (R Z5196 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z5846,Z2212,Z2212⟩,⟨(R u57 Z2942 57),Z7223,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,Z7824,(R u65 Z71 65)⟩,⟨Z892,(R (R Z4495 u36 36) u100 100),Z892,Z892⟩,⟨(R u95 Z1602 95),(R (R Z5359 u36 36) u100 100),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨Z2444,Z6779,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z327 71),Z3645,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1019,Z4951,Z1019,Z1019⟩,⟨(R u109 Z1908 109),(R (R Z5523 u36 36) u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2659,Z6890,Z2659,Z2659⟩⟩,⟨⟨Z519,Z3827,Z519,Z519⟩,⟨(R u71 Z1174 71),Z5078,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R (R Z5677 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2853,Z7052,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z707 7),Z4211,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1322,(R Z5229 u114 114),Z1322,Z1322⟩,⟨Z2234,Z6139,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7275,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3491,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z938,Z4563,Z938,Z938⟩,⟨(R u65 Z1689 65),Z5385,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6803,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z344 7),Z3691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1060,(R Z4985 u114 114),Z1060,Z1060⟩,⟨Z1956,(R Z5576 u114 114),Z1956,Z1956⟩,⟨(R u124 Z2701 124),Z6911,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z3875,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1207,Z5122,Z1207,Z1207⟩,⟨(R u121 Z2117 121),(R (R Z5706 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2876,Z7088,Z2876,Z2876⟩⟩,⟨⟨Z758,Z4276,Z758,Z758⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5267,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u124 Z2280 124),Z6603,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u121 Z3059 121),Z7332,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7387,(R u1 Z6 1)⟩,⟨(R u12 Z771 12),(R (R Z4321 u36 36) u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5280,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u109 Z2326 109),Z6623,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3503,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,(R Z4598 u114 114),Z945,Z945⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),Z6811,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z3710,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1074,(R (R Z4991 u36 36) u100 100),Z1074,Z1074⟩,⟨Z1966,(R (R Z5589 u36 36) u100 100),Z1966,Z1966⟩,⟨Z2738,Z6918,Z2738,Z2738⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z3880,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1213,(R (R Z5131 u36 36) u100 100),Z1213,Z1213⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5721,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2888,Z7110,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3254,Z7507,(R u65 Z26 65)⟩,⟨(R Z809 u76 76),Z4419,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u62 Z1507 62),Z5317,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2388 126),Z6732,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z290,Z3550,Z290,Z290⟩,⟨Z976,Z4910,Z976,Z976⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5445 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2582 u54 54),Z6833,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u65 Z430 65),Z3762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1103,Z5018,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5634,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),Z6953,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z653,Z4095,Z653,Z653⟩,⟨Z1232,(R Z5172 u114 114),Z1232,Z1232⟩,⟨(R Z2183 u122 122),Z5787,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2926 u128 128),Z7198,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7587,(R u1 Z42 1)⟩,⟨Z864,(R (R Z4475 u36 36) u100 100),Z864,Z864⟩,⟨(R u95 Z1588 95),(R Z5346 u114 114),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u109 Z2430 109),Z6753,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u7 Z315 7),Z3613,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z999,Z4936,Z999,Z999⟩,⟨(R Z1816 u100 100),Z5478,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,Z6875,Z2644,Z2644⟩⟩,⟨⟨Z486,Z3803,Z486,Z486⟩,⟨(R u7 Z1141 7),Z5063,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R (R Z5663 u36 36) u100 100),Z2044,Z2044⟩,⟨Z2830,Z7021,Z2830,Z2830⟩⟩,⟨⟨Z685,Z4177,Z685,Z685⟩,⟨(R u121 Z1277 121),(R Z5202 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z5856 u114 114),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R (R Z4501 u36 36) u100 100),Z907,Z907⟩,⟨(R u28 Z1617 28),Z5368,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2472,Z6788,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z332 71),Z3663,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z4966,Z1032,Z1032⟩,⟨Z1924,(R (R Z5529 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2664,Z6897,Z2664,Z2664⟩⟩,⟨⟨(R Z543 u76 76),Z3833,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1189,Z5085,Z1189,Z1189⟩,⟨Z2080,(R (R Z5690 u36 36) u100 100),Z2080,Z2080⟩,⟨Z2859,Z7065,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z723 7),Z4239,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1341,(R (R Z5248 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2239,Z6247,Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7287,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 (R u57 Z3129 57) 62),Z7404,(R u1 Z14 1)⟩,⟨(R u12 Z777 12),Z4334,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u109 Z2336 109),Z6714,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3519,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R Z4679 u114 114),Z958,Z958⟩,⟨Z1706,(R Z5407 u114 114),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6815,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3716,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1078,(R (R (R Z4996 u36 36) u100 100) u114 114),Z1078,Z1078⟩,⟨Z1973,(R (R Z5594 u36 36) u100 100),Z1973,Z1973⟩,⟨(R Z2744 u54 54),Z6925,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u12 Z568 12),Z3884,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1220,(R (R Z5135 u36 36) u100 100),Z1220,Z1220⟩,⟨(R Z2157 u46 46),(R Z5742 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7120,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3258 u125 125) u128 128),Z7516,(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z4423 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u62 Z1515 62),Z5322,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2394 126),Z6736,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z295,Z3566,Z295,Z295⟩,⟨Z980,Z4917,Z980,Z980⟩,⟨Z1779,(R (R Z5450 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2619,Z6838,Z2619,Z2619⟩⟩,⟨⟨(R u12 Z444 12),Z3778,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1115,(R Z5036 u114 114),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z5642 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z6965,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z663,Z4112,Z663,Z663⟩,⟨(R u57 Z1239 57),(R Z5180 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5803 u114 114),Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z7202,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z7624,(R u65 Z64 65)⟩,⟨Z877,(R (R Z4486 u36 36) u100 100),Z877,Z877⟩,⟨(R u95 Z1592 95),Z5351,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2434,Z6759,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z319 71),Z3619,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1006,Z4941,Z1006,Z1006⟩,⟨Z1894,(R Z5495 u114 114),Z1894,Z1894⟩,⟨Z2649,Z6883,Z2649,Z2649⟩⟩,⟨⟨(R Z490 u76 76),Z3809,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u71 Z1161 71),Z5068,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,(R (R Z5668 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2846,Z7038,Z2846,Z2846⟩⟩,⟨⟨Z696,Z4199,Z696,Z696⟩,⟨(R u28 Z1290 28),Z5207,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2223,Z6011,Z2223,Z2223⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3449,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z914 u114 114),(R (R Z4509 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5376 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z6792,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3672,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1046,Z4974,Z1046,Z1046⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨Z2670,Z6902,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z548 12),Z3840,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1196,Z5105,Z1196,Z1196⟩,⟨(R u57 Z2086 57),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,Z7074,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z740 71),Z4254,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1379 95),(R (R Z5253 u36 36) u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2243,Z6307,Z2243,Z2243⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7293,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7428,(R u1 Z18 1)⟩,⟨Z794,(R (R Z4374 u36 36) u100 100),Z794,Z794⟩,⟨(R Z1470 u31 31),(R Z5300 u114 114),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6718,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨Z267,Z3527,Z267,Z267⟩,⟨Z968,Z4698,Z968,Z968⟩,⟨Z1732,Z5414,Z1732,Z1732⟩,⟨(R u121 Z2544 121),Z6821,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3750,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1084,(R (R Z5001 u36 36) u100 100),Z1084,Z1084⟩,⟨Z1977,(R Z5602 u114 114),Z1977,Z1977⟩,⟨Z2749,Z6933,Z2749,Z2749⟩⟩,⟨⟨(R u109 Z629 109),Z4060,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1224,(R Z5142 u114 114),Z1224,Z1224⟩,⟨(R Z2162 u46 46),(R Z5775 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2908,Z7149,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z7560,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4447 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u62 Z1520 62),Z5330,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,Z6744,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z302 7),Z3572,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z984 28),Z4924,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1790 u36 36),Z5460,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2630,Z6862,Z2630,Z2630⟩⟩,⟨⟨(R u12 Z456 12),Z3784,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1124 u94 94),(R Z5046 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2812 126),Z6977,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z675 u46 46),Z4130,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u57 Z1253 57),Z5193,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2206,(R Z5840 u114 114),Z2206,Z2206⟩,⟨(R u57 Z2939 57),Z7219,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,Z7673,(R u65 Z68 65)⟩,⟨Z885,(R (R (R Z4491 u36 36) u100 100) u114 114),Z885,Z885⟩,⟨(R u95 Z1598 95),(R (R Z5356 u36 36) u100 100),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u109 Z2440 109),Z6763,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 Z324 71),Z3635,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1015,Z4947,Z1015,Z1015⟩,⟨(R u109 Z1902 109),(R Z5515 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2656,Z6887,Z2656,Z2656⟩⟩,⟨⟨(R u12 Z496 12),Z3824,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5074,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2064,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2064,Z2064⟩,⟨Z2850,Z7046,Z2850,Z2850⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4206 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1302 28),Z5221,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2230,Z6079,Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7271,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3458,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z926,(R Z4531 u114 114),Z926,Z926⟩,⟨(R u1 Z1668 1),Z5381,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,Z6798,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z341 7),Z3679,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,Z4980,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),Z5569,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2691 u36 36) u60 60),Z6906,(R (R Z2691 u36 36) u60 60),(R (R Z2691 u36 36) u60 60)⟩⟩,⟨⟨(R u12 Z553 12),Z3868,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1203,Z5118,Z1203,Z1203⟩,⟨(R u57 Z2099 57),(R (R Z5701 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2873,Z7083,Z2873,Z2873⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4266 u36 36) u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1391 u92 92),(R Z5262 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,Z6419,Z2269,Z2269⟩,⟨(R u121 Z3056 121),Z7308,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3233 u31 31) u64 64),Z7498,(R u65 Z22 65)⟩,⟨Z804,(R Z4399 u114 114),Z804,Z804⟩,⟨(R u95 Z1485 95),Z5306,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6725,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨Z284,Z3534,Z284,Z284⟩,⟨(R u28 Z972 28),Z4904,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1756,(R (R Z5431 u36 36) u100 100),Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z6827,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3758,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1098 u54 54),Z5011,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1987 7),Z5613,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z6947,Z2757,Z2757⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4075 u36 36) u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1228,Z5152,Z1228,Z1228⟩,⟨Z2173,Z5780,Z2173,Z2173⟩,⟨Z2917,Z7189,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7582,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z4470 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u95 Z1583 95),Z5339,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2426,Z6749,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z309 7),Z3585,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z988 28),Z4928,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1808,Z5469,Z1808,Z1808⟩,⟨Z2635,Z6868,Z2635,Z2635⟩⟩,⟨⟨Z476,Z3795,Z476,Z476⟩,⟨Z1129,Z5059,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5658 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6986,Z2825,Z2825⟩⟩,⟨⟨Z679,(R Z4167 u114 114),Z679,Z679⟩,⟨(R u121 Z1270 121),Z5197,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z5849,Z2213,Z2213⟩,⟨(R u57 Z2943 57),Z7224,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨Z87,Z3388,Z7831,Z87⟩,⟨Z895,(R (R Z4496 u36 36) u100 100),Z895,Z895⟩,⟨(R u95 Z1603 95),(R (R Z5360 u36 36) u100 100),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2452,Z6780,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z328 71),Z3647,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1020 u92 92),(R (R Z4954 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1909,(R (R Z5525 u36 36) u100 100),Z1909,Z1909⟩,⟨Z2660,Z6893,Z2660,Z2660⟩⟩,⟨⟨Z535,Z3828,Z535,Z535⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5079,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2076,(R (R Z5679 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2854,Z7054,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z710 7),Z4215,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5235 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2235,Z6175,Z2235,Z2235⟩,⟨Z3018,Z7278,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3495,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z940,(R Z4567 u114 114),Z940,Z940⟩,⟨(R u65 Z1692 65),Z5386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6804,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z361 71),Z3694,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,Z4986,Z1067,Z1067⟩,⟨Z1960,Z5577,Z1960,Z1960⟩,⟨(R u124 Z2710 124),Z6912,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u12 Z557 12),Z3876,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1208,Z5126,Z1208,Z1208⟩,⟨(R u121 Z2119 121),(R Z5711 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2877,Z7090,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z764 12),Z4278,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u28 Z1399 28),(R Z5271 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6607,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z3060 121),Z7335,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7398,(R u1 Z7 1)⟩,⟨Z774,(R (R Z4322 u36 36) u100 100),Z774,Z774⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5281,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u109 Z2330 109),Z6635,(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3505,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,Z4602,Z947,Z947⟩,⟨(R u65 Z1701 65),(R Z5403 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z6812,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z3712,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1075,(R (R Z4992 u36 36) u100 100),Z1075,Z1075⟩,⟨Z1969,(R (R Z5591 u36 36) u100 100),Z1969,Z1969⟩,⟨(R Z2740 u54 54),Z6919,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u12 Z564 12),Z3881,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1215,(R (R (R Z5132 u36 36) u100 100) u114 114),Z1215,Z1215⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5734,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2897,Z7112,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u95 Z3255 95),Z7509,(R u65 Z27 65)⟩,⟨(R Z810 u76 76),Z4420,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u62 Z1509 62),Z5318,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),Z6733,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z291,Z3551,Z291,Z291⟩,⟨Z977,Z4911,Z977,Z977⟩,⟨(R Z1763 u114 114),(R (R Z5447 u36 36) u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2585 u54 54),Z6834,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1106,Z5020,Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5638 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),Z6957,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z654,(R Z4099 u114 114),Z654,Z654⟩,⟨Z1233,Z5175,Z1233,Z1233⟩,⟨(R Z2185 u122 122),Z5798,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2928 u128 128),Z7199,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z7607,(R u1 Z45 1)⟩,⟨Z871,(R (R Z4476 u36 36) u100 100),Z871,Z871⟩,⟨(R u95 Z1589 95),Z5347,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u109 Z2431 109),Z6756,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u7 Z316 7),Z3614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1000,Z4938,Z1000,Z1000⟩,⟨Z1817,(R Z5488 u114 114),Z1817,Z1817⟩,⟨Z2645,Z6877,Z2645,Z2645⟩⟩,⟨⟨(R Z487 u76 76),Z3805,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u7 Z1145 7),Z5064,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2050,(R (R Z5665 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2832,Z7022,Z2832,Z2832⟩⟩,⟨⟨Z689,Z4179,Z689,Z689⟩,⟨(R u121 Z1279 121),Z5203,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z5857 u114 114),Z2220,Z2220⟩,⟨(R u57 Z2948 57),Z7247,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,(R (R Z4502 u36 36) u100 100),Z911,Z911⟩,⟨(R u28 Z1623 28),Z5369,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6789,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z3665,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1038,(R (R Z4967 u36 36) u100 100),Z1038,Z1038⟩,⟨Z1925,(R (R Z5531 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2665,Z6898,Z2665,Z2665⟩⟩,⟨⟨(R Z544 u76 76),Z3835,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1191,Z5087,Z1191,Z1191⟩,⟨(R Z2081 u100 100),(R (R Z5692 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2860,Z7068,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z733 71),Z4243,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1349 28),(R (R Z5249 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,Z6271,Z2240,Z2240⟩,⟨(R u57 Z3033 57),Z7289,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R u57 Z3131 57) 62),Z7406,(R u1 Z15 1)⟩,⟨Z782,Z4350,Z782,Z782⟩,⟨Z1455,Z5294,Z1455,Z1455⟩,⟨(R u109 Z2339 109),Z6715,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3521,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z964,(R Z4683 u114 114),Z964,Z964⟩,⟨Z1712,Z5408,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6816,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3718,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,(R (R Z4997 u36 36) u100 100),Z1079,Z1079⟩,⟨Z1974,(R (R Z5595 u36 36) u100 100),Z1974,Z1974⟩,⟨Z2745,Z6926,Z2745,Z2745⟩⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,⟨Z1221,(R (R Z5137 u36 36) u100 100),Z1221,Z1221⟩,⟨(R Z2159 u46 46),Z5749,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7145,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7520,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4424 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u62 Z1516 62),Z5326,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z6737,Z2401,Z2401⟩⟩,⟨⟨Z296,Z3568,Z296,Z296⟩,⟨(R u28 Z981 28),Z4921,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1787 u36 36),(R (R Z5451 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2620,Z6857,Z2620,Z2620⟩⟩,⟨⟨Z450,Z3780,Z450,Z450⟩,⟨Z1118,Z5038,Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z5643,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2800 126),Z6968,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,⟨(R u57 Z1242 57),(R Z5182 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5804 u114 114),Z2194,Z2194⟩,⟨(R u57 Z2935 57),Z7203,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7627,(R u65 Z65 65)⟩,⟨Z879,(R (R Z4487 u36 36) u100 100),Z879,Z879⟩,⟨(R u95 Z1594 95),(R (R Z5352 u36 36) u100 100),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2435,Z6760,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z320 71),Z3620,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨(R Z1895 u45 45),(R Z5498 u114 114),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2651,Z6884,Z2651,Z2651⟩⟩,⟨⟨Z491,Z3818,Z491,Z491⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5069,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2055 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2847,Z7039,Z2847,Z2847⟩⟩,⟨⟨(R Z699 u94 94),Z4200,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1293,(R (R Z5210 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2224,Z6029,Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3454,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),(R (R Z4510 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1659,Z5377,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6793,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3674,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,Z4976,Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),Z5556,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2679,Z6903,Z2679,Z2679⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z3854,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1197,Z5111,Z1197,Z1197⟩,⟨(R u57 Z2091 57),(R (R (R Z5697 u36 36) u100 100) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2865,Z7075,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z742 71),Z4260,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1381,(R (R Z5254 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u12 Z2246 12),Z6319,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7294,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3207 126),Z7442,(R u65 Z19 65)⟩,⟨Z798,(R (R Z4376 u36 36) u100 100),Z798,Z798⟩,⟨(R Z1471 u31 31),(R Z5302 u114 114),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6719,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨Z268,Z3530,Z268,Z268⟩,⟨Z969,Z4711,Z969,Z969⟩,⟨(R Z1734 u36 36),Z5416,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3754,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1087,(R Z5006 u114 114),Z1087,Z1087⟩,⟨(R u7 Z1981 7),Z5604,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2751,Z6934,Z2751,Z2751⟩⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,⟨Z1225,Z5144,Z1225,Z1225⟩,⟨Z2163,(R Z5776 u114 114),Z2163,Z2163⟩,⟨Z2910,Z7151,Z2910,Z2910⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z7567,Z35⟩,⟨(R u65 Z847 65),Z4455,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u95 Z1580 95),Z5331,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2411,Z6745,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z304 7),Z3574,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z985 28),(R (R Z4925 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,⟨Z2632,Z6864,Z2632,Z2632⟩⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,⟨(R Z1126 u94 94),Z5047,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5654 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2813 126),Z6979,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z676 u46 46),Z4138,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u57 Z1254 57),Z5194,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,(R Z5842 u114 114),Z2207,Z2207⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,Z7675,(R u65 Z69 65)⟩,⟨Z887,(R (R (R Z4492 u36 36) u100 100) u114 114),Z887,Z887⟩,⟨(R u95 Z1600 95),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 Z2441 109),Z6764,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u71 Z325 71),Z3642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1017 u92 92),Z4948,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1903,(R (R Z5521 u36 36) u100 100),Z1903,Z1903⟩,⟨Z2657,Z6888,Z2657,Z2657⟩⟩,⟨⟨(R u12 Z499 12),Z3825,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u71 Z1171 71),Z5075,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,(R (R Z5675 u36 36) u100 100),Z2070,Z2070⟩,⟨Z2851,Z7048,Z2851,Z2851⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4207 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1305,Z5222,Z1305,Z1305⟩,⟨Z2232,Z6103,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7273,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3469,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z932,Z4539,Z932,Z932⟩,⟨(R u1 Z1672 1),Z5383,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6800,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z3689,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1056,Z4981,Z1056,Z1056⟩,⟨Z1951,Z5571,Z1951,Z1951⟩,⟨(R u124 Z2697 124),Z6909,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z3873,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1205,Z5120,Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R (R Z5702 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2874,Z7084,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4267 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1395 28),Z5263,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u124 Z2271 124),Z6463,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z3057 121),Z7314,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3234 u31 31) u64 64),Z7499,(R u65 Z23 65)⟩,⟨(R Z805 u76 76),Z4407,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u95 Z1487 95),Z5309,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6726,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨Z287,Z3545,Z287,Z287⟩,⟨Z973,Z4905,Z973,Z973⟩,⟨(R (R Z1759 u100 100) u114 114),Z5436,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),Z6828,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u65 Z424 65),Z3759,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1100 u54 54),(R Z5015 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1990 7),(R Z5619 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z6948,Z2758,Z2758⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4076 u36 36) u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1229,Z5153,Z1229,Z1229⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨Z2920,Z7194,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3331,Z7584,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z4471 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u95 Z1584 95),(R (R Z5340 u36 36) u100 100),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2427 u45 45),Z6750,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u7 Z310 7),Z3589,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z989,(R Z4931 u114 114),Z989,Z989⟩,⟨(R Z1813 u100 100),(R Z5475 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,Z6869,Z2640,Z2640⟩⟩,⟨⟨Z483,Z3799,Z483,Z483⟩,⟨(R u7 Z1132 7),Z5060,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,(R (R Z5659 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2826,Z6990,Z2826,Z2826⟩⟩,⟨⟨Z680,Z4170,Z680,Z680⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z5851,Z2214,Z2214⟩,⟨(R u57 Z2944 57),Z7227,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z7847,Z88⟩,⟨Z901,(R (R Z4498 u36 36) u100 100),Z901,Z901⟩,⟨(R u95 Z1604 95),(R (R Z5362 u36 36) u100 100),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2454,Z6785,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z329 71),Z3649,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1021 u92 92),Z4955,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u109 Z1911 109),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2661,Z6894,Z2661,Z2661⟩⟩,⟨⟨Z538,Z3829,Z538,Z538⟩,⟨Z1182,Z5081,Z1182,Z1182⟩,⟨(R Z2077 u100 100),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2855,Z7055,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z714 7),Z4227,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5241 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2236,Z6203,Z2236,Z2236⟩,⟨(R u57 Z3029 57),Z7283,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨Z194,Z3498,Z194,Z194⟩,⟨Z941,Z4575,Z941,Z941⟩,⟨(R u65 Z1694 65),Z5389,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6806,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z362 71),Z3696,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1070,Z4987,Z1070,Z1070⟩,⟨Z1961,Z5583,Z1961,Z1961⟩,⟨(R (R Z2715 u100 100) u114 114),Z6913,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z3877,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1209,(R (R Z5127 u36 36) u100 100),Z1209,Z1209⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5712,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2878,Z7099,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z765 12),Z4309,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5272,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u109 Z2322 109),Z6611,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3105 124),Z7336,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40029 ok40029)
