import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24259 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950724448368) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 123157382692916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175202411205714526218) (lf 1080992560946430036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523800679) (lf 1044917584304865302) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 112160655638556) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 126456051843126) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103489670241091596) (lf 14430134419) (lf 14430134419)) (node (lf 3162407) (lf 8560262138778398425162) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 7527091329569755938856) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1080966173204283450) (lf 12550856883) (lf 12550856883)) (node (lf 17114587351) (lf 1103500667370799146) (lf 17114587351) (lf 17114587351)) (lf 3539307)) (node (node (lf 10537304204) (lf 819749695819005996) (lf 10537304204) (lf 10537304204)) (node (lf 140200686117051) (lf 123159664394326) (lf 140200686117051) (lf 140200686117051)) (node (lf 131957033582760) (lf 1044912086343483404) (lf 131957033582760) (lf 131957033582760)) (lf 12080701492))) (node (node (node (lf 1335443) (lf 6715389547731715719196) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 98962758074420) (lf 3288670217) (lf 3288670217)) (node (lf 5167947789) (lf 1053965465221365856) (lf 5167947789) (lf 5167947789)) (node (lf 2007277) (lf 891809487940616224) (lf 2007277) (lf 2007277))) (node (node (lf 7527046280383705464964) (lf 918820093944234012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1144014369366638646) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1103509461987557396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565)) (node (node (lf 12147990677) (lf 7896071247040891846696) (lf 12147990677) (lf 12147990677)) (node (lf 3691307031) (lf 8855355995265201438784) (lf 3691307031) (lf 3691307031)) (node (lf 1859683) (lf 1103500669115629636) (lf 1859683) (lf 1859683)) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 11543543852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371810785588751483038) (lf 983140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16175177901) (lf 8560262104693537964044) (lf 16175177901) (lf 16175177901)) (lf 12483387450))) (node (node (node (lf 11074084997) (lf 810733702887145500) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957384) (lf 8855446060660679245876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376005711) (lf 131949449314404) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 6494001601647080685604) (lf 3482023) (lf 3482023))) (node (node (lf 1302663) (lf 9371954881531346681884) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 9372026953419035902006) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 134701583253536) (lf 53332287348821) (lf 53332287348821)) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 139649252048936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623157) (lf 8486511185782886891584) (lf 8120623157) (lf 8120623157)) (node (lf 61029942616135) (lf 134704133947472) (lf 61029942616135) (lf 61029942616135)) (lf 819740903148535836)) (node (node (lf 8338730055520019054755) (lf 9371954890327439704108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1080976068271833164) (lf 5033746499) (lf 5033746499)) (node (lf 1657386792662138928) (lf 7969885233938512265236) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 16107266160))) (node (node (node (lf 1630343) (lf 837755299309240348) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 837769592960401462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 1103478674856214536) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293455) (lf 8560289142783976652842) (lf 3293455) (lf 3293455))) (node (node (lf 5436088337) (lf 774711502937882664) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 918836586618650682) (lf 132503030800529) (lf 132503030800529)) (node (lf 794653) (lf 1103492970386636836) (lf 794653) (lf 794653)) (lf 3424599)) (node (node (lf 12550643867) (lf 8486511172588747358248) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276715) (lf 117661435084876) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108013067185733798) (lf 1044909887723470856) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 810740300963545128)) (node (node (lf 810742502000967812) (lf 102266661453876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13222035588) (lf 1144031961552699476) (lf 13222035588) (lf 13222035588)) (node (lf 2007267) (lf 7969849206241004863510) (lf 2007267) (lf 2007267)) (lf 139647037456468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641584557038233780252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 131953475846196) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 1144046255204073556) (lf 13758980291) (lf 13758980291)) (node (lf 7986667575) (lf 84669777575962) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 10469802012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933445) (lf 1103500665357533196) (lf 5704933445) (lf 5704933445)) (node (lf 3309863) (lf 8560262142076933308496) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 819747497869492264) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 123158187999296) (lf 12550824083) (lf 12550824083)) (node (lf 140202699579599) (lf 1103490772168654896) (lf 140202699579599) (lf 140202699579599)) (lf 3342703)) (node (node (lf 4228128799) (lf 9371765739143089799212) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117039) (lf 131955757547606) (lf 140200686117039) (lf 140200686117039)) (node (lf 1630363545429098538) (lf 765688909849247756) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963869285632622644))) (node (node (node (lf 1089541) (lf 774704903452196892) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 98964100251700) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 8634112177562782056544) (lf 130306155323589) (lf 130306155323589)) (node (lf 1720444884563640414) (lf 972881979022753824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385055) (lf 85768618541084) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 963870383869182006) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 1103473178237517846) (lf 119311441649815) (lf 119311441649815)) (lf 3227961)) (node (node (lf 1237015) (lf 8633941009990616088616) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 105559827841088) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772475619) (lf 1103492972668338246) (lf 15772475619) (lf 15772475619)) (lf 3506553)) (node (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 15436021862) (lf 4362592305) (lf 4362592305)) (node (lf 69826572574827) (lf 6051225691885624573972) (lf 69826572574827) (lf 69826572574827)) (lf 12886040640))) (node (node (node (lf 13221601413) (lf 7527091322972686172188) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1080962874132430900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1144040757646000230) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 8560172045895129923620) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 85769960849436) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 864793389747929146) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272279) (lf 134703730999328) (lf 15101272279) (lf 15101272279)) (lf 3342663)) (node (node (lf 14563844233) (lf 963862685006069800) (lf 14563844233) (lf 14563844233)) (node (lf 4362510377) (lf 9371954901322555981888) (lf 4362510377) (lf 4362510377)) (node (lf 108203214782563847118798918) (lf 1103509466953613406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 918820095219302428)) (node (node (lf 55528894308389) (lf 1144008871808794668) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235326147) (lf 963882478497087564) (lf 15235326147) (lf 15235326147)) (node (lf 132507057660081) (lf 792716001010778134) (lf 132507057660081) (lf 132507057660081)) (lf 17046790270))) (node (node (node (lf 1188972292462395396) (lf 9371783744745506291740) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055131661) (lf 7896071254737473241142) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1103492968507588616) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 7969885249331675054128) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 7527082322370501181480) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 1053944574500307002) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1826911) (lf 1103509463061299236) (lf 1826911) (lf 1826911)) (lf 3375461)) (node (node (lf 1286173) (lf 92367030616104) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 128656551526476) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500755045) (lf 7231799293808627335180) (lf 66527500755045) (lf 66527500755045)) (lf 92368305553448)) (node (node (lf 88859811084653856798556166) (lf 7527136372163099492404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 1080987063388209236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023635) (lf 7674728322658879438870) (lf 2023635) (lf 2023635)) (lf 117656804851798)))) (node (node (node (node (lf 1335429) (lf 7527028272577902870556) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 7896125296833490157620) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 1008923972329013334) (lf 15772278987) (lf 15772278987)) (node (lf 16577781975) (lf 7969930273233320935450) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 10469965852) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 918834387595395126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704818709) (lf 1103464382010146836) (lf 5704818709) (lf 5704818709)) (lf 3440941)) (node (node (lf 46732801122323) (lf 9371765736944066543656) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 131954281152576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 1103489673596534846) (lf 53332689952801) (lf 53332689952801)) (lf 3457393)) (node (node (lf 6375596055) (lf 864785692092792876) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (node (lf 129758144512170) (lf 8560081960708442816524) (lf 129758144512170) (lf 129758144512170)) (lf 12214951990))) (node (node (node (lf 4630585349) (lf 6715425576528734748700) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 8486466143189543338036) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697860) (lf 8855491120846208843872) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140204310257855) (lf 972886377069330464) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187979) (lf 85769960718364) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8855446061760190873654) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 1103496267982045206) (lf 135804653068439) (lf 135804653068439)) (lf 3391803)) (node (node (lf 10671546515) (lf 112161460944936) (lf 10671546515) (lf 10671546515)) (node (lf 855784546461073558) (lf 105561170018368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772442787) (lf 134703462858822) (lf 15772442787) (lf 15772442787)) (lf 3359103)) (node (node (lf 11476967587) (lf 94564711563308) (lf 11476967587) (lf 11476967587)) (node (lf 12953567408) (lf 139653681234026) (lf 12953567408) (lf 12953567408)) (node (lf 110620845065368920025317422) (lf 882786895388737556) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105562176946240))) (node (node (node (lf 7231862348606289805445) (lf 819740900799725596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204227498147) (lf 8855491096656953032756) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 1103458883646619656) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 7010555475006696325162) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 9371981903129110954012) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766697) (lf 117660227125306) (lf 106114751766697) (lf 106114751766697)) (node (lf 14161633435) (lf 134705744511008) (lf 14161633435) (lf 14161633435)) (lf 3178833)) (node (node (lf 14496743560) (lf 1053934678895657000) (lf 14496743560) (lf 14496743560)) (node (lf 1405158271735988264) (lf 105561170149440) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 135805324288199) (lf 8560027915313891016712) (lf 135805324288199) (lf 135805324288199)) (lf 1008892087766876188)) (node (node (lf 99517413499043) (lf 819754093865517108) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 1035940072535146572) (lf 14161633475) (lf 14161633475)) (node (lf 132506990543024) (lf 82470754320406) (lf 132506990543024) (lf 132506990543024)) (lf 123154631229524))) (node (node (node (lf 756683911430455428) (lf 7896071240443822080028) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510458380) (lf 8855301946572114755638) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322190992) (lf 1103509461182251016) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293463) (lf 7969885257028256448574) (lf 3293463) (lf 3293463))) (node (node (lf 936845489248239752) (lf 810740298614734888) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 963872581550260282) (lf 1466419) (lf 1466419)) (node (lf 17114603743) (lf 1103489671985922086) (lf 17114603743) (lf 17114603743)) (lf 3539301)) (node (node (lf 1946378261) (lf 1080956277599633448) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 14362001492) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642341) (lf 7969669056758351577100) (lf 66528037642341) (lf 66528037642341)) (lf 819749699509993516)) (node (node (lf 100616656707747) (lf 864790091213045812) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 128649974808660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691)) (lf 123154362990688)))) (node (node (node (node (lf 1597575) (lf 756690506016423964) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 918833288083767348) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 8634112172065223917654) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147497) (lf 792726996127137824) (lf 8121147497) (lf 8121147497))) (node (node (lf 112711552835717) (lf 918820092602056732) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1035927976699134006) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1103473178103300116) (lf 52232775721031) (lf 52232775721031)) (lf 3211569)) (node (node (lf 10537312403) (lf 8264979106917989695528) (lf 10537312403) (lf 10537312403)) (node (lf 1098977826827436180) (lf 8265060184905422045248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101313240) (lf 134702925987902) (lf 15101313240) (lf 15101313240)) (lf 3424627)) (node (node (lf 12819095703) (lf 9371810775139363586092) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 139653010145376) (lf 140200551833759) (lf 140200551833759)) (node (lf 16175177963) (lf 7674737324360576057356) (lf 16175177963) (lf 16175177963)) (lf 963870385144250422))) (node (node (node (lf 2483200005) (lf 7896017197248293535772) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 9371909858729212428340) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062963875027648652) (lf 9372026976508780085344) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114579134) (lf 114356591919136) (lf 17114579134) (lf 17114579134))) (node (node (lf 1695889) (lf 8486511165991677591580) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 100063612010550) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 1103472078994309146) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 14429708439) (lf 11275108392) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220062870) (lf 8634040102376557953088) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1603338648727339044) (lf 134703731294282) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473791)) (node (node (lf 12013854883) (lf 8265105209906579554348) (lf 12013854883) (lf 12013854883)) (node (lf 1581232) (lf 1008918473160163404) (lf 1581232) (lf 1581232)) (node (lf 62129856913457) (lf 792714905660030996) (lf 62129856913457) (lf 62129856913457)) (lf 15033524320))) (node (node (node (lf 581639) (lf 7084387479601361141788) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 9372026952319524274228) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 134699301470216) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 855777395071238186) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 1144000075715772444) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (node (lf 14094516378) (lf 1103478676735262756) (lf 14094516378) (lf 14094516378)) (lf 3342673)) (node (node (lf 10404098780955983101962) (lf 8265105207707556298792) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576050203) (lf 9371999937318829768768) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108013067185963206) (lf 8560081958509419560968) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 85770967646236)) (node (node (lf 6641602578041397330052) (lf 8633895980591412068404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 1035945568885194836) (lf 55531042086981) (lf 55531042086981)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091)) (lf 128652189450324))) (node (node (node (lf 614411) (lf 8633941003393546321948) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 12214501430) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1103466580496564236) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 8560262135479863541828) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 810740299956912168) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8855446063959214129210) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162911) (lf 1103500667102363686) (lf 123710025162911) (lf 123710025162911)) (lf 3359083)) (node (node (lf 86321998758028) (lf 8264952087519248678956) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216705583) (lf 15704342612) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404841) (lf 7969687071156861091852) (lf 132506789404841) (lf 132506789404841)) (lf 1080958477897957420)) (node (node (lf 127005875298467) (lf 9371810779537410097204) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 1053968763756265556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 7969930271034297679894) (lf 8523817079) (lf 8523817079)) (lf 9329115236))))) (node (node (node (node (node (lf 286725) (lf 139647037456504) (lf 286725) (lf 286725)) (node (lf 8486322024707362447494) (lf 12080414772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 128650914381908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 738675003700281370) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 10469670940) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 128655075131446) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 1103490769752735756) (lf 1728707) (lf 1728707)) (node (lf 3211559) (lf 972888577569128522) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 819747496795750440) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 112163071557696) (lf 12282388643) (lf 12282388643)) (node (lf 14967038111) (lf 1103509463463952426) (lf 14967038111) (lf 14967038111)) (lf 3162479)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 14362116182) (lf 106115691372719) (lf 106115691372719)) (node (lf 16108036264) (lf 8560027917512914272268) (lf 16108036264) (lf 16108036264)) (lf 12080734260))) (node (node (node (lf 1597587) (lf 6862963500321660567580) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1035926877187506228) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1080987063388242016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1999084) (lf 972874282441244704) (lf 1999084) (lf 1999084))) (node (node (lf 7527046286980775231620) (lf 9371864809538799108124) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8265105215404137693238) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1103466581167652886) (lf 122610110881991) (lf 122610110881991)) (lf 3473717)) (node (node (lf 12147925125) (lf 8265006128515753967656) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 918839885153534016) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 1103503967650562116) (lf 6913040483) (lf 6913040483)) (lf 3424633)) (node (node (lf 10625756967207516225564) (lf 131952938975276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9371810785588483047582) (lf 17046683748) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906480301) (lf 972854492708667404) (lf 15906480301) (lf 15906480301)) (lf 102263910203450))) (node (node (node (lf 13221568645) (lf 9371756723147742019612) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915941000) (lf 1008905280631341108) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449747535) (lf 139646433427556) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 1035913683048103964) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 105565599039546) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 134701985955872) (lf 66526426882133) (lf 66526426882133)) (lf 3227975)) (node (node (lf 10134659209) (lf 918826688598081576) (lf 10134659209) (lf 10134659209)) (node (lf 4362526761) (lf 8634085138372831739968) (lf 4362526761) (lf 4362526761)) (node (lf 61029942616103) (lf 1103503968992739416) (lf 61029942616103) (lf 61029942616103)) (lf 819740903416971292)) (node (node (lf 1351717) (lf 94566053871660) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 112158239785036) (lf 13356277955) (lf 13356277955)) (node (lf 1657386792259289136) (lf 936830093736149012) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1106040))) (node (node (node (lf 1122313) (lf 8486340029205837201436) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595533) (lf 1103486371437723656) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326223) (lf 7674701315354766327856) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 6715425583125804515368) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 1008908577555513402) (lf 132504104607889) (lf 132504104607889)) (node (lf 696397) (lf 1103496268921569316) (lf 696397) (lf 696397)) (lf 3490135)) (node (node (lf 12550660251) (lf 8855446054063609479208) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 819747500218302504)) (node (node (lf 810742502202318980) (lf 837768492375031860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112163408068740) (lf 123152013983828) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007251) (lf 855766399954960406) (lf 2007251) (lf 2007251)) (lf 139647305891924)))) (node (node (node (node (lf 1106053) (lf 6715371533333206204444) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 12080578612) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 139646433427540) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114783975) (lf 7305703371390492999706) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017446539126980612) (lf 126454307012636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 918834385179476022) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973385285) (lf 1103503963892465676) (lf 5973385285) (lf 5973385285)) (node (lf 3326247) (lf 972891876104011856) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 8633895973994342301736) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 12885721152) (lf 1482805) (lf 1482805)) (node (lf 9371954918370892693662) (lf 1103492971191943216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375473)) (node (node (lf 6375612447) (lf 837764094328520748) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 14362280022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630361895557480490) (lf 7010555458514021908492) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98965107179572))) (node (node (node (lf 872488965) (lf 774704904525938716) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1144013269855010868) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 8855473106447699329120) (lf 114912724033677) (lf 114912724033677)) (node (lf 1720444884563640382) (lf 972885277557686304) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647199) (lf 1035913683047972892) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1008906378800791606) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 1103478675795738646) (lf 118211661586583) (lf 118211661586583)) (lf 3277113)) (node (node (lf 10256632915856606773254) (lf 8855301938875533361192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 1035933474257272896) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 1103496271203270726) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 2885984291) (lf 9371864818334892130348) (lf 2885984291) (lf 2885984291)) (node (lf 4362592289) (lf 139653412798566) (lf 4362592289) (lf 4362592289)) (node (lf 69826572574823) (lf 6272586620770541846548) (lf 69826572574823) (lf 69826572574823)) (lf 105562445086784))) (node (node (node (lf 11074183301) (lf 819740899725983772) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 98964100382772) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1080992561483350122) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 1144000075715608604) (lf 1695919) (lf 1695919)) (node (lf 106114751783081) (lf 8633941019886220738618) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034163414) (lf 134704133701664) (lf 15034163414) (lf 15034163414)) (lf 3162443)) (node (node (lf 10067542152) (lf 1008898681950863400) (lf 10067542152) (lf 10067542152)) (node (lf 8120705077) (lf 1035933474257403968) (lf 8120705077) (lf 8120705077)) (node (lf 108203214782563847118798886) (lf 134705744560232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 85770967351324)) (node (node (lf 55528894341157) (lf 7084369478396991160372) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1008918473428697164) (lf 13624729795) (lf 13624729795)) (node (lf 132506789224625) (lf 891795194289324054) (lf 132506789224625) (lf 132506789224625)) (lf 112159514853452))) (node (node (node (lf 1188972292932182022) (lf 105563585773596) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 24741897609229) (lf 8265006136212335362102) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 1103496267042521096) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211543) (lf 891809490625151024) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 810740297540993064) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1080966172667183162) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701911) (lf 134701181157412) (lf 69825498701911) (lf 69825498701911)) (lf 3391845)) (node (node (lf 18143888236565) (lf 8855473075661373751336) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 131955086458956) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731273498665) (lf 7305586270103599759372) (lf 57731273498665) (lf 57731273498665)) (lf 92368037412904)) (node (node (lf 88859811120682653817520134) (lf 864790090139303988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 123153356161108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023603) (lf 882787997719232534) (lf 2023603) (lf 2023603)) (lf 1144031962157006934)))) (node (node (node (node (lf 1597573) (lf 756690504942682140) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 8265060178308352278580) (lf 2751782921) (lf 2751782921)) (node (lf 15772246211) (lf 9371954913417183887446) (lf 15772246211) (lf 15772246211)) (node (lf 16577781943) (lf 8560262112390119358490) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 139648446742556) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 963870381587464246) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1103466581033435156) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3457325)) (node (node (lf 46732801187861) (lf 7084387486198430908456) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 12885884992) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287299617) (lf 1103490773108179006) (lf 53332287299617) (lf 53332287299617)) (lf 3482023)) (node (node (lf 10671579287) (lf 8265006130714777223212) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (node (lf 129758144315562) (lf 792710507613519884) (lf 129758144315562) (lf 129758144315562)) (lf 100064618512438))) (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 8634040095779488186420) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 1053965466160939104) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114775774) (lf 1044943972181000224) (lf 17114775774) (lf 17114775774))) (node (node (lf 1187975) (lf 1144000075715477532) (lf 1187975) (lf 1187975)) (node (lf 855780697969082534) (lf 1008906380142968886) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 9076798002144061571270) (lf 1103509462121775126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440955)) (node (node (lf 12282159251) (lf 11274977320) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 1144019866924777536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1053968771877191842) (lf 1103496271471706186) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3383707)) (node (node (lf 12013838499) (lf 1035922479140995116) (lf 12013838499) (lf 12013838499)) (node (lf 12953567408) (lf 16107110512) (lf 12953567408) (lf 12953567408)) (node (lf 110621361578709332299202606) (lf 6494019607249497178132) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13691314252))) (node (node (node (lf 73735) (lf 8855256896282189807644) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 1053941276905127988) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 1103463281693196296) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 7305703380186586021930) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 1053928082765594652) (lf 2214731789) (lf 2214731789)) (node (lf 97318390276241) (lf 123157785346106) (lf 97318390276241) (lf 97318390276241)) (node (lf 14899888330) (lf 16442572832) (lf 14899888330) (lf 14899888330)) (lf 3211601)) (node (node (lf 14496727176) (lf 1080956277062533160) (lf 14496727176) (lf 14496727176)) (node (lf 1405189058061565992) (lf 1144019866924908608) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 128108608413863) (lf 6494001586253917896712) (lf 128108608413863) (lf 128108608413863)) (lf 85771235917852)) (node (node (lf 99517413531813) (lf 7896026217641687826484) (lf 99517413531813) (lf 99517413531813)) (node (lf 15235375299) (lf 9371981929517390020684) (lf 15235375299) (lf 15235375299)) (node (lf 132506722107568) (lf 6494019608349008805910) (lf 132506722107568) (lf 132506722107568)) (lf 9060515924))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 864791192066850870) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360118928) (lf 134699302109192) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326231) (lf 8560262132181328658494) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 8486313014205142695976) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8855401027962940342330) (lf 3691421747) (lf 3691421747)) (node (lf 15101321375) (lf 1103490771497566246) (lf 15101321375) (lf 15101321375)) (lf 3359079)) (node (node (lf 18143888187405) (lf 1144006672785539112) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 15033172052) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454227497) (lf 675616917301673996) (lf 62129454227497) (lf 62129454227497)) (lf 11543830572)) (node (node (lf 100617059377319) (lf 8633941016587685855284) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 131948912345172) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108019663920054450) (lf 891795196973989910) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 123154631426144)))) (node (node (node (node (lf 1204363) (lf 8633832917002489233436) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 9371864822732938641460) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 9371981935014948159574) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147481) (lf 1044928579017981984) (lf 8121147481) (lf 8121147481))) (node (node (lf 112711552966797) (lf 8486421093999130017820) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1053942375477051446) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1103489670777962516) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 12147925139) (lf 105564391079976) (lf 12147925139) (lf 12147925139)) (node (lf 134152566636692) (lf 918839883811356736) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101313232) (lf 1103490773510832196) (lf 15101313232) (lf 15101313232)) (lf 3473779)) (node (node (lf 14966579351) (lf 11543412780) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 15435874404) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906726093) (lf 7969885229540465754124) (lf 15906726093) (lf 15906726093)) (lf 1008906381418037302))) (node (node (node (lf 4630814725) (lf 8264952078723155656732) (lf 4630814725) (lf 4630814725)) (node (lf 792726454291169416) (lf 1008905279289163828) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 1144037459111116896) (lf 1695823) (lf 1695823)) (node (lf 140204243140798) (lf 1044953867785797664) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302667) (lf 8634085118581622439964) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 1144014369366769718) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061472918) (lf 1103509462390210586) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 14429905047) (lf 126455112319016) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 963875881427320896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 1103500669920936016) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506559)) (node (node (lf 15235080355) (lf 8855401020266358947884) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 112156897607756) (lf 1597507) (lf 1597507)) (node (lf 62129856716849) (lf 8191237155624174780436) (lf 62129856716849) (lf 62129856716849)) (lf 1106020))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1144013269855305780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502292496) (lf 1103472077786349576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162383) (lf 891806192090267690) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 6715389554328785485864) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 131953878499386) (lf 132503030833297) (lf 132503030833297)) (node (lf 122059885199514) (lf 1103486373316771876) (lf 122059885199514) (lf 122059885199514)) (lf 3391829)) (node (node (lf 10671595675) (lf 8855401018067335692328) (lf 10671595675) (lf 10671595675)) (node (lf 1414164371814629418) (lf 1080969471739166784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108013067185963174) (lf 8560172030501967134728) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 85771236081692)) (node (node (lf 810742502202319010) (lf 8855256909476329340980) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953868503918561476612) (lf 1053959967663112276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059)) (lf 131950724382804))) (node (node (node (lf 1155211) (lf 8855301932278463594524) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 117659958689846) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 134699569905676) (lf 5839167571) (lf 5839167571)) (node (lf 3211553) (lf 972885279034245188) (lf 3211553) (lf 3211553))) (node (node (lf 10134659219) (lf 9371756729744811786280) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 1008908579166224442) (lf 12550840499) (lf 12550840499)) (node (lf 140202833862863) (lf 1103509463195516966) (lf 140202833862863) (lf 140202833862863)) (lf 3391851)) (node (node (lf 10537353364) (lf 810742498980167724) (lf 10537353364) (lf 10537353364)) (node (lf 106115691405495) (lf 16107044948) (lf 106115691405495) (lf 106115691405495)) (node (lf 16108036326) (lf 738667307118886924) (lf 16108036326) (lf 16108036326)) (lf 94567329103916)) (node (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1080990361923141716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147495) (lf 936831193247776790) (lf 8121147495) (lf 8121147495)) (lf 139647037456484))))) (node (node (node (node (node (lf 548869) (lf 139647305891960) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 126455917625396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1144042956669141076) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 765696601867157530) (lf 8523800631) (lf 8523800631))) (node (node (lf 42334217805837) (lf 117658213859356) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 131953610063926) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 1103492968776024076) (lf 1728659) (lf 1728659)) (node (lf 3227943) (lf 8560289160376162697290) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 7896026211044618059816) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 12885590080) (lf 12282388627) (lf 12282388627)) (node (lf 17114587343) (lf 134701583810602) (lf 17114587343) (lf 17114587343)) (lf 3285391)) (node (node (lf 2214846491) (lf 8633895976193365557292) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 126458199326806) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 6494019602851450667020) (lf 61030076604459) (lf 61030076604459)) (lf 98965106884660))) (node (node (node (lf 1597603) (lf 94568469331996) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 1053941275965423668) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 123153356193888) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089087) (lf 96764405612576) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 963856087936303132) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 963870382527004726) (lf 7449600047) (lf 7449600047)) (node (lf 135804653084887) (lf 134700240994326) (lf 135804653084887) (lf 135804653084887)) (lf 3178809)) (node (node (lf 99516339626117) (lf 864783494143279144) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 963875879145603136) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 1103509465208782916) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 11543707692) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371806279240076607646) (lf 128658296356966) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1080994218401956012) (lf 7305586274501646270484) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1080966174479351866))) (node (node (node (lf 10000375941) (lf 7084369465202851627036) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9371954894725486215220) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1053968764695822438) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 8560054952304818077732) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 1053928081826021404) (lf 1695879) (lf 1695879)) (node (lf 97318524526761) (lf 864793388674187322) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 134703328296992) (lf 66526963769431) (lf 66526963769431)) (lf 3260743)) (node (node (lf 14563860629) (lf 8265060171711282511912) (lf 14563860629) (lf 14563860629)) (node (lf 8120705079) (lf 8855446067257749012544) (lf 8120705079) (lf 8120705079)) (node (lf 57731273252903) (lf 1103509466550960216) (lf 57731273252903) (lf 57731273252903)) (lf 837755301926486044)) (node (node (lf 29140078370853) (lf 8855491092258906521644) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 1144026463994544204) (lf 13624713411) (lf 13624713411)) (node (lf 132507057856721) (lf 972858890755178516) (lf 132507057856721) (lf 132507057856721)) (lf 1138808))) (node (node (node (lf 9740061023700435124228) (lf 8633913981795782049820) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 1103489669972656136) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178773) (lf 7969849220534656024624) (lf 3178773) (lf 3178773))) (node (node (lf 9731940489) (lf 7084360464600666636328) (lf 9731940489) (lf 9731940489)) (node (lf 7084346957107568115856) (lf 102261292957754) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 696349) (lf 1103500666968145956) (lf 696349) (lf 696349)) (lf 3318163)) (node (node (lf 12550627475) (lf 1008898683561574440) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 13691027532) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841)) (lf 11275395112)) (node (node (lf 1368103) (lf 8264979113515059462196) (lf 1368103) (lf 1368103)) (node (lf 13691822212) (lf 1035951066443415636) (lf 13691822212) (lf 13691822212)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219)) (lf 117656804687958)))) (node (node (node (node (lf 1138821) (lf 7084306414808068325404) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 1008923970986836054) (lf 15772262603) (lf 15772262603)) (node (lf 17114783959) (lf 7969876230037792391194) (lf 17114783959) (lf 17114783959))) (node (node (lf 81000834017453136196747268) (lf 128653330300956) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907596) (lf 8265060179407863906358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973385237) (lf 1103509461450686476) (lf 5973385237) (lf 5973385237)) (node (lf 3195179) (lf 1044953868188581976) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 8855256902879259574312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 126456722931776) (lf 3557187621) (lf 3557187621)) (node (lf 1843297) (lf 1103509463866605616) (lf 1843297) (lf 1843297)) (lf 3408241)) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307900334283) (lf 7305703363693911605260) (lf 130307900334283) (lf 130307900334283)) (lf 98965375615028))) (node (node (node (lf 1409359877) (lf 774704905868115996) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 8265105214304626065460) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 1035951067651424352) (lf 130306155323533) (lf 130306155323533)) (node (lf 1720444884563509310) (lf 1044942872669356064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 647215) (lf 1053928081825890332) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 1103489670912180246) (lf 135804653068487) (lf 135804653068487)) (lf 3309881)) (node (node (lf 10256777031044682629126) (lf 864783495485456424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 1053947873035190336) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 1103500669249847366) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 2886000675) (lf 963864884029325356) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 131957099724906) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826572574767) (lf 738671705165398036) (lf 69826572574767) (lf 69826572574767)) (lf 963875882702389312))) (node (node (node (lf 13221666949) (lf 7896026204447548293148) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1144013269855141940) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 1144042956669255786) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 8560262118987189125158) (lf 3326217) (lf 3326217))) (node (node (lf 7600842271574581133446) (lf 8634112140179386712092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849705) (lf 112162668904506) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967005339) (lf 134704670638112) (lf 14967005339) (lf 14967005339)) (lf 3195211)) (node (node (lf 14496743572) (lf 92365688307752) (lf 14496743572) (lf 14496743572)) (node (lf 8120606761) (lf 1053947873035321408) (lf 8120606761) (lf 8120606761)) (node (lf 128108608643271) (lf 6125057697579801018376) (lf 128108608643271) (lf 128108608643271)) (lf 85771235786780)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 1008918474770874444) (lf 14161600707) (lf 14161600707)) (node (lf 132506990739664) (lf 972859988789952534) (lf 132506990739664) (lf 132506990739664)) (lf 112159515148364))) (node (node (node (lf 11342520453) (lf 7527136358968959959068) (lf 11342520453) (lf 11342520453)) (node (lf 26941055082509) (lf 864791190724673590) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1103500665089097736) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 8560262124484747264048) (lf 3227927) (lf 3227927))) (node (node (lf 14026940553) (lf 7896017203845363302440) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497287824) (lf 102262635135034) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101321431) (lf 1103478676869480486) (lf 15101321431) (lf 15101321431)) (lf 3424613)) (node (node (lf 18143888236557) (lf 1053934679835361320) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 13691191372) (lf 102816283967642) (lf 102816283967642)) (node (lf 66528037642343) (lf 7453160222693544607756) (lf 66528037642343) (lf 66528037642343)) (lf 92368305848360)) (node (node (lf 88859811120685952419553286) (lf 7896071253637961613364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504384708614) (lf 1144037459110920276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859795) (lf 7453376400973216923670) (lf 1859795) (lf 1859795)) (lf 1144031962425442390)))) (node (node (node (node (lf 1204359) (lf 7895963154052764991516) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 918833286741590068) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 1035945568885309526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577650871) (lf 1044925280483049504) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 918820091528314908) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1008906378532257846) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 134700106776596) (lf 1761367) (lf 1761367)) (lf 3522861)) (node (node (lf 46732801122309) (lf 837761895305265192) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751396) (lf 139650862661696) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025179345) (lf 1103500668712976446) (lf 123710025179345) (lf 123710025179345)) (lf 3359091)) (node (node (lf 12819095707) (lf 8633941012189639344172) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (node (lf 1062978719843958954) (lf 7231979437793722482700) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 100064886947894))) (node (node (node (lf 2483134469) (lf 7527082315773431414812) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 8855401024664405458996) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027697804) (lf 9371999954911015813216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114775742) (lf 1044946171204288544) (lf 17114775742) (lf 17114775742))) (node (node (lf 1302673) (lf 8265105201110486532124) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9371954895824997842998) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 134700241633302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473723)) (node (node (lf 14429642899) (lf 117659019165736) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161174) (lf 8265105220901695832128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 57731139018789) (lf 1103500669518282826) (lf 57731139018789) (lf 57731139018789)) (lf 3408255)) (node (node (lf 15235063971) (lf 94566053740588) (lf 15235063971) (lf 15235063971)) (node (lf 1581246) (lf 139654083887216) (lf 1581246) (lf 1581246)) (node (lf 1974385) (lf 765693307895758868) (lf 1974385) (lf 1974385)) (lf 1106004))) (node (node (node (lf 188423) (lf 819740902141902876) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 9371999930721760002100) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (node (lf 3260685) (lf 7969786166841337839658) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 9371999917527620468764) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 12483067962) (lf 132503030833321) (lf 132503030833321)) (node (lf 14899888282) (lf 1103473179177041956) (lf 14899888282) (lf 14899888282)) (lf 3244369)) (node (node (lf 1269787) (lf 92367030485032) (lf 1269787) (lf 1269787)) (node (lf 1405189058732671016) (lf 8634112159970596012096) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 127008828350631) (lf 8560036922513145774088) (lf 127008828350631) (lf 127008828350631)) (lf 1053928084040663068)) (node (node (lf 95119098552453) (lf 8264961099116549947444) (lf 95119098552453) (lf 95119098552453)) (node (lf 8338874188302428700867) (lf 1080976068808933452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1085497268139327664) (lf 765694407407386646) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 9328951380))) (node (node (node (lf 221195) (lf 864776897073512476) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 9371810780636921724982) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670224) (lf 1103463281961631756) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162395) (lf 972881980499361854) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 8633886966795087544360) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 963872582892437562) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162959) (lf 1103492970520854566) (lf 123710025162959) (lf 123710025162959)) (lf 3424615)) (node (node (lf 1946329101) (lf 98967589650476) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956087) (lf 819284) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500738601) (lf 6051225687487578062860) (lf 66527500738601) (lf 66527500738601)) (lf 94567060373548)) (node (node (lf 127005338443943) (lf 8855301945472603127860) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 8053882964) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007221) (lf 7674755344256643710998) (lf 2007221) (lf 2007221)) (lf 128651921014884)))) (node (node (node (node (lf 1335435) (lf 756690507358601244) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 963869282075836468) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 1080981566367072342) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032793) (lf 93465870680096) (lf 8121032793) (lf 8121032793))) (node (node (lf 6346382602072256233604) (lf 8633995046589074866204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1080963973643927606) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1103496267847827476) (lf 52232641372183) (lf 52232641372183)) (lf 3375413)) (node (node (lf 99516339626131) (lf 7527136365566029725736) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8486421113790339317824) (lf 1499191) (lf 1499191)) (node (lf 123709958062288) (lf 1103492972534120516) (lf 123709958062288) (lf 123709958062288)) (lf 3252619)) (node (node (lf 14966841503) (lf 117659287601196) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548590) (lf 15704342628) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15906726061) (lf 7969930265536739541004) (lf 15906726061) (lf 15906726061)) (lf 100064618807350))) (node (node (node (lf 9463472261) (lf 810733701544968220) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915957412) (lf 8486511179185817124916) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465227) (lf 126451891093604) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 118754638495776) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 8855446047466539712540) (lf 1433739) (lf 1433739)) (node (lf 62126769446953) (lf 1035927977907241014) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 134701180551200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195205)) (node (node (lf 118209782145171) (lf 131952670539816) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526773) (lf 9371909865326282195008) (lf 4362526773) (lf 4362526773)) (node (lf 1603338648727093284) (lf 1103503968455868496) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539327)) (node (node (lf 12013887651) (lf 963864886311043116) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1035940071327039564) (lf 4765294659) (lf 4765294659)) (node (lf 62129454063665) (lf 882786898207604756) (lf 62129454063665) (lf 62129454063665)) (lf 1138788))) (node (node (node (lf 1237127) (lf 837755298235498524) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 102266795671606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226540220432) (lf 1103473177297993736) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3244303) (lf 8560262121186212380714) (lf 3244303) (lf 3244303))) (node (node (lf 5435957257) (lf 774711500521963560) (lf 5435957257) (lf 5435957257)) (node (lf 106114751733905) (lf 12483231802) (lf 106114751733905) (lf 106114751733905)) (node (lf 794709) (lf 1103489671851704356) (lf 794709) (lf 794709)) (lf 3359063)) (node (node (lf 102814874558611) (lf 963862687287787560) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 1144019866925072448) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1044962122311188646) (lf 8560199052099731406856) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 1144000076588236828)) (node (node (lf 774711505958748292) (lf 819754096281436212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13691822274) (lf 1080981565829988436) (lf 13691822274) (lf 13691822274)) (node (lf 1666396739890462770) (lf 7969786155846221561878) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060679764))) (node (node (node (lf 1269899) (lf 864776898415689756) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 1103472078054785036) (lf 1761491) (lf 1761491)) (node (lf 3244321) (lf 7969930297422576746566) (lf 3244321) (lf 3244321))) (node (node (lf 10403094675) (lf 7084369471799921393704) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 102262635266106) (lf 12148170915) (lf 12148170915)) (node (lf 140202833862815) (lf 134701315375142) (lf 140202833862815) (lf 140202833862815)) (lf 3441003)) (node (node (lf 10537353356) (lf 9371756731943835041836) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405487) (lf 983124) (lf 106115691405487) (lf 106115691405487)) (node (lf 131957033582760) (lf 765688905285763084) (lf 131957033582760) (lf 131957033582760)) (lf 819754097288069172)) (node (node (lf 6715398561535624495238) (lf 12080283700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575865442438) (lf 126451891093588) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147479) (lf 8560262110191096102934) (lf 8121147479) (lf 8121147479)) (lf 1080992562758418538))))) (node (node (node (node (node (lf 548899) (lf 6346436651858344083484) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 128654940913716) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 131949449314388) (lf 13893214411) (lf 13893214411)) (node (lf 7986798679) (lf 972862187813208090) (lf 7986798679) (lf 7986798679))) (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 12214796342) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385299) (lf 1103496267310956556) (lf 5973385299) (lf 5973385299)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 8264961092519480180776) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 117660629778496) (lf 12550824099) (lf 12550824099)) (node (lf 17114587295) (lf 1103489672657010736) (lf 17114587295) (lf 17114587295)) (lf 3309935)) (node (node (lf 2214846487) (lf 8855256905078282829868) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117047) (lf 128657222615126) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098570) (lf 8560054939110678544396) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963869285364187188))) (node (node (node (lf 7158066364012550996100) (lf 7527046286976412385308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1080962874132299828) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 1144037459110953056) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438225983) (lf 882809985133166624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385031) (lf 1008892084881096732) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 8486466144289054965814) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1103472078725873686) (lf 122610110881943) (lf 122610110881943)) (lf 3211577)) (node (node (lf 810733704834072708) (lf 8486367057400671240232) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 1008911876090396736) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 134703328641092) (lf 7181492323) (lf 7181492323)) (lf 3473785)) (node (node (lf 10625756967207516209168) (lf 918828887621337132) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1581121) (lf 131956831289446) (lf 1581121) (lf 1581121)) (node (lf 62129856929895) (lf 675621315348185108) (lf 62129856929895) (lf 62129856929895)) (lf 12886007872))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1035926877187637300) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1080990362460094566) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 1080949679992897564) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 134703462531104) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 14563860617) (lf 918826691014000680) (lf 14563860617) (lf 14563860617)) (node (lf 8120623145) (lf 1008911877701107776) (lf 8120623145) (lf 8120623145)) (node (lf 61029808136231) (lf 134704670818392) (lf 61029808136231) (lf 61029808136231)) (lf 10470088732)) (node (node (lf 55528357437477) (lf 1080958476622889004) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 8265105227498765598796) (lf 14161584323) (lf 14161584323)) (node (lf 132507057856689) (lf 693636813369327638) (lf 132507057856689) (lf 132507057856689)) (lf 17046757502))) (node (node (node (lf 1188959098322862084) (lf 837755300651417628) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 864791189650931766) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1103490769484300296) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227925) (lf 7969876242132420296752) (lf 3227925) (lf 3227925))) (node (node (lf 11879456909) (lf 98967321215016) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320616) (lf 1035930175722389562) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 630813) (lf 1103503965503078436) (lf 630813) (lf 630813)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 9371954888128416448552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 126457528238156) (lf 104466155454634) (lf 104466155454634)) (node (lf 62129454243941) (lf 675616912067182604) (lf 62129454243941) (lf 62129454243941)) (lf 918826692289069096)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1053965465221333076) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 7453367393773962166294) (lf 2023651) (lf 2023651)) (lf 1035945571368353878)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 918833285667848244) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 8855446079352376918102) (lf 13893198019) (lf 13893198019)) (node (lf 17114783927) (lf 8560172040397571784730) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 918834386253217846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 134699570544652) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391789) (lf 1044957166723465310) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 819747499211669544) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 128655746220096) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018385) (lf 134701986463792) (lf 53332690018385) (lf 53332690018385)) (lf 3441009)) (node (node (lf 4228112407) (lf 105564659515436) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 15033204832) (lf 105015911309471) (lf 105015911309471)) (node (lf 129758144512202) (lf 7969786150348663422988) (lf 129758144512202) (lf 129758144512202)) (lf 12214919222))) (node (node (node (lf 2483101701) (lf 9371720694350722990108) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 963869283015376948) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 9371981940512506298464) (lf 130305886822541) (lf 130305886822541)) (node (lf 1720444884026638398) (lf 936857579513495584) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 81605370723245044590002182) (lf 1080949679992766492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8634085132875273601078) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 1103490770423824406) (lf 122609976533143) (lf 122609976533143)) (lf 3359035)) (node (node (lf 10256777044239291965446) (lf 9371810772940340330536) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 1080969471202066496) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772442819) (lf 1103509465343000646) (lf 15772442819) (lf 15772442819)) (lf 3416479)) (node (node (lf 11208532131) (lf 1008900880974118956) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 15704457322) (lf 4362477601) (lf 4362477601)) (node (lf 69826438324327) (lf 765693303332274196) (lf 69826438324327) (lf 69826438324327)) (lf 1053947875249963072))) (node (node (node (lf 13221798021) (lf 8264961085922410414108) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8855473082258443518004) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1144046255204139120) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 972868786359828518) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 1035913684256079900) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 12482936890) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966939803) (lf 134705073340448) (lf 14966939803) (lf 14966939803)) (lf 3293515)) (node (node (lf 118757323341960) (lf 1035920280117739560) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120705065) (lf 1080969471202197568) (lf 8120705065) (lf 8120705065)) (node (lf 128108608643239) (lf 6493992579054663139336) (lf 128108608643239) (lf 128108608643239)) (lf 1008892087498440732)) (node (node (lf 99517145063587) (lf 7527091336166825705524) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235342531) (lf 112158239916108) (lf 15235342531) (lf 15235342531)) (node (lf 132506990739632) (lf 1044917583901622294) (lf 132506990739632) (lf 132506990739632)) (lf 123154362794068))) (node (node (node (lf 11342585993) (lf 864776895999770652) (lf 11342585993) (lf 11342585993)) (node (lf 1351106279510458404) (lf 8633941017687197483062) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898670284) (lf 1103503963624030216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277079) (lf 972874283917967408) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 8264952085320225423400) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827363070096) (lf 1144016568389894202) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101321423) (lf 1103486373450989606) (lf 15101321423) (lf 15101321423)) (lf 3457381)) (node (node (lf 15944730714125) (lf 9371999924124690235432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 7674521151578461880332) (lf 66527500754985) (lf 66527500754985)) (lf 810742500255236140)) (node (node (lf 88859811120685952352403462) (lf 8265006135112823734324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 126450683117652) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763)) (lf 123154362826848)))) (node (node (node (node (lf 1335431) (lf 8264898035527627112476) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 8486421107193269551156) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1144031961552814166) (lf 1679437) (lf 1679437)) (node (lf 1144050110474928310) (lf 1044926379994693664) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 112710479093893) (lf 8265060165114212745244) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 100062269702198) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721043) (lf 1103472078591655956) (lf 52232775721043) (lf 52232775721043)) (lf 3178801)) (node (node (lf 10182836931262867980292) (lf 7896044225443127574568) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751380) (lf 918839882737614912) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709958062288) (lf 1103509464806129726) (lf 123709958062288) (lf 123709958062288)) (lf 3391859)) (node (node (lf 14966579355) (lf 864785694508711980) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 15033368672) (lf 140200551833775) (lf 140200551833775)) (node (lf 129207784521898) (lf 8560172032700990390284) (lf 129207784521898) (lf 129207784521898)) (lf 963870384875814966))) (node (node (node (lf 4630618117) (lf 810733700471226396) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 963869284357554228) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062962225558880396) (lf 1080987063925211232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204243140798) (lf 972891874627551264) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1433745) (lf 963856090218020892) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 1080963973644058678) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571222) (lf 134700509429786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522875)) (node (node (lf 12282224791) (lf 123156577386536) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 8486466149786613104704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1603338648727339076) (lf 1103509465611436106) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3441023)) (node (node (lf 11476983971) (lf 1144008871808499756) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 17046683768) (lf 12953567408) (lf 12953567408)) (node (lf 62129856913489) (lf 7010555462912068419604) (lf 62129856913489) (lf 62129856913489)) (lf 15033491552))) (node (node (node (lf 319495) (lf 9371765730346996776988) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1080962874669400116) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 8560081977201117233194) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 1080949680529866780) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 126456320278586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14899822746) (lf 1103475378200330276) (lf 14899822746) (lf 14899822746)) (lf 3260753)) (node (node (lf 85231410240267290920763402) (lf 1144006672785244200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1053947873974894656) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 8560054936911655288840) (lf 135805189808295) (lf 135805189808295)) (lf 1080949681804935196)) (node (node (lf 99517145063557) (lf 819754094939258932) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 117654455763028) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 7010555464011580047382) (lf 974947) (lf 974947)) (lf 126453166162004))) (node (node (node (lf 352267) (lf 8486367050803601473564) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 112162400469046) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898653840) (lf 1103464381473275916) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195163) (lf 8191327254005001420868) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 8855247895680004816936) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1008908577824047162) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862871) (lf 1103496269055787046) (lf 140202833862871) (lf 140202833862871)) (lf 3457383)) (node (node (lf 86322065875085) (lf 810742496564248620) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 15435874388) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642281) (lf 6272586616372495335436) (lf 66528037642281) (lf 66528037642281)) (lf 94567328809004)) (node (node (lf 127005875314855) (lf 864790092555223092) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 139646433263700) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023543) (lf 909809595483504662) (lf 2023543) (lf 2023543)) (lf 131950455947364)))) (node (node (node (node (lf 1597579) (lf 6641602571436743295004) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 1008905279020630068) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1035951066443448416) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264484952) (lf 855780690384781344) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7526974222789667537028) (lf 8855355975473992138780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 100063611879478) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1103500665894404116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391797)) (node (node (lf 10537312389) (lf 864783493069537320) (lf 10537312389) (lf 10537312389)) (node (lf 4228309031) (lf 8633995066380284166208) (lf 4228309031) (lf 4228309031)) (node (lf 15101264080) (lf 1103496271069052996) (lf 15101264080) (lf 15101264080)) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 123156845821996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588751548574) (lf 16107044964) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16175177933) (lf 936825695689637900) (lf 16175177933) (lf 16175177933)) (lf 100064887242806))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 8634085131775761973300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465223) (lf 128650914381924) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 127550731649056) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1008892086491807772) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1053942376416755766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 134701314785312) (lf 1777753) (lf 1777753)) (lf 3162439)) (node (node (lf 118209782210711) (lf 11275272232) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421737) (lf 1008911876358930496) (lf 3691421737) (lf 3691421737)) (node (lf 1892455) (lf 1103509466014089296) (lf 1892455) (lf 1892455)) (lf 774704907143184412)) (node (node (lf 15235113123) (lf 1008900882584829996) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1053954470104957004) (lf 5033730115) (lf 5033730115)) (node (lf 1657386792662138960) (lf 7674737328758622568468) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 15436177510))) (node (node (node (lf 1368199) (lf 8264979100320919928860) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 837769591886659638) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396716473473078771728) (lf 1103475376321282056) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3260687) (lf 972870985383084074) (lf 3260687) (lf 3260687))) (node (node (lf 3288604689) (lf 8264916056523206393896) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 139650460008506) (lf 132504104607913) (lf 132504104607913)) (node (lf 794701) (lf 1103490771363348516) (lf 794701) (lf 794701)) (lf 3408215)) (node (node (lf 10537361555) (lf 9371909852132142661672) (lf 10537361555) (lf 10537361555)) (node (lf 1414162721943142426) (lf 13690896460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076843046387410583718) (lf 8560262102494514708488) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 774711504212951080)) (node (node (lf 810740302977712260) (lf 9371765743541136310324) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112163408068740) (lf 117655797940308) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023669) (lf 792716005171658774) (lf 2023669) (lf 2023669)) (lf 9329115220))) (node (node (node (lf 1400971) (lf 9371810766343270563868) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 12214632502) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134467) (lf 1103473177566429196) (lf 14430134467) (lf 14430134467)) (node (lf 3277089) (lf 972886378545872966) (lf 3277089) (lf 3277089))) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1144016568390025274) (lf 12148170899) (lf 12148170899)) (node (lf 14967038159) (lf 1103489672254357546) (lf 14967038159) (lf 14967038159)) (lf 3457387)) (node (node (lf 86321998758028) (lf 100067101294636) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405471) (lf 17046683732) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638249640) (lf 972854491231813644) (lf 15638249640) (lf 15638249640)) (lf 864790093830291508)) (node (node (lf 8486285992611741450374) (lf 117659824472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1144040757645852756) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 972859990266806294) (lf 8121147447) (lf 8121147447)) (lf 128652189565034))))))
set_option maxRecDepth 524288 in
private def p24259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12be22b84af07f91c961e187248e5b115c1fb46558caa3bd2395c2f506b51c9625783f68e3b00940ef471b8a260682238c44f08e117162e286228ccb19a433246d18cb61b4238cc41708b91c5e2ca853103c11a1e1de83ea8cab1a1c355835086af0394038415781f20614329864f0caa19b433a867f1df2055c0cf831d06ae0e9c1cd442f87860f821e4c3c9078e17ca143c047050e10bc05043398c1a13dc3194331866217ac19c47158d120faa057c057015d12d625a84b68e27048c759464b8882192a161c299058507be02c81ee8e1301cc795470780fa3afa095c18702551c160308f428e0701cc38b406580a60192034c05300d1019e029806682af01d40ab41e780ae079a045c07301150236039808c849301dc124415980ea05621f6c05907d90fae02c83ea810f01cc043440380f2100a1f4c05907d10fc602c83f087df01641f741eb80ae07aa0f4c05703d107b602b81ec825b0154096412f80aa04ba200c0790801022603980888deb1c9438c46ed8e4a1bd2370c7250dc11b9e39286ec8d1f1cbc34746a98e3a1aa2333c71d0ccd196e395865a8d971cac38146bb8e561b2a35bc6bb0d6d1a5635d86948dc71b9c37146ff8e261bfa37bc7130ded1bbe38986ee8c7b1ccc31e46f98e661be2379c7330de51ae635c87088db31ae436c46e58dca1c1a356c6e50d591aae38286aa8cff1c1433f40098e5a002235ec72d0d79177638d85dc8c7b1c542ee40098c7a0022797c0d900a63cba77ac0571de93c0607c80551e013c7e02f8f1e9d9b01fc7664ecf80fe3b3a756c0611d59028e03d80a2814301ec05043198bea0c620fec05f03f910560408414840b017c102420180be08020ffc05f03fd080e02f820284c701fc131425b80fe096a12ec07f04b9097e03f825e9d5301fc754426180fe09821fcc06107f1050602e8140813f01ec04f409d80f6027218bc5f5062d0c6e2fa831a82cf01f40b343fb80c20fea1fec06107f90fde03083f69d8317d47604ebb87963aea74bc05f1d2d3cbe79780649ea714bc0134f518b36188a349c7130d253d3e21686229e9b168c2184f4b8a163d2623e84d88ceb1cac33a412b81ea04aa038c05b00e13ade0208eb69e8f06bc0ee4f4588ae158a7a1c0ef089e03327a0c0ef08a2033279fc5bb08b91afe06680e70301198635f864280d7014c03540af8cc202ba77ac29d1de93cf636086cd8e5a1b3279dc07f054e033279cc2db01993cde264851e9e6b039c799c05f05520332798c5a717611c5e015808a8da31b4422e46638cc602ba32dc65b015d19c639787170bb90eb6029803100cd0b0e1d682c28c97144422f400180a6192c33880008cc319840f646c98d721b22797cf0f033d3cb60d781d89e57014c0688f2a85cb02d41724f2b810e019c794c6470ca53bc602f8ef09e4f0aac1d04f258e6a1ac639786b09e47016c01f80eb00e13c86073828105c91a3603d80e705021a3278fc2a903f93bc61548ef08e471c94391473b8dc61b9c39d46db8e5e1b6a78ec2f506b93c6e0f983329e33180c275862c9e2f06541d24f1585ee0ddc1ae47318e661cc47724f1391ba13944034f0b81ca3c2a788c19d019907be0d6854703dd3c3e33e86478e3a191a357c7330d5d194639686509e1b3a743744efb8bba3bec374468d808e0272342c72d0d19198633086849e13015c78442bf81aa09b415f4f0b80f600f404e465d815e0fac32e86c38e3a1b0a344c6890dca1b1a784c1ad03d1197e02a865e80030194000812a9d6b010475a463f8c7e02ba783c6510e5a1a62782c0f90cbd3c0e040844d01991a6e34d80ae8cbf197c057466d8e3a19b234dc66d0cc31c7432e465f8cbe19bc095463f8cc20b06160863f0d3519a639586689de701940578ef30c853c060c6812a8d031cac34046778e5a19da35fc72b0d7d3bfe03b8295075e037c0cf80af1de619e277ec6690e56190a77dc7330e293be602a812a9def18fc34446fb8e6a078e39786fa83b7076c00881e29deb06b40f34ef38e56196a778c1af03f911de23b862a8e231ce42e086418c821c42777c4e90a353bb62fc862b1d3f3a7c30f439f80863aba1cec39f018e0e720ddc61502760c0c19a41b9837206ec2f94eeb80de0542774c13b066d3b9e04884389dcb17e4316469f8e5e1a7a771c1211dc317d417c8316836706cc0134edf808e077276ec6050c591c6638c85dc9db711ac2e846dd8e661b7276cc36906d60c1c12e46a18e4a1a8276bc2e3059e033276ac021004614ca769c09102f93b462f086229d9f0abc12d4ecd855a0972765c59b081a10c2764c62908ef16fc39887330e1511be23780b908ed3b1e007802307bd3b161b4836d1d8701fc0d882af04b90c562fa83148cdf1c143374ec185f60c5275fc07f06da1e8a75ec0bf018a009a0d9c1b3036a17ca25ac611096a018422983f89d77018422983f69d73114423a4eb780b603ac11980709d6b016c11b80709d67046c0e88026897712ec2f484b49d63113c03083c307f13abe02d80ed00e13ab622783f69d57178c3114ea9836e096a753c7210dd71cbc3754ea58bc63a8e2d186229d4317c42f481f7066d3a7e38f8e9d8e661cc2607ce9d17d2130c6074e9d898a131c5ee4e9b8576170a74cc2f706e20d6a74bc1b7055a081274acb07098a2c22749c345069e2432748c2bb04dd) (q (ReplayFast.packedGroup 6 0x148c29b455d8ac2179c2ae506d8bf218a2835c40d0b1d416e2d1809b08714086305905a9e7b0f048108f3d080141961b98ee48033031400c9064a0d30f042005067839614f2832c59f0b321052831c41707c5418626e87b49f0f0ef47c3505f818a0304030805d0a1611f425c505d82c205ea82dc06100be1582720c05f20b6088410d8e40a0b7017c02d8d530432353282cc05f00ba0e1c19850579f160a3a82ac1a903d30a8c0f446e58a52165a367c5290ab116c63078634837306e40fe4403880616c437286cea0a711fc1e985f2a0a302cc05883c5009a009a827c4071f0941362fa8ea2a09717dc824c4f10c65411e234851aa08b182c31950398bf6187a7edc5250a6d3d5609d86151bd1396630783870c6d37a623e84d31fbe12f26cac5870df618a26b4c5f90c3d20160be817b008a0282400c40d086d1ffe30a84b28ff316a42928fdb0b0d1be629286e90df2161a3e6c5a301360a323d1c08100fe3d523a2c6e70e1d0a2603d807f05a2074c1444085810a40b43a284e50f451d0e36e84a08e7f020403d801f001a0f8421940859ad240b43a1873f017a02ec03f877b0eb602146d788011aee1d741d2880520721ffa042c7cd010a1fe43e680bd017601ec00f800d1aee1f7c1f183a5100a0f641bb8d949adf072c1374d698e7e1fcc26e87de8fb7182c31a47d98f1a044c3ad479f838e14f23cac4e909ad1dc6040807d09ad1d563aa8d6f083235a23aac41b083a37a2397c1850e5d1d0e3cf873fa05a1cfc3a184e50f291cfe39f8771205a1d5405e80bb0fb213943e88d77074a1f8c1bb87db09ce36bc3e547db8fc601fc72c87da8fb31cfc3b8902d0eaa41143ec875d09ce1f2a822c73f0ee240b42728754a0873a74315475d810201ec00f800d20851d56040807b003e00343a8874d09c61d243ae87552087166c821475d89c61d246d78757017a02ec03f8d77074a1d7481cc3771cb11dde2cc90388ee3138481684dd0e991cfe3b88777208a139439f504580f601f41a0876f024205e26d7c59f1b5d410e1f084368d471bbc351504180f601fc16c8e049ac736b40b68d629b5f020403d8467086935f629285389aef020403e84f109ad359603f8d771aca05b40b78dae9acb35dc03d807f1aca05ac6be503f8056019281ec07b001a01fc00e8623051a0a3c1688f8a9c0b16841464dab8dfe1ad26bbc07b00fe01f46bb8e0502e636aa81dc08100fa11f428084daa073020403f8592a06f02ec00d8f49028140d675b83b8a06711d421a4f49810201f47a45031805640be0338f290e0540b603d807d02f940ae37a8736a05305bc6bf5027855a06dc0ff421f843e14d449c5025875a3bf477c5023855206bc11381fe837b06f40df85f2a04311241e0854707e1111e03c84470cb5407e091831aa03b039c13c80a0a03706541b281669c9718043154d59a03635641098e4aa037088c10782211aa940662b88ba6a02f15b42b48b9e8e631cc438f501588fa3ee2809c5250a751eee80780cd00fa0db23d9c7b307b21eea808c5c10c821c9a807c07f055e0332806c59b0b21402e0278026a01314ac30985f2a00f032c05c81ff002201c20c9c19302060502802c45707f93f7e2298fde8d37061c34d812ea00706541b282af07350bbe07380a085cf0bbc05b82e69cb3091c2d48e58a0030dec18083669fff026c0c04ffd9ffa3ffc47c857314953ffe2bb857111e13ff652b88f70aea29227fdc2ab07493fe61dc8f570a3d3fde01f80709feb148c29c4ff38b5618aa7f8c54b0de61ba27f7c121062d3fb62ba861e9fd711f426a4fe981fa059a7f3c5a90c553f961b78f189fc70abc1d14fe18b32188a7efc3cb07f13f767ab83b49fb714dc37386fc87cb070c18a43dd87ba004c1f2442581d202821efc425078a0f7a7ecc2fb06d93f5e17d83189fab0bec18b4fd382763f4630a84bc9f9f0be47e14fcd8c2a0cd27e5c2df0b9d3f2617c83189f8f05847e2c40d09b13f0e30a813b06693f062fa86229f7f17943114fbd881a134a7ddc40909a53ee60b084d49f6f17d47cb4fb585be0ee27d9c2af07413ec60e98f669e730b2479c4f539ea618ca7d6c40d1f5a134a7d7c6930d693eb62f18f509f570b641dc4fa985f60d9a7d3c2d90ba13e9617a835e9f4706c412e4fa18e461bf27cfc2d107653e7631883689f37114423680cc9f3314942c54f978b3a188a78bc2af06ca3c5a043c19f1d66021a7cac049013d3e4e33080649b170a6c1528d8a9f2300cc02a80d31f1a04ac7c7c6690c9d3e360b980869f1717d40ef4f898a52163a01bc0d5083a00dc0454f8780620fac33080669f0b13fc7c1c47d09a53e060c9810302cd3dfe2d184369efb183431a4f7b810e3acc0d04f7982120bec0b34f6981d6010c7b44323831e0c8c77c4f7788fa13b42694f758282129c0a94f7383b6077417e83169ee3035c01b841f0115042e0b3810b09a53d4e2ef86228a6314c47a94f6f8c1e18ca7b6c3cf079a17ca7b5c44f07f13da611c80709ecf0be418a403981ee00e27b2c05d033203327b1c60d09ee18da7b0c59b0b293d7e2cc85929ebb17243114f5b8506188a7acc37f01993d5e155819d1e813d5629485949e870ef41f44f2b8b3e188a75fc0fb02813ace328867a822f0104038403980720c3c08b473387920f82397c02b02da3cba392c4570e49) (ReplayFast.packedGroup 6 0x101c040824f2156058c0b0916321f61d3c3e784e11a851f3e8748a1e8e9f1374272808121f643ac41d424f9f4e101c204917b0102092c127910921ce1d3c3e784e111621d2c06690c122d60dfc1c7886f068a212a3e7c74f1f4e02048bd8409049e439c5dc90ef0f9d2ee68778bea8f9f092c122840701020ffc5f687cf143e2f9c2fc80cd218245ac26a838f08f22a541798be30a4a43c47cc474f9f4e02048bd8409049e439c203910909ba139431185e309aa4304877874e912f225c5dc889509be229a5dcc4e109ce2ee244bc4e309ba139444b4fa7a2d2465c7d39182a32f45a48c182d90c46178c26a8365076d460e8c1919b232e467645884e71785466e58b84e710dd46665df84e71159465e8cb834b106d465e273834b141d460e27184e5230620d28cad1471452459c5985147a28e44fa6a1cd43106d1a8e3518310a3270cf455951918ad240e28c7c34d12454636226851aa2cb0d2c8b2518b8b5e30b27d3c2d905160a34023809f01d23e9a299c5fd16790f4e1e9853295230cf45485189868e23928c3c9e9068a273a868c34b21a146161a48946a30721b41a588a0a3030d2c4364b1d86962c7248ec34d123945fe1a788e8a2fb11342e8517b890a059426a5177914245dc8bcc341109145de1bd83b2a2eb113420a517386de0eca8b8c34b16352e1e2618b86a2df0c04804516d8796114c20a516b89aa17c41b4516982c243fa8b3c33d153d45961a4896493bb23e41a189dc916b130c45a513b8692207287dc4670c4617942ef83672276017402f80c321f5458e16c828d08463e9a8b0c6110ac5457e2e882d50afd45762268516a2b70d041a6890c92170d3448551598ae228224b6c96d16ad455e2b88baea2ab2c2c1a28a7ea2a704e425d5151832a0e828a7cb5b069225c28a6c34f11d5452e1a5834d125d452600981dea28f0d2c8a2c34114cd433e1a590cea2870b44148514188fe009a89fc9eb068a274287ad0f513e144f689289ee8c770e4431d513b9e72174289cc611096518ee307863aa26f082c2a551358c16158a899c613066544c626484b2a25f131c5cc496f869a25ba896c56d207144ae2638b94a25316ac2b68eeca24f0d2c5955125868a2752891c5710b81448638685bea23b18042d5862898034474600511f81de0bb288ec5ab17f12e9e2d485af174d30ae2d485af1855446e2d485af17f544662628b70a22f12042f94135826a12f288ac8ef22270d1c4ea511186962faa887c04f07c125b61a4834b12d924a61a38928906320241a38830a21b0dcc3154ebf9d7e0542885c33d0f3944260b08ea509a9441e2d38bfea20b16a42b88e9ea20735a430f85fd1471425684a8baca2030fdc2b147298e52187a87fceab09a943f62d48eec94df0d2c5374abf867a2afa621cc4316a543ee19b83a2a1f31ce478c50f78dfe1ce431550f5868a275a879c34b1881310e1a58c42a1cf02cc04990e7004d43c637a86fca1df119c28d50ed8b56392a875c8bf069621ca874cbeb06962c9a873c46b05b610e40278290a1cb30cc1a58b42a1c70d2c59f50e186822aaa86fcc3306822aba34dc0550d3543761a58c02a1b73e8481c50d99122435e2b8888ea1ab131c44850d3898e2e82868c34d1251433e1a08a6ca19b06dc156826295370d0454d50cb898e13045c550c98e46187a863c40907c143164588341109535266688d490a2234fa861c7dd06821e4a860c24b02c603326a1c8b1199f0d2c437450f9a86143c2898cce94df0d045374d43999a14446a150bf898e282a83dc9cd068a282a201c44908053dee0698f7a9eeb066c7ba4ff18ace3fc282bc62120ad3c263008f0880af00d483d400980ae002280cc56920313e360198f8c8c97038432542c381be0b0a0f7c29f03dd1c2601587089e5b08a47964401887a10020d6c033035942f62b38ff4a1770dd476e412b80aa04aa381c0d10e050d5e01e83569d530ab475450a9a15242cc05050b9808e078285bc57907f142d620a802507a23ee413050b38022004c12e80cb082942c631986390bd20d9426a50af82c2135a856c161215713542f8836ca15302dc05c825d004a1052853c2b5076d42960e58272a1470c0419950a1856a0ee2138c7010d2a09c284fc3870b6142762b581c71fe9426e010800f03bd42660d78200a12f17c419b4f2d80823cb2778c2271de13afe75f815283cf06a410581e6a05314047f54e078096049a6bccd792052381a798c6070bfa180c6244baba12a3cc45d550958b5616a45d2509394062dd408988888aef2e842bb893892630f64498509197fa0f645e8508f8ace15c45d450179742405c5cd508d8e8a1702150c1a90542079a845c1b103b942260cb8fe8a10f14b40134e9f8bf23a7c3144f6f87863ab2200c3bf08321002766c1b71d990e6e1d08f6f0735207e2cd852f0816163a403c807210e207c0e4882aa10f07140e3883c900f201c40c81cb10110cbe2ae8559065e18440a05085a10a2c9c2618b46a10b13042628b30a10706bc1024ff18a463fd42d58ff0a1030aa40ff507f809202720f4c54703d141f60b9808781a6021a6bcc17302d635e20d6c17320f9002603b81ad001141f60698088a0f709b40455079848e3a62784c5ab0a910a7614e8f08a0ef16843115075830e0692839c5ed0bce12e2838c5c70b0541be36686828ac3))) (q (ReplayFast.packedGroup 6 0x404c2488310a3bb025c0c0417f82c210240bf4c2b9856477461c520385e6182437a520189ba30128ffc4dd145547f67868d7c8c5f47ec37d862ea1ef43dc8fdc5250b1147e60e58273061347dc6be417f82fe0c22380c1610e02135a88cc1611f72136476c9118a3ef1a54378417f823e025c0bf51f582c213647dc84071db2142a8f9c42702f947960b091e4a3e3141420384d6a3df10940be51e782c2479a8f6c2fb1fdd46b68d68c02a3d711fc2f951e987fe0f5c21851e785f647967628ec0a3c713ac88e4fe386da3f8c1b451e18c022e128efc2bb0b8147762d38c2ea3b728642718a28a3af137426f8a0e9427287c2718a12a3ab475c8ea51d98b52181431451b5870246d28ebc4dd09be2f0a8eacbeb09c62f328e9c455082947461a08a92a39f17ac31a51cd867a2c4a800d0011d9a183c851518996be137c5b949cb8a024052471c8e3068a4622471c8e3069e272a8e5c5ff0bf62a628e4ca9f067e25528e3c34d0682240a8e2c341120d42fe50090bf13f9243e487833d067e24b247ec34b069a0d0447e4ed981763b628e0c34b069a247a88cc4550a1540ce03d8081016202fc81950cba382432c88c8b7ca387005c0e08255019947065b98b9709862e028dfc3f70ab946f603e801d21cd46ee29385a70b1127764ee89f689a313444fc4e9f8b523a7a184c3070612009a8dcc07d00f605fa8dac3690bd64662539c3810769243e487834914e546a621b80e908e9469e153825ca3330e0431a506d8b5241b2782c0551e093b262fc85ab0ada3b22851c37b2145464e2d5856d0b7d461e8758341069629aa76cc0c7033a3b6287dc30121f54606180839106d122ee45d84dd09c222b28bdc3010722183c87d48bb97ce139445d46f38b4a188a24cc523217a1ba43778e9d0de61c9c88e8f09093244b28bcc37b076945de5d68571173945ae022809ca2231a3c3904a55869629522edc5db062143ee8bb8366a1f3184c29685f2a1e30e8c76c50eba3262d1a858c5ed0bd242c2874d0e70bd6158c6678ecd05620daa873c36d06d20abc12e50dd868a273286dc341069a2422859cea70c3d42c60fc8562a15b17bc1b3486d90da2c64273887290db137c270886c9f4f3e9c50984e710753e9e26f84e110693d4e16f823c9adf35bc2b490da999f15642b1857903f9275e1e2910e93130d044c1489b86f6209e0fb8fa68dfb23c41a389d68c730d044c444d1869e23ea127c639049e167c2d08f532332209c12785a10b3e3d4c31c84d11162333c1d390f889a31344127863909ce167c5e144d1904e18e4127859f00321684310889b09ce45ec87581cb21e243ec1ff900109a209145de8f990ad21bf43738ff4913716842cf84e7134d209e12785a10b3e3d4c31c8a0f09ce20da31cc24f104e227431c838109ca226c2cf90ad1143138c45050ad8b3e43a244ed0b12159226e31c83810b3e18ec44d84e31431226e2719186904f093c2cf85a11ea6209c272889989c62272413c4e3104e42cc12785a10b3e3d4c272859f22f622841ff86210b4200642cf90dd0b3e22640e585251136439c37e86e70a7215a445050dda30213448bc4827849e16842cf8f5309c6167c2d084e5104d42ce12785a10b3e3d4c271859f09ca20d2268c613010242ac80084d1216606f48b780269ea71c04856439582c60e5426a88a98bd218da210c4dd109d093e7a9911122d6108412790dd08ce145c8b484bf116620a445688371152072c8d386ef0e4e17342b28d69116143761ff916b222246a486e916921f322c44378341069a212c8db8812a1bb0ffc8b59111235243741ff916b222246a41a5833d1162302c5fa8beb153e058480a90ad0a4a0c045ef824521f2162a8d4ca25106e28ac5108a1f02c2405485684d5143a09142f88f9921f30da437f836f21f1444621090ef049e45ac88891b509c22fac59386230bbe46a41a08a94a36f0dec16f83b2a36b45ac8d95111a366138488851b389c2287a8d8c4e117d946be30983368fff11f43ff516b884243bc8b584e522d222fe26e88bea35b1374619516b884243bc8d791ad09ca093c8b4916b09ba0d04427516b89ba45ac43951af869646b62729169106546ae26e883aa35340041bd9176a34f149444a8538a34b11f48d1c615027612da8d0c2df0ba1467e76b83b8a32f119c28b518388ce1732170c2e1059a03328bbcecd214545ae800837b0c463b342ef90a2a2c729142d78a3ca1d7139c5dd50c589ce283a6a1c4e310d9108621090ad22c643ac41b8d43200243126a1c421215a43ac6a19163884243ac2738a0f215a2f0c1a5919b200243ea875d0ad09c6139441a90ad09ca138c45084e509c643ac80091788147011c051510986822a5a87dc341151543c61a58b16a1cf228c6b7889aa1830d2c43a498586822612854c4c3098e30326b7c5270b5e161a44ac5650b99108612783ff048a35bc86089fd0e0210844564701a1522ee2210c829112a22a40e58f990dfa1c0437386952026108413950c189ce2d7a6b7c4e309ca43046b79169113943068b488a09adf0ffc122824f2152138c27290e71f321c0434a90c121e245a48bb8827056a35ba878d0a909c613948608bb921d71394874c4e32301439e5dc8898a1832ee441a50ab86020dec1b44fa78c26428a5dcc16102f9093e7a9824e8e9f177c319424f9f4e) (q (ReplayFast.packedGroup 6 0x28ea179c30706d6309439b830706d61f3c61291e51476109c17990e911b5109e0b090ab21c50bce183836b17c61f3c88c85e31476138c5e58c25184e17e46108aab084e0bcc79587ef0b52308a39bc2fb0602438451d436b860e0dac317c4dd17e10dae26e862f06020bec1b583070e6d26260d88ede8c5f46f4317836b060e1f3c26e84df17ee2eec0b090e922323b141b490e706da3b4c4c48bd70bc617a42f6837f1d9a470c2758f2b080e2fcc8578e9f0ada115c2b2855917dd1cde8848a208dc33b347d4462f86d60c1c31787cf11b61f3c1b58ed909ba0c1c4c48bf717ae058488c85f909d60da41b684790bd20dbc766862d0e6e1b842508129066d262685487f1898a2f5a351c4dd165118be18082fb219e43d2183c62f05f60c0454d830721be28fa183c7f1060e0dac54d862f06020bc44c48341152a122c24686a2931318bc3f8836b15360c044c447f1953618bc17d836b060227542ff87cf068e23bc52285250be205848fa8fb909b213a41ff8fb51b2a16a45204307860e0dac3e78a9b0c5e0c042f285f11f7213a41a08a95156a138c8828a8d1e562ac2183c36b153618bc17d830113aa17fc3e78a450a4a0c1c2f785e50be205847dc84d909d20ffc8828d9514821fc48b14a9b8c5e0c045e6836b20be137454d505f8c5e2f3417d84dd14491a8e0e586a320253d4e7da88e6979b18bc5e68f4906d63d4c0b085f109b20c041a084dd09be1e4c0bf8a8a9ea72f347a489cb02c218bc2f884d9202a0bec2f58f53097e417c0bf91d69ea718bc5e6901509d2272c1b582fb0bca13748eb8a2b1e5644145134bcd8c5e17c45e691f50c5d2f360b091b522312abe30885f3130b14ac843462f930a18bc1b58f53179a0d048bc8aaea0db3c348364f539ea62f3487490ca9ea71f3c5e6836b0c5e0584855836d048a0da41b78ec5130a0d341a08ab5120e480c6b485650ae23d4c5584bcd86d626143178bcca087130c6094bcd86962c224c3d0f9004d26163178fef1401236e8f390b08e771cec25046fb838e410a317c62f21d218bc1b58bcd1fde05848558ec506d20db437d88db098a131c8e848db82c242ac9048985048a0dbc0b090ab24060d041a68d6911b615942b88f53130d48260b090ab0bf2072c26e8a9b02c242ac60f8341069a15942b889031ea62a7237dc16121561f3c88c85e3048a13748eb89d1143a289479584eb0a4a1bec51352079f6a23b2901c7210e3e078c74e8f991dca0ffc3ca462f8c5e3b648f3c16108fa40541b490e709b2140c27f838d002e009420a8ed30f7518be31791e706d526b626284c71359479e26e918b86962c123a1c7430e3d18be5e68ed90c4a3fbc0b0911906d217a42f6838d071e05841b68ecd048a439c00b836906de13748eb8a25143a3b4c27587bb0c5e101c2d784d71e8a288a76ccbcd0c4a3b64858c1612162405276ccbcd0c4a109e0b0911906da3f8c2f18ed909ae1c040be84270c4543a68de81611d8a439c1b68ecd240542c62818fe2a10b073c0eb8026979b13745e6497d941a0d0454446398c7225f27a9cecd1ea5244647d834112212f363e78bcd06d605848558ec515420d047608a2a98670d2c5064bcd86d61f3c26e81611d8a2ccc76087f3869628aa1b5c36b22891fc6795916d21d10dae1b59085186617c43f987f102c21364271817f179930ce858908523ce290c3e78c3b06d626fc0e587f318660584855836d1d8a439c5598ecd05e61814901869d182142c68428b470f9e30cc8f38a430fe630ec1b58161067a0da41b68ec521ce2acc1b7838f048a3b340df84e3179a3b4c8e1840709b242bc27484570c5e42c48c5520382c20db40df802506d20dfc80a847d09fe13648e18ed308292a465488b22a3eb05843e785f1060244647dc84d91e9213fc28190f1018602dc0bf8415002602840be51d98c2a3ba28b3c59f0871421626e836aa00311fc804436b8f9e2fac80091e714520dac8bc8a9e86d7300c605852502c2459c1b4836b0be217941228fb909d2137c37d90851785459e0b087dd0fbe0dbc1bf837d09be2f0c76980cd080e413c26c8bdf08f2480c39b8f188df716a48ec86fb0b1140063e78c0b17d6479c5148b3118061f740b084df17860cf454f830106d20db4873836f071e091476681bf1da6403c20384d9215e17a427484570c5e158c2d78bfc8f9f1f3c8b391f523da28ec903834120022aaa903c7cf23ea459c8f69205a1c628ea8faca7322ce1f3c26e8b2923da45ee1a58a20a2cf1f3c8a2cc2509ba2fd23e7c9cb0f9d3a4677d8ff486130c2474850eba1d6290a89fd0450b9e3d5c2e64a9195222862327c6bb0c9d44962848632a10b3cac60347cf94e61f3a821c575183d1f3e8f690430f9e421489f834b22f647b482187cf210a449489fcc33137e304452181cb227e45ec559513f85e6182434e50858f9e2d1c4c98b43166a27bc0e590850bfa307c2b48b410fb60e4453582f30d39410e26e91ed208645148bd834b227d451651481612302459a821cb31164a27ac4c88b2d210a17f40e58c1f0ad22cac3ed83912289307e30f8ea71af90bae17580e702f930361ec8b6a8fdf05848da8c271da630843f78c0d23ea11ec2f485ed0be20da41b6836f06fe3b34807862b080e1cd4857867108ae149c2b18c1e8e17410c385469d8a4a11ec31e86e90d3a) (ReplayFast.packedGroup 6 0xc7c150521d808206ca90dc2d7058e033290cc1d30629485e89f87daa42b074c7605213880e134a1c4c38b07120332908c4f10a35483e16583b08e631cc46b4520d809201340bc50f180f6020421b4fed80fa020426c413d827a12e487884b69e9729547f6477180fa020405d8f4b0ee1482e0998336a413184c0fb855a9c5303940504ab1956239941d78e28a4070d2c86e5187a30e44f28fccb0d0b5e2c3a33bc6770c8947de0198189010d47d60a48240a31306741d04f8589a613647c2819701992d8e8c484dd09c62d8a8f9c6130abd47be03780f0a1c33d248708026a3d70c048ec51e78c2a47aa47ecf3111f942be8f3834f215d479e4f3834d123546168c28a18923b24744f451e5835e476282fd05f14a5474617c900884df091c13751c3960a130c58351bf89da3faa88bc611222d46f67549120a31f01f403f836c80a3047c028510b8102442a8b2c1210301458e0ce8368a29b13744ab4993932213744c9514b88a2142a897c5e90ab544862ae89951d75243e0af890e854f0a9c12f5119932a46fa172c0c705c944460d88260a2170f14013510995a6131c567412d81ea04b2882c2af04c52af63168edd157943d623384249f9b04ec8ec8fcd056207fa878c45707f143a62048430a1c7039c2e850e1890a057c87091d309b1438626984d5082a057c75e415b82b6135286fca7914fa131c54350cf8c2629542f950b586e629725a3cb47166142c648d90af8696239a853c3c316b92d1e26e8b469eeb3dd40a5508792ba0d2459d505f89ba405280ec34d124140568e0914d13d5041e19b81070be5404605b80b507413fb630a9116823b04740134f99933e131c4cd4b5d85fa0bfc0134a5586060c14013491386ea0ddc4894a5394aa294a4b9c15b02f51346268914b12e60d245ae4f598c2a120418285f29db342fc1a58ac09da72edc8978b7e9d3f04ec8d184bb08fe0fe26caca9b1661356604d84349aa704ec1984c3382420c6a60dc5f106652fc67e984ca970f42fc5608b2186960cf45434ac196262afe58284c716112af63008abc95630ea41d58e22953725541a48a2894df056c26c4a5b9ab2089411182151aa503fe07f81010be513462688a5a94b3357c3848da091f7277c1a388fa94ab45948c78b4694a7290c477834f13dd29461b990ec944b017406083a106612776047817c921f121426a48fd8bf6306a471c8e3121e27723f9c7f31665238e47e88e286fb0df47ac4a1b88ce147a4bac34b12e927d65f88b2e93b316a45db49ab803212fc4d549d598662c524d5c16102fa26ac2168423138b3aac3e749ab8a3e0bca4cec99b098626724cccb8716f12656308855a92db35a430f834b0a65200e1a58802913b17e42ff8ac0912b064c0bd48038ae22c42380c2450e011f3e0b084d88e030ffc2c546f392da294a2c3c1cb039223821bfc5250b0d05fe2ba857112790066179817f06fe17c42f2862300322afc1bfc17f02c20dfc54d4639a1fa2d5c138c36f214d05fe1388ab104e217940bf86f2884f17e439088950c3d09c6213827102c222744ea42eb85d60d141a589d885d729bc4f942719fde200c0b084271d8a0da4873836d02fa0dbc12a82451d9a020c1758a2509c609c431c8a590e021c84901868f14a242944e247018bf235a47f68565069608f447b463982c20db4873825506d227d459087cf06820e3c538427185e6200c7f78161084e236c1b4836f06da09140be8083144a439c76684e304aa0bac7628571132a09c452a8d691dda1c7c74e8ee509d242bc38084230a3a05ec0a4823b1d76160c2ae8baa84e315c40b0836d21ce09541b4836f084e43f413889ab0f9e0e3c31c427182c20db41228427057647e41388a1a932b15c44cc89f316b2265485291111ad1308e309855a94b30d2c52c49998ae243f44fc91f9133128966118a251b2a2fc2512c34b144936562b890fd145647e44db4c2393d62cbc59689910ae247e25f8c34b144d2f36842831496af16a48088d6890070bcc40185f10bca2d5c311801915612ad61ec8b6c8033058426c8019205a3ee427984ef233d2ac62f28f2b0be22ac455a4b5790062afe2f286f30bca17c4311816123e613620bfc5f115620c042f882f302c23ee426c84f3010243c4061817e95632ac41794ab5860217c417981611f721364279808121e202dc4024ab189e23ee246dc4ed2029200e40190e911b5295e4e381cb14ad28fe375912091b7272c46d47378e6e1e2a401c427100628fc0b08a9ba1ce0db40be8011203a0ee251fc16113ab0db44ea8fe305e60584873801102f60db476680250e0213bc8f7851f082a051426c85e9066d275617980c909e642d48574803884e0dfc4018b5702c20da4873836d04aa1f3c1c78abf1fde294a401c89d100527268fb8274913b167c17981611392005c873480390060bcc0b0836906da0dbc12282af0f9e13cc1c790af07fe3e6437f8739113a18ac2d48bb2913b180c3028aa890070bcc401889d0b3e27260b0916906d20db476984ef09e6403a44ec9c916ba313c15d827185e605841b4836d048a0abc3e784f3215e05f41ff808304e23e623f7d0a10b810dfe0b0836906fa0dfc3e7d1bd05e605848738ed3002e033420384ef215d1ec677d90bc8e6f442c3d84393872618d2234c46908c20332213c2f306d713c444e43078682)))) (q (q (ReplayFast.packedGroup 6 0xd0451041118326428c7c04009801249ec0d68359022208e41dc4111821e12fc1ac848d00da10bc0888d25091e0fb2246c7bf02990fb62f285f5217e432c8ec928121bd0d6625f810f02a506b625f810f02a6002493d83b91d6e08e46748009022212fc2ef85e50bea178c0e1830f047a42fc4ff91d90f9212e2088c22d0771002693d85f50e0e01b453283dd085e0f8420b802507760f141ac8d2f1a6e096c3608009045233a4187848d13f90026328927b0bea33ec5c386610a2e0c3c6688115022233a40d6800903c2323413e8d0286b30d64383806f00da299421783e10776081c2bd8eb5046208e429f8661061e336466a8cdf052e0fb43638ef703da0d048e646618bca17d43304b8799f612fc2ef85e50bc632cc25c8337064233fc5544a658e0e01bc93d85e50bea29946928eb50462337418786618cc2282c4f391d921b929962fa848f16fa462c4fe47bb96e6044c4434707897e043c0a7848d0a2d19862fa8cff146d145e2fa9195027633fc5ef44158cc201a21f4c42b1f2902263288088873717d494343599f6a0fa493d8b87097e17d41cd87bb24ee3d8c1ac85170e0e0334166841514ca465c1ee9195091e348c6938d071a22189c1d48b148e0f13e428c451789ea119428b4359897e179403e807f001a007c93183e11a4a32ec6818d17091e0d643834a6587d213b43dd4a258bea2df4505811311211eee67f848d17bd10562ef85e51e350e6e1f484150f760e5c1c884f1097e12bc1cd47bb897e2e1c1f484150f7612bc2ef85e50c42289453283a11f660b3415885cf066e1744099810f0c4217d40a9806d1d6a0a2c87a818124e2059c4ce88b7069620e2532c4bf07d212bc5c385e50bc6463c1c68a6501991eee25785df0bca178c93b91a31dd213dc27a82b10f760e8220ac4bf07d212bc2f085e50c4217d420a9147091e33fc19c89d5073a0e8c7f18365059a173c2e885910af2119c1ee8d27240647e267fc5f523861cde1a589fe895f067428c441587d22e1c25f810f0bc218842fa87d90e6e146428f819d1eae11942338f9b0b9e403c1ee82b10af205342c884af082a33fc2478a29021e4a140bd84ed032533fe31085e10b2233fc6788d1d1a36349c2c2854718894a162769284a50f28dc942cbdf022622da1f4c4bf021e0fa40a65283868242fa940c34116f90fa61f48fb515810fa6865813b21be17d41f452638bbe178c00f80bf216e12e409d9036970f12fc5c3846d0a3d2e1e7da806f097e043c2fa90cb24c62e1a869cb8f21a62dd293dc61d24f549fe31084510b9949f6066819702f549ee2468b7ca4f32dd42b88b7a8fb3043c2fa91b90fb21f7a93bc5df0bc6017403084b8a4eb0b340f9824091e715a4479527391ce044c40752718bea2c944f6811310e10d7e17a824706bd26562c18994a3fb47f47f346ef856a1bba0dcc56303720c942f94309848e0c220dcc2b1037149be07f8026a4db0e44413508989b242242694f4b9e96009a935c4551f11458e0cb9162a4d3182c2ad473b8c2a04ec25c44eb88f6180c78c84eb09821cea714c03d1c51499e0238424a4cb0ddc17b835aa4c704ec0a7521f8a52487a930c423008a109260dc5e91835497e11481af06560ac40fe520f889e0ff27eec3890c6d26764ce8cb702e631e24cec16f02d631ea3dfc05d0a3e14641dc8fdd24be146428f8451027601740cd920f077213a41da832d070e3fb42f185ed01da00343df80708ef726743bd520f81da3ab400f8013019a01c41c1920ea4bf1f241dc441583361054276802302813b264b488f9039623820e2c1c5038e292a3e4c05d0a3e146481b8fdc8f7f3d7422c822d0472157c3e087bf0f8a3b243e44eb381a605cc0d68eb3034d3c3e0178066821706541b2810a80cb3c3c032525d8056019a064c0b5019211ca92dc2f706b949660cb8166a4af0cac1d8471b81d60ee2156c0e10e3506de0db82ad03f9495617c804b062d494e077822d00e116fe2df840106fd457627884d494cb13bc8ae84d293d327a4532834b139d27a61a2834113d1494615a85c2a49f04ec0a8524d86660cdc120838305ba3d92925d24514aa4762924c43d08b9491e5ae802702360c5a922c52b07e6157a8f2c2f923ca3f32921c5fb0b5e18a2920c1c31ecd40ae815862ca3a317d48e84a3f8b5228fc6be523f87060eca91ec5ab217a1d163a29122a3f707dc309917d8a52156a24cc56d09313e3e8be858e9e2311ac7884f83809a1cca79fc38507613c3620984d28fdf43b478690bc8ddf149437786ff23f614e239cc5a90bf20ed41b78fe70e7219043f746778a023e0a1f4c33d217d038e0718f3e81ef00b407b816b01b2056433b8066878301fc15680cc84b711141e083e8837f097c12d81bf0b1d04ae0d68f8f025548ee16a81e0a473017402d84cb02a13ee626e87b6944b030c02f805d144a0c0419b4f9d8bd617a40b08f9d1f7148de1a58780a46b017c02e83308e971374270874aa46713743f0478f86821e3a24fc47b093d48c606c819f1e1e019a916c60d00c2017423e922ca45f13a4398522d8a0212f2915c05f00ba17bc2f38336a45308fc16881e0a3f747ec0e182450515489e2d082d90b9d48963098562a447191c03352219dc2077a7f8c6011fe1487e2cc85909eff026c7bf405781aa015a400c59b10013e360698f8c8543) (q (ReplayFast.packedGroup 6 0x33a411c8c5b09ba0192213c3b506de0024247830f01ce0d041a5834d094e044c021810f0c42241440a837b070e06040bd891712be145c0aa8f1d0bf2338c35986b70d621c8c39e84270c3e18ac2db895a8087043c79b85bd0f0e010c405877f120d1e1e1da82ab1e6e201c16e84dd0f6e1e6c427897320ba348a2decf37021e16f440387888b7b17d402188e2894f123c073834d0696043c1dc85bd2382248408984a7030220322dec10f0772123c073834b061e0d042de8b0680cb01940d345bd877217943108f370fd247643c388ed03ee17546748cd919c616f480c8b4e8fd317d48ca878989ba29aa073c83901ce0ee459d8f37168d129e2fa89ed11c5039e0738b7c8737010c53240e7856a20e4247830f021e177c0738789044e08cc0a584a707362cec0c0817b076a0b44041815503260dbc4de90a315ea1f6613a8faf1e39129e08782330296054c11a82270bc2177c79b84a9094e157c3ec8d49172d1f665d0908f16263ed45d94789891e0c3c0048ce501ce081c08981151072043c3ec817b073623c43c447d999c632f407082070fb20c741aa86a90cfa13740d347d98f122aa40c987d88f1332f41038f370f121f640a384a718b6339c0c58f2e8fb3052c653822d06423352073c48f02260c3c004810f01ce1f6479b87e9067e21543bf8ab28fd33cdc40e89650eff060428b8cbd19ca338c2888ce706ae1dfa28bc5f50a2d1f664ae833f1551039e41c87d9091e0c3c004810f0bea010c1cd87e9167606041da838501ce0aac066851719ca132c095c4ef0a35010e18e810f0276052c075848d00e20d5c65e8ce3194e010c63e8cdd083e04aa41cc48f021e0d2441c883b11e6044c478818113a625744f6c13b06ae052a4e9c10f107220ec4038b8a91e717d45ef8807153523c6087839b100e207241dc839091e0c3c41d810f171623b62ef85e51dd204ec0a58229091920ee66c83af197920e6247833d074e17d455491951e6e1e2626e8ab2891f17d42478a370bea3cdc3c448078bbe1794774813b045a052a3c4ca430bea142626e8a28891f33fc2fa8a03091e18842fa85090aca15c42ea8a088a130ee42fa85091a1a33441d789e68a130ee42fa8efb0a12279a3c3c5df0bca3ba409d8231029514261a285f5139a177c2f28eb4891f043c2fa8509074e0d143c381530296123c67f84c90276137489e4787869e3c6c2ef85e50bea08b43c38ee913fd1e1e1a285f51399142600485090f0e1e247b180eb00b6177c2f183b50556201c0368fb505a208e441c883b00fa03344768147096635141fa88f291db177c2f18caf097920ee28d810f0bea05ec785899d107a20ec86b8d489073043c2ef86210bea178c09c8195097a05ec2178f0b08722674418c83509c620da403c3b5021e17d44038385032a05ec1ab899d1061201e2ef863301d60ed415588ed00b6201c41c48ed80b617942f18fd300e200440068fcd07ea033241cc51b0c4217d488a8d490b9a3ff2403c8391ff6201c1be85f50bc6134c208824f0b0520e62ef85e50bc63ba47e985530afd1e26075805b0a3617d42f18789143a28bc4f68a2d076a20e41558d49047223b41a389d31cb20e1488180cd0e421bac26984070822284451983d91fb51e1e284851b021e054c0a58787099520e62fa8a2f146a15d490347878bea12a409d8f630f0e280c2ba8f5322b11e1e2fa89cd0a3617d41a388e714023ed46a4822f8bc2177c2c1857b045e158a284c009021e1e1c28481530eff129c0a545098bea14241da89e68a1303ac02d84e90bc2177c2f285f506de0aac0ce883913e21dfc066850908ae27e41d187311dd215942ba822d0ab223c241cc2ab01d620e409d903709fe3d9241cc0eb021e177c2f286210bea053426488391dd208b41ab80710302010c21c8fa690730674075805b0bca20e47fd918f09fe0df241cc3810a12345c1c447878012043c2fa89ed076a20e40a68787029520e615585f50f12043c2f18a3902f620e44ce80e71eca3e6e22a84d894730dbc27480090bea064c1c38a391f361cc23c3c19d05560dbc2fa87870f1213a407580cd1f361cc451c84fb09953e6e31085650b9a28d27cac51b17e13ca6794870297d713845f54f638bea279a4f7c9eb09ba27ba78dc5f511cd3ad675a8ee89df718842e84eb58b0634de0fb857a9a47177c1d291250199346e2b1857a9a2f188481e8084946b17d451785711469341e75390bc91e717d45018569140923c62fa88f311e133fe2fa89fe9977421c1a5901c995f0fd46f44cab809210d23e4c7c9195e32b406e8f86970f158c2bf4a658bea29948e48a2894cb471c2fa8a4b93a20d1c47548f9869a444a403c5e5003a01fc006807b231e415c04247c99962172c65541eb835208340f547bf8bea238a004c4bf021e00240a947bb949623e40e3897a8e3b013c38e83e08a2f0a040ed448f8bea287409d89d080130024087848f0a2d1c1e2fa894917be0d3450e4661869a240a28bc4bf029a17d428b87bf219642fc09d90df067e0d044aa448f801249ec25f810f091e0d5c0c087070a3e0e7c6628d25091e12fc08786210bea0d5c246858303021c1c28f839f0b9633743308c808e0f17d485f811321aa1eea330c1730522201a246c5f50082077c0d881db0c420d5c75b828c87db108c074844d08e50d6677d8536835b) (ReplayFast.packedGroup 6 0x33a467580251ed6337c2a081ea835703cc2e582d505920b640d58f2104ee19b47b5820d1a4a1efc6a58cfb1a0634bc18e83bd089607bc2a38714841b09240f5cba9127615d45cd41ab99d233ac66a8543042e24ea079c0f307b904d62fa82db0b423ce479d807b02631e9414740f385aa16841328417085620ec13b903118f9018e9118652805f00bc164802105aa177c2f2806301f60b642fa88e3066e07fc29f831d01fa06ac84d85a10b6a03cc08680dd194e32e46718cdf1e0210fc7c3867319ba1b6438c8ec681e700bc164802105aa177c2f2806301f60b642fa88e3066e07fc18e81ab213603cc011800f003617842e585590e0a060c1f080dd194e409466e40dd8bea086c858829c805f0b5403180fb05b217d4471831d01fa06ac84d80d9194a32dc65e8f01005e086c337864900d1018e0d5806301ba04c40a5410d8aa6173206ec5f505aa0b6428882d50bea426c0d586850592005400d8f39026a0374011800f0b6a0434671843b0bbe178c1f08cdd075a193436c845d08be10642868ce10996115422984bc821b17942f1810d05b20b5407981ab0d0a0b2400a801b1e7204d406e86d30046003c01085a1043e0f842e6843b056a15fc15181eb0c863c3a0f5c57f0a7e159421d86690d761b2c0f5820d0646114c2a98cf5080233c2191c53f0bc2177c2da8ccf063a3be40548191031e16cc398829d8bea2e8449f81c91415083629f8d2719fa3e1c2a98d3083d71a04334820d064607ac82a829d063a34648018d04854714fc65a8cad0f920eb42a9864319521a041069054843f06ac16a86850592005400d8f39026a0374011800f19622174321843b00a60f8468f821f1a7e15fc6a0853f1f0e34ac22984570aa634cc69e8cf703220a8c223485d9e1e06aa06ec0dd01b2332a09ac0150036177c2f187051e82119409a84ca8d0b06ac03182d505b21a12369c1ab05aa0b64369485588ca432a369c4bf00c61a162fa8511029d199e2898a5283570b5400782db00e206aa096c5df0bca17d4096450f8bea34ec2878a528a8b177c2f283368a2304cc47142498492150c2a28d30849333f42a08cf283570b6416a81ab049231aa220c66718a109262e58c710bea426c62d800f00460f84632853516162e841a789388357316407082d905aa1efc18e82db01e60b242da81ab01f603f408c8c5518ae063477c86730db211046378119049203ec07080150036177c2f285f508ba10ec066819d066a238a124c023001e105c1f1809f18ca107c62841ab98b203842fa82d52136316c16c82db001e008c00a801b059216d42888c73088606ac369845d082e0f8c6328419083e31a4628845524fa027a0d5cc7318a6005400d85e50bc6099434286511f1a314413c8c5f053e06ac124858518d2115406684cf02620432288cc5908b2146c63785110bea294a220c4410046003c325845d082e027c1f18c7b083e3312427d273126520ee147866d221d20e68139023051d12a622784a9026e0fdc00f87049013108c8b6466d804a004c82b466b863a238a333c66b0ca2099420b808b0e06034c62c448d828e04b619b88e2811b01c40098ead092a00a4007803f06ae12342ef85e509920cd40c084712036105c0468c9718ea3254649821d0a6a05b440c408d8bea26740968653011a31f410e830f101104b6333866d025a329c01c8ca2904b0d5c2f085df1a7e323465087051ed63ab409c855b196606dc18e8f9119a108964128e43044a3532412c21b043a355240ac36d032a0d9a405c4dd09c2204a403c7710199042608481668ffb0dd485a47e99336139441247d98c0647823e8c3e1078a10d23a8c4e509ce2ef23a6c7510e9a1f2e3a48783824246e23abc34b0f051d4603e807b001a006c3a8817d024d1d463a691b90e911d363e287c10ae21ef235fc07b00fa05e43ab86bf1ac91d263a484e509ce13843e58daf0fa11d263a684e309ba1d246d787508f4b003400e923b03bd1dc605f87708f4716743d142898e0e0a2404246e5810201fc372479b8bd617bc2ac479980f601fc70247898eb613943ef47879ac636a23bfcd7b1c0605bc6d64779810201fc2cb41a182da0682383c07f00fa3f6235fc7790ffa091c3d2462183a630ca30cc61910be137442e461989c2139457145bd8046120c2dbc4d924b2134a28bc87b10fe43b443b44a7964e1384437448fa1663f6a213c8bf11610e6e21c843507ae0ffc3fc4233880e13bc26941158b460b1c90d8469080e10d2073c4c50011010e087848f061e039c1a0834b094e010c08a839b100e29e208ac5e10bbe1884592870717ae2a4c1da8fb5070e0dbc5ee8be10ae217e43f791fd17b22f6c0fb80658ac63aec2c74043894e123c073834d06960d0418780090226010c5838009091e0c3c073834106960d3425381130086043c1da82ab00ca1e64426879702f6065426e86bf02562a8a032c4a70012123c18780e706820d2c1a68113008622141da838706f6129c21382d11f6a0dbc004848f061e039c1a0834b069a044c0218115056a043c8dc818102f6020c0aa8517046632f40328ce284670b7416885e10bbe17942f18227046608d4023924d0142101c269920909d213bc2db8c17225230522dbc5710e621374609451793761f64579406581c20d341a580650c3216dc2b88c1715e218ac7928f1c80cb))) (q (q (ReplayFast.packedGroup 6 0xd45368377159100d61ba837314c100be1019083048500b609f8615096d0046016802f00223162017c5f505aa0b644718035002217d416a82d9005e00e407b8c9501ce333201cc1b7005f0b5418e8035002200bc2ef85e50b42051c6528337066a02341ab8cbd192a0a3c0c0901b196e26747808665007100d616a82db1fed00462fa82d505b219ac021801102960b540168011008631540318c6b01ba00bc16485a1006a043441c81ff007a009421d83f8806b177c2f2804305b20b5401680110f7e0cd462a806318d6037401785a118ce10fc01e883903f200d40258f8a806b037416c82d5005a00443df85a1107231440318c6b01c2010c62a815900be0b241328c5b051e00d40c1819d026a11549358c69219a106c1b2808b18ae05b40ab403d830e03842fa827900ce05dc62f8c5700ee03e432f829f18e500460ac814905aa0b642fa88e305aa037404681590086018c02f802f0bbe17942f182db0592168419a8071002200f40ff810d051e060480d8183033a3e6c09a41838bc63e52046c0410259010e031815901ba00b416a82c905b209940a38129097e1efc0a2832b18a6318c1d580430312023462d8f21025a3144014907c811b318c2ef85f5061e27ac4fb88e508f617f410e8c730c6a134431387431ad1018e0ac80dd005a17842ef82d505920b642e58063011a15648118203028e0cac6388c7318ce316c6318541043a0eac493408d89521efa031c15901ba066c02f844f026a0b5416d8063022e07bc096406380be113c09a81830176172c22c802d05aa0b6c16485a104ca07ac008801303fa07bc1cf803d029206041478825011a018c64d41ef80263ab424a8029030600b416d8c55029613240978045088211c20f5d253085e31c462d8c650a6a087449c419b8b96037402f802d0bc2177c2f285e305aa0b6c16485a10ab220e40ff820300f6004419a8f57097a01c46388c7318aa319c6378541093a2e120acc0dd05aa0b6c0ac81eb033603dc10685cb00be00bc2f082d505920b643df8d45026e1d3409a8705065e401a0f5c51f01ba017c16a82d903d608343df832b03dd083686f813b219507be28f815905aa0b642da87bf1a2a34ec28781370312038409a843b08ae49fc22a8d2d1ed2351c69a80591a420a9403c84190da107ae0ac81b785aa0b6c0cdcff7029905660ac8150825b17d40d781de81bb037416c82d5005a31740968cf90bbe17942fa88e3066e050c07b8c9901cf039c529412d8bbe17942fa848c81bb17842ef82d505b2037402e812d0f7e04dc09d813502b2132c232851b24fe115c5c3415980ba0b6416a802d0f7e04dc09a813b0bea31b407b88550cce31aa096c0dd00ba17d416a82d90286051c07b812d193e238c52981370276144c09a8855193904b606e85a105b20b540a380f700ba04a42ef85e50bea238c529813702760ccc09a836f01ce04b465d89fe825b177c2fa812d202a17f423d84eb09a218cc274927f094215943718728825b17842ef85f5025a13ac26886331a8e114493f845508ae3da42188d2d226a34842a39091187904b62fa8d9481cf17d400480e70982365207bc05d0a3e1464232819b026903ce0c3849b025d037616a82d9025902ae27d863280d704ec265402d805a0b5416c80dc80cf011409340638bea28948498575109d00b616a82c905b200b406c80d1197a3c8463d402d80c603cc16a82c905b209940168ce31a3e3c8413b804f190e19b48319030805b018c01785f504ca05640db802d198a3204384816902e6381c64d402d85aa09dc3368265009e0f8c20b802d206231ea016c5f505aa013c0ef81af002e09dc33683e3082e00bc13285b500d6381c8188c75005a019c32686d908ba07ac05580f718f101ae16a866d07c6105c132816902fa1c2463f81eb0daa191c109806a83d716d4325845d191610ec0cb8134836f17d465e8cdd18fa1c240b48173192e06ae026812682b3018c1408cdd00920f7c031828119ba012401785f50b6a33840ac8067005a325c093809b07b9056621e864d0db2117420b83dc80c703cc16a82c905b209942da80310356018c1408ce300ce191c32686d502b206dc67041598502338c01785b50db2192c67384cf197206142fa806701ee190c3248c970cea19fc022812702d20ab40ac8ce501f20514653406384ca0b6416482d501e606ac018802f0bea16d40318c8718fa019c32686d90c96322c0db8c85099e31e40be818501ee381c63a41b788324922031c02f04ca00c40db806319c506de01885f500ce1c24322816902e619447038f71193906ae0188cbd19963c8463d806380c63dc2079c5e105aa0b2416c85a104ca03cc0d58cbd198a334c790827718f619b46608591006206dc20b902e836f45d4664841d0b0a2da20d5c0f30b9617842ef82d505920b642d085b5035614fc2ad855900be113c09a80bb242e113c2f085e50bea06dc1fb8ebb004a004c2c78f1f03be33ac66e8ce103d609e41318c7d086e458c1c7841d19ce336c3138b6e836f060c1328495036e3c840d78ef11f160c7409f80290096019c3218669025e32b41d686430c8a19a4328812f19223e3463b41b7892a060c66e81eb036e0c7409f8ca7025e3bf41d641eb99d617841478cd70b220a7c4048ce1077e16145ce8b7907b2100a0d5c5cb05aa0b240d5902303fe) (ReplayFast.packedGroup 6 0x26266ea82951bbd261e114804100e202dc045854f035e07f430980b1025a016c194892492e73adc152829f0536374c92f8e5092e302b4054831d093604bc33986c907e20eec52a892492bb2574735829f1ca5257614a829b1cb503de07b812e80eb01d478243d1810217cc1e888fc883339ec20c8e8281af163c06b495b80fa2492111c0df075e41d4111867d0d520d4205dc0bb0e0e0e822d9c443053616ec2d949218c2a12e483985f112090af673e85bb1cd10ade15b82bd138d116e1de845a920b479c7a5465d8cba241459d8347124124161a2834312b91b5e2fe8c1e8cbb2414554834f14d1116e02c844b0cb90cd630982f90669107e6ed8dc90a263772070c081083e162206bd0cd0519034e06980d701c2359a069c65308b61b5436b86c30cfe0fac0698de51ad600dc6f649258be624262428483004d1d5636c8ab912120d3c53646d98db225a41a18b508db30d1c1a289248cb301040ef441f87a247421f1c75507c635b420f8df48ca7194c32c86c30db20fac22d8df10a26372a4acd1851645034e7348e211c16363428980d29263130c2638958925f184c0d7855903be14ac2c4492d868e29c2493c97111c20aec49640f7889603da079c0f3093603da48ece3f1c66151c70b491788da17420c6c34b141106160c68dd1030a371a0c6c18d030e38221b1cc2b186104260ca8363021106468968fa12375062e0c581911b9d07f603880b703f923f602d803f24dd23d627384e3110523ce5b284e7111123c6195820491db11f425b48a1a33a139445048e5882222fa2c6c5ed0b1a136245fc4ef09ad0b960cc83b505c922c618d831703a60d5c08b80b522ca3de244ac2f90e65167607784748b2b16742ca487d8bd617bc2ad487b886a41fc218487388b24842437d13b10f9056620681588fb70e5c3ed486587be158a42fc4bf029921762bc85ce90ab015c78382be909f1ff456f466f8af219ba016c4f9005920ee1d082ab0ba120e62ba8b0a904b29d41a3892e901307340ea80268f9302f41d040d181a240fa3dfc37124b51e968ac8a0a8e8746c445944a7894e139426e88728e5345c450a4719923a0d2c8bf45d588ce1752089c113140d1c562769196822721940898ae8896b11f425a84d28e2311f428090290c1a3e0425b470993d22a4225ac47d1fd63e0425a4039969e43cc5244035806a00e2382cb0b14060d2c5d040f98bd617942f880f8820b041407340d3830a034a326cf510c9916f620485bc81c7110c07146f38b323e3a371c5ed225d19be33787da888b111483446d3887e3d0a368c27d13111b2e03d8f348d8f034492e46bb8c224912150c20b05410f0602f83c08d1716647c443e981d20fa2343c05b24391a1623e8f848ceb3b9455e4107860a041a337d021227d19b62fc88fc872b141c1ca466b860643e20d9cebb1ede10d20d0c04b0365034e06981a08cd317a484b4667856a199622c85c28c9b3a8c179464b86ee44a20e0c1f90381191e7fc83b48c8749441dc4627840a3a5c1b3456d857615b42d587112239176e1ee8cab07c1172e0e58ff48b4f1bcc86888f5069e27ca2cec59d188e16bc625459d8b5216ac62245959892313c2d38c4c8b1309b492345578a0a18ca2a1cf85082203342a0c50302b50a8e15c82a28a6b14a429682628a2301341f0410d83ca0432188c2f50621143e0b090e6856308ec102c2b104090e8e0ca83a289eb0e1c31a44c186f60c047e144a98a024692246c2f70ce111c62808f5488bf070c619445d9dc23d9c0918f46888f072c375869f0bb614e2220d00d0bda3f1221ec1bd0ab50c8e1b98f18842b0854191443b8ae22eda215cc0d16f5109e57684dd15f5106e603840389ba30da200cc3909ba30221fcc60b01550fbe03090a687c71d546f343df9eda0fda14bc939126224ca024c0490e65096e1b88377162901160be804502f508467c9825a80a7014c10882971de50efe12391ba820304048a043ad83e60e0c6a943ab89ea147422784ba873f16246d5835a86bf0be48e88986813f011404f414f8c2207dc7748d53027647ac2f885e50bde12dc25c901108ae06741f980cd219e0aac036814f047508968c390ea842b0854112432f96262a1c19e8a0a86470894109820b1aa10c66279815a8593166c8354261804a207c13042ad881a3d7a007c021001e0772151c5730b56423484e429d939214e2081c103066909b692a8f6684d70be40918318829f012c020814e84d3009c08d922084cf0be48ec42498b460a420dbc1b71b22360c1338d86843f14a42bd421d8b42168c239421b81de3ae20b7c2f503960d7c12390a502de0c4210bc24724c9083644a814a8413167412985948407109c2728bea83df03a404e41eb8b4635620dec5ef0bce0cca0dbc1b71cae09ac72341b784da09a47224179832a05e20cdc423084a004c8ba41838b4610e20b6d0172032423c5d941598b363e220abc0eb1e6504fe21f868680d315542ab85f2800b1a2c34086c90c860fac0028068826b06c413b825c821b0ad411e40f9837a098a07bc6730d920fba073c1990281037602d80eb0199023e0c482990cb502361e4900a811706bc11481fe80ef082403b85470d8e3bdc82a40778a8e0ef422583f080cf023c0c04063819a18cc22885d08087310c526403d92ae0dcc48a403995762d4c1b88afe806b)) (q (ReplayFast.packedGroup 6 0xa562d790f68493026c124422980c2017c02e86691fa105fe3d382290f860d140bf879304fe13943a0427f80ba016c090814a845305fc771820b8e8e13943da41fd8eb213943ee41b98e8213943c9417f82fe1e9a0cfc60f2091063e916923882ff48dc3e141738f661ed20b5c05b1c82082c1078d4e828f16847e0413f8a46159c29b412f8be2242412c836c825b211c1a0883281ff17f42ff879681f318245c540f785ba0ee207ac93f175215ac5d040f38b06157a076c2af01f1038e1c48f7c81af26b44dc84c3135d034e473834f13cd022e0458786815b28241a08a848153280c1a08a7e814f45dc61f91571895022e3bf817302d635d2043c385076901d68658d4480e71a54137405580aa05fc2bb8b9e80ab2ecc2bb8573127d00de31983a4806701040d78229025a01c40fe80b7011600cc30980b100b6196417c8f6d0b1100ce0d78041045207f403880b7011603b4058812d00b624bc0198987016212fc490851f219500ce0198229008201c405b808b00b602c40d781fd125e153c07680cf1d6e0d5c01b805500ea021c05481491b3639a47188e7f00e6061c1d782bd0886029c31f40a9808208a40d7922103f9021e03a80370452010403880b70116016c05881af03fa24bc2a7831d01da0d5c6cc8e7d1c5e05246df80a71f2101d6114804100e202dc045805b016206bc0fe892f025a0d5c06780ed063a184c2a78033015200dc04380752441029e13280a680eb05247458e371b3a23f4225818700e601d434d8e11093a3a1c26784cd07a902a609681af112a077a043c037006601041148071016e022c0d781fd0a7e033c75b8357010e02a4056813f0d8a1b0c33f86d5244205246d18d7f075e038c0c384e7033d02b621f80ac815306bc1148357008207f475b8071019e02dc045853f006600dc043843f00b602c4497854f0c260c7405c80b5025a01cc05480d70292034c6d880f50cbe063c0dc8e2681a710fc02a81870d36196c331865f092a127433c86b901ea36ec0698dbc81af10fc0948055063a016c4908e7b1c56061c34d865b0cc6127433c86b91cee034e2d986250a1614341d79074815b00dc0198229008201c405b808b00b602c40d781fd125e153c309831d019e04b40ef922105f205244ad8e2b1c1a061c03a40a9827e1b043288f4704ca3dc2043c041244205247378e231b1e399c0c3807308b500de02d8041045201c405b808b016206bc0fe892f1d6e261c069805b008208a403880b7011602c40d781fd125e00cc01b8087130e0164114804100e202dc045854f035e07f430980ed019e02e405a80b106ae04b402d8d711bfe37e46e68073089616ec0a688fd075e02a419280ad079210cc1f18b03233e2daa054c3351bc207640c482650c7d00de75b80371bb2051c73440378452010403880b70116016c05881af03fa24bc2a78613025a02a41328036815300cc114804100e203b40678357015237c46f98dcb1ad637bc0a485bb1b4a3e341d782c10cad02a61148eb706ae497c0a18147156237046cd8e711c6205cc8fb40339d6e00cc4ae8229008201c405b808b00b602c40d781fd125e153c053827f0c260d5c09680a9219a035c492841314a902b60d78041045207f403880b70116184c096925f064a0f440a640a981620c0449240a780b601040d78229025a07f403880b70116184c05880368067016c02081af045204b403880b7011602c40fe892f0a9e184c01980379e5a0be44924033815a016c020822900e202dc04580b1035e07f4497853f063a3adc1ab8265014e09fc019803701e60a6405480f7010e38f207bc22906ae010403880ed035e07f418e826501ee02dc045854f0c2602c475b812d00b648840a480ff1cea0ebc19283d1011a035c219841906f62c0a07bce8b1c72367c0a48f911b8502a605680a9063a126c09786730d920fc41dd858903bd03ce71280f3133900de0198041045201c405b808b035e07f4054853f063a00dc24d80f6806f00cc02d8041045201c405b808b016206bc0fe892f04ca153c309831d1d6e0d5c096803703730c94492403785360a946c58e1f1cca3e440a48db680673adc01b82a5053600cc0dc925f028e39920dcc229008206bc0fe8eb701a73774043c149244100ce01b829b054a016c020822900e202dc04580b1035e07f449780a704fe0994056854f0c2614fc0768eb706ae04b425f80331bae376c20f83250372053447e83d107760f1c06b83e306ca034a019c29b054a02a4114804100e203b475b835724be050c6c58e631c3e36dc289803302e63dea01bc041045206bc0fe8eb7006e0a546ef4037808208a40d781fd04ca02b405483570532021c01b82958286488201bc229008201c405b808b00b602c40d781fd125e153c309853f01da033c1ab812d1bf635cc6f183250372053447e83d107760f1c6fb83e30ca600dc6f54087828e05246e88d731b4e00cc0b983af010d029e13280ad0152029c114804100e206bc0fe831d016a3adc1ab8971052a25cc4c4925f0286051c194813306ce37140338e3d1cde397c0b38d791dfd0a5614a829f053638646c28e551f2205246d94295933a0a5472f8d891c3a05247c88db4933b39bc6c98e2502923e446dc49899d6e25cc4c449718452010403880b70116153c0d781fd0c2614fc0588eb7025a016c4b88973130e) (ReplayFast.packedGroup 6 0xe241db45bb89c62c0a2d9c4e509c622022bec4f10e9d15de2fa8fe08ad7138444145318b3610348d48eca89af070c6be44cd89ca1374443449b89ba2c22221c5230c0e1ec20b9c4e5110903e624884468193032428d405b883205cc24d805b16fa03e422184f10775110e5be83bb00161f1422140f996fa03e41ddc4dd172d0bde272889081f3002c2788b7d0f8a14c45898a8706e20bdc4d283bb175e03e423d833917150eee278840d02fe3ef426b900d0bd2400c31b40f98a4a091c07c42f789e21d3c751405b80b62dec26682f700b62dec24d83bb00161f0422144cd89e20eea17bc05b16f60bdc1ddc4dd17290d6e1a28b1085ef2c441a2819f15090af6272888e8323110423c8bad0a4a123202dc49b02e610642b882bd0776016c28090cb03222dc42fe861f0e421ac417b909f14f10bde12982f70bea41347a8899b16f2091c60f835b03860c541b791ce832313745c0847b0bfa064484f8a7c832315c430f8721091a148429282c91725016e005805b097e432c26687110c1a40ec8278fdd01224594941405b9cb2016c53c82530bea41347a8899b16f2091c0c8904516ed016e2b884dd14fa17fc02d90451721153e292848f091212321ddc2bd0776139426e88870a9e2c222afc5210591153e1a28a7d1dc605aa1ddcb0516e60d1453c84e111063b8c1d742bd893613c46bb845b057a2c141a2819f14f10af615e84c32092183c30691c3068a29ea15ec419093605cc82584f10ae2187c39087270c82067c15e805b208a0d1458642bd89e215c453190451502148c15e851b0ce2116417a8e9b139a17d41dd449b96c6126c5be8b7b02e615c42a784f10abe396425f8a790bfe187c39386410a361164321449b96c6126c2a7855f097e13c472c8173083212742b884e314ee17fc02d904516cd157e27885188a9f08bc2a2cb0516be2df447a83af16fa3b8c10544cd897e432c25490de8937138c5b5422f893a126c271822f160512762718b6c89371394271888116060d147718a7682e72dd424e81730a261ef424d417397422c2c26681728a63183c31b8397073211a428d451389ba2e3a27ac1211ffd13365858ba116ea139444483451dc629fa24ecb7509c62d9221fc4f121dd107e2fa82f907bd106621f8419159e107c3d0849b89e2116a243c4e510b5116e0058443a08e146c1da8461071110fe5618add159e0d1452e819f083f13745694419959e138c56643f19f82188c4fe85df068213d453c40b3816629721e8cea30bbe004412487cd03620f441f1c26307b70abc31a43d180163a8c00887990f9a17842ef859f0c6a1bcc12685d11e2218ca1e3c173161501ce0398d7c877b2b542b88ada81f30bdc1ad86b30dea0ce407c43bb9d4625fa1d7c34b13f90cd69208c1e85bf168c04d828e8583190437785c0857b15c424484870ac23a9c896429f950a15c45434299962215c4589427f86962812039c0730de1094e1a089fc845f0d2c4fd422985a20ee210ecb0504170d1453c41fd84a642b410441d98bb63b2a0dcc1b906ca3f120dcc59b081a164a0d3c3451629042e206900d0216135a0d1cb7d156a2e820c7c00b12123c34013417f8bce41220b9c34b140505ae1a58a00823b002c29840ff823603160058bcc8187002c0e790850a5e2492060c5990b9d02ce1a089e080c3002c092811c80bf07e4611405d80ba2c4c53183410242279a02ec05d024241ea02ec30b06960cba02dc523225a1c84375848d0912158200bc60b209100561de83da8017076400581a302fe030400a805b046a005c13f83151ece3b041da81670be245747fd4017801615943e18017053212fc0308721034605fc02d82d100ba043c02f87850eea111c3e9406182fe03fc6b4861f20b217f43f5405f8aca1c8437586db00be124c2ec847b0a6e1f9202fc7270c821c840bf82d10aca017c3c084470ee5017e0bf82df0aca0ad402f862302fe05cc3fb859b0b861fd422c873924221fea02fc061045d016e0b58764802f06e43db87c3001615940bf8fb9002e1e1414f90c3246a4164114836f245e1f8200bc7b704fe1d2a005c0b3034605fc0b5876b05a2017c02d823f0016005c0f0827f03f902ce14c80b304fe082a059c4bf02fe018402f80b30186146c1da84e906de13c4062922b23e61f1c39881a702d903163c7878081871edc25f806100be132c0c780c3246a48ac114836f23e613a406281a7834605ac0bf82df0ec90316919816d0e61030e7dc90c30f0902ce0d1817f00be016c00580172452068c0b580c5018602cc3b083410ec6069c3118f5d043a0ba214fc4c70f690a6e2cd8fc083b341843db41a3877205fa02ec05d00b6052a0b5c20700be016c0d18a5b02d60cd42c141a3840e017c02d800b002e068c7e09071057a08520d1c1a3040e017c02d878b05360cfc10a879d20e20a7a0dcc4c90531068e1a3834d034609fc0dc8347069a068c10382c11ecd068e0bf877d034e188c1dc81d90b42068a19ac00b002e0a6c0a381dc81ff03fc30f42c182fe002c00b82c11f810ca67fd83b485830ee415ec28303b9076610380c30166017c02d800b002e0ba40ec85c704290a962cf8fc0853f069c311429b8016005c0ef41a780be01742a241a3a456081c030805f00b60a0c10a92250af905ae0b582131c8102960d380a503450a6602e805b02a1))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c2718ba9175e05645b6411786ee181478a926502aa091426e84e3172e2db48df844117162ebc23d8fe70a4a123439a40e3853249e408b80e309ca436214cc11700b6064414c85f90976121c53c8b7b06ee153c35b873d21da3f9c47a8b7716f205645af454f9e2a49940aa824511ea2d7c2208b79209a091c3f44487822e064425d805b053212fc261854f07da44ac2438b8887db0ddc2fc86470d6e1cf487683ec8c8f131c78a815509ca05cc8df88868a9f12fc86f848714f512ee25f8acf2212130c5688487a37e13b47bb84b51f020f2c25d4299897e2dfc76984c30de22e320c8c191053217e46b487210e3e1ac474e848714f22dec1bb92650c963f9c1228b7716f223d4294900d16bd121e1ad82bd06ee35a438f8e9d0bf2192c1f6cfe709ca222c44681590b650ef60718b7486b71394423429980b608be5bf81a789ca224a0c8c487159d045e1de8117087617e402a853b068a064411481a70ae2268c0908c33030205ec0e1808302aa3c5435a8693214209d20d3c22906ee2e7c4d08121186606040bd81c30106055478a86b50d6e1a4c39e82750b7218aa0c8c299045d045e1de85f500b6064425f81a7074e191c37781170daa0ddc3b890cb02423fbc23e818102f60c6c0a985eb05fe0554343803306ae38a478a823708121adc35d84d30e7a13a433a41a7843a064425f84c3034e44ac1f68b88834f0644261835b00b60ef40d3825b09c6153c78a8155024205ea2a7c5f90d6e1cf48768fe7068a1b3a1adc4bf21be0fb453d4191877a016c1ad86c50a9e2ed45bd8a85113a35a427183770e422dac39886b109d23c549328155048a064426a454f8bea153c6b487210e3e1ac474e86c90de629e2364cd690e3e3a7439086b10bea138c36486f386ee3c5476e815509d213542f88fee8d9329dc39c8f511505153e5448b7f0bfe138c30f8b6f0e423d442a78bb08d8b016c5d18b75173e29fc1bb864b21fa2e6c5ce84e30a520b245b2435b80b6096c1ad81a721fa44a436284e304391b1636783450d872a0c540815914ed069e0d38a88877b17d402d8acf15b60ef43648adf09c62b3436186c504b51bc62768518858316a41604117897e048418d811702a51bbe25f858a822f04843108067022d1b5625f8b150b163b4a367cb03161a056458746c9897e130c8848ad107db04842768f7703020fb428e46c58e723d4456c46c3a1fa44a456c815915ad162e816858a8c8f12fc86f87910b17191c28c453b853e29fa21dc05b174610ec5da449b868a126c582437189ca2df20b9c1731105096e1b88a6306e2096c56144538d9e114c7c44371909e0dc43fe8a8885c70b8c76d441d8a4a1acc35a86e70d261bfc29d90a5083a162a2b7c56f17351b06122900c8d730d04504469b85ba0b2c066469589e23962342c0c321f519fe44484e1171d19ce16282d301990cbe339832e8cf304742cb4389870e02141c44637830e00c491844fd89fa18da333c66720b519ce9018a6308870d044f3435b86b62a12216c23704190ef61de8adc875f17b42f8886481930654064851b085a05f21b5c47b088505ae2ba85691275016e02d8a7302d505ce44884c3110905ae0b58b0516fa0ebc0b985f51e562d8c02d817302d610fc5af836b11e904be47a8b5e8017002c09746638016256a32fc00b1249196e00589088cb3002c48240e1801603820d0c00b0341195e00588088a87002c2a1458980161622323c00b0c8d0b8600582e084d3002c134410180160402329c00b130919360058aae829f002c0a746438016492a1afc00b06bd18fe0058f02811b002c04640638016018a08ac00b022918ee00590ce8c67002c40346098016486a1c4c00b0711181e00592468b93002c870457d80161a122b5c00b22150df6005837c8aaf002c5ae4469801611a22a2c00b14a914c6005919e8a27002c842441980163cea1f8c00b201d0e560058f5685b7002c76b420b80161c4a066c00b0199009e005802682d7002c0b5817300b6082c2cf83f1083213742668b970f7228043268f9d02c245a42828395069a178c1c98fc5019a24dc4d5846b01220b6c8f7441982e60a9410543f182d6144a105cb6302d705ac0b9843f0b6505ce0b98b0504162dcc2b58b7d075e47b402d420b82e6016c5828b7d09e218ec105417387e2133419c817287e305cc4e5805a845f45545d0417382e613340b98b630a26016c0b091f1045e26ac1e8c09b02f908be2988fc5241a120c1f0417380b608bc0b583d102e61394448888f10d6435c27885fd098618ec30f88470e4e0d043208833209a1fa44398e9a87b713c47de43d182d616ca0c6c18d162108be071816b86d6016a071c4e51111016e071805b02d608ba1ddc4e116e505ae5be859f1f8227f41a583f11609038e02d822f087e1334005816b00b608bc2cf8eab0c463fb42ef8557077619dc071840908d60244773851103010eee117805b02d6167c31185c907a23f0421f84192196132c28984dd1726267c5008247039634048888ce482d708bc02d859f1f8210fc1dd84dd02d62c220dfc59f081a0ab416481bf0bce0f6a117c05b045e15f42a245db9d76158a117c05b045e15f62be8b628b93002c2cc87771fc2177c2f085570c6a18cc2c78389099e0b8c0bd89dd02fa49842e8457d801613c46bb851b0afa188c2e4846d08ca) (q (ReplayFast.packedGroup 6 0x139427188488ec31d8c27287608c3b1874405894a8ea31d4444547878bfa17fc55347858bf218aa3c0c34111fd1dfe5e084e7115d1dde264858a8eeb1394271889e8c3b139426e88168b63139426e88c089fb1374112442189ca10821adc0d3015a18741ad84fd0eea1dda27ec4fd06b7034c2d8835a8efb253427288188b63034c08b80190b620a9409745b18b621dde069832e8b633ed42d8477581a602b408b84fd242a0a7a3b9ca9709ca21422d8c5b10aea1dae1a68a028b63239c1a080d311fd07fe0d781fe85a70b4c03782428ae3011c0258180890315c48d98836827b120409e4397872e16c23b2c4f70a3510f67bb916d08790e561da8519072a147a3b1c94309ce204a3b0c4e3102102d605a82e88eb30d34527474f92c213744a7474b92c613744a946e192621b823a3c4e510191d06279851a8e2711b42328f648e23131c2618bc6871f04dc1c783308deb0e1436a46f197da13145f046e3916a229a09ec6150279153e1a5854e8b9b25d44c744fd8aca489a1dec46b08c6033213fc60f073213f20b5c27f1619034e06983bd1dc605aa1dec0d3077905ae0b583c681a7034c2b486e30b9a3b8c50246e381a615a45bb84e511151736069816b0ad20d2c586456f9daa3d622acc1551fd5136e32d84da8a830d2c51841bd804a004c0ee416b837a3ed40b544eb89c62f8a228c47d0a8105ae069812b82d615bc49c40d3837a1d342b280d302561144236846503f6021c06644518aca06f430980d3025613ac3a68711070a17342ae8559065617b4371853108a22fc2371c14d02a200fc75745cd8e9a113c298412b837a034c38883850dea04ac0698711037a15941c286f50b9a167c05c86f109d61c4c3a0916d08ae0fd4265872d06561b8c26947418172184c2ae8559065617b43968bf109fe132a396c14d02a2047c0384713837a15942e6859f112d1c461da80d28deb1d3429846f389ba138c4a246f18b321732377c7f117c51b864a484c512951b5609b83308b130e341c780cc81a7034c17c85f50c26159436a81f90b1214ac7b685588b131d342c446d585f217d4309874d0aca15742ad8f6d0a5a1622367c5f520ee1b82024c431009210d2362cb8309862dd2069c4eb0d8a0d2c06946c9823e052a362c83912351aee2b286c289d713ac35d46c38b3e460a255c5ed095647ca35dc1f70aca1b8c2ae86bb1d76115c26946bb83ee184c43e855b0aba17841ef46b9a08a1a1e2ad855d0a561cb233ac6530ab515c627291aa837b05b402a81bd09d707dc2b2843b90fa47620dec16d00aa06f433a81f70c260c143a685650f4a14ec3299208837b10ec34381bc8877200c33a41bd82da19d42b88055087615945ca8b8903ee2dec3098c230bde06f419b836f025213aa0bcc615099204ec0bc443d89da1ffa0fdc38303f610f41d846758cea222427292788d0b184c0fb83050bea14ec1af443d8c260aac21e4305860a482a33ac16d00aa1a1433a8687876a0e141dc82ab0e9a0b7406681f70aca1b8c208c4ef09a608cc28d840f082245d2342cee3078d19d65c7866589ba2dd2325c4df09ba2eea323c60f07221a122ead0c1107916ce2418fba8a77075c13544bb84160c52243cb4b0696291a14fc29f14c60d1c48d429f868a0d3c47f425388ce09240f589d720b502b6056853b06b6011414f857123da0af493c422f9faa0bec18a81cf03ae17d4096c10102361932056c487015a121c117812d09ca094a117c487045e017425d80e30682153e4fe84cd89ba280225dc5f90b160ee41da84bf056a0dbc30f87310e4e13a432086650a35121e022848723da0af45bd4487808a08bc02e848723da1ce424dc88d09ca2de2243c25b08f30a6c097442588fe1932097c5b3025d0fb62fa8f5b07710d6e53f80450682280c17d8fef077908be02d8a89090e016c117825ba3da011202ec05d01670d6c1a2825b00bb0114197805d1fa9011608b804501530dc44484045822e0eec05980a900b60112059c11701660eee5cb84dd16f902ce19780a9022e2df417b85f500ba30cc7f782ff01650a6614c84e507750a662668882822f02a408b83ed05320d041a38f53068e17d421288f509ca3cac5af44259f6a203a1f6c11705320d141adc86b09ca2c1214cc11704b7211c2728a788323167c2ea417989da23b208bc05b0152045c12d8341068e3ed44738fab07720ed40908fef06363fec0c8817884b7016c054811701c601161dc83b51f563fec0ce81950a3643bc0be80450849064617e8ede822f02a402e832f186617d47f782ff0166126c02e832f186617d47f782ff0166038e53c84dd14f902ce0c090771e56499c7148f750a3502a60548bb315ba2a1c02d8bb706ee18145d0811716f902a6071825304b6038c054835b053e038c12d835b0d72038c059825b09760d6c1f6819084b7038c12d825384a629e212dc0b301c6153c12d829f09760a641bb85f91ad2138c398872109d21ac478a926502aa091426a8479091a14941a089fb0882281a14fc3410f490a661a08299065d096e2a780e30976016c542829f04b612fc26190df0de229ea12dc4e30c8e0dbc1da825a8c8f43f489486c28a9f038c05444bb80b625f2243c34114190a6625f858b217d02ce05980e380b6038c5db8ba117662a1c56e8b7d0c0a0ddc08bc2990d6e045a14cc73d21da) (ReplayFast.packedGroup 6 0x132425d84b483372a84272885680cf1d54090818109920ce427a862100ce236c2768f7708fa11441ce851d22da45d431f9139004a30cc100827d05020aca01ac0e5006a066c3b9429581ca0cbc4c08aa11206297c070824706e60a5454c419b87020d6c072832f006a016c3c887630bea3cac0cd84e50f722084429885705762d5a0cdc0e5065e00d42fa87631e560e041ad819b00b61e441a78a93153a260455089030b520aec07091df16ae2a64386856d092e0f921c0c0e5065e00d41c0448d8c823a6a01ac0e505d60cbc2fa835b024206042468aa5152e1e9c2fe84e320ba187c5478f2b0e3e13f455b8e9d157600d47f344fd9e9e4842246c32f06b6066c0908c3302f6070c0c9885f183d0d864c084dd13050bae07290df09fa03941ad84210fee30cc0e18c1f0bf60bac26e8a6b155a0d3c070890685d70394533834f05d50c1e1b08fda85d7039448180e12395066e2fe865d01c2192a072c34501ca2d343848b2d0336139443c419b81ca17fc18382eb0dc62cb41ad89ab02422b2c0c0817b02aa066c59c847b0986187c39086b1091a3c542918b59002e2d52384c0e50d711b8e0728b1f09c62cb2183c345060d1a8e03d80b1017a0bb4146430781ca0c1c1a280e505d6188449442eb85d603961a280e488bf01fc03d828e81cb039422f86a30cce02b2351c4a70dc60cbc07281210e120cbc61981c306b617fc5608c1f0d451b8e197904d08bd149e1eb85268ccf132450d445f81ca117c33386e30f4a1d5609087098302066e2648f7709da066c28e4667868a199a371c3450dc504c62d0807f00f604c414646e38cce117c072835b0f2618840a38339024217fc41283470f861d546198fd51226070c8fe46678e12190e2718b0488bf0d1455f834508bd16fe2df8b1709be2c9a2dfc4dd09c62c6222fc5bf0ff621b42ff835b08be307a2dfc22509be27a2072c34501c916ee4ff84c313f915c627189a889af25dc26e8978898b1ecc50e84c5143d0ff64f184dd13c9039607283fd088721d42728b2887fb110c07285ff06b62c141fe87210fca187a1fec3e508f61f821f2c5250dd619c46be82f107c90a1e2dd8b0481cb135c2218121062e30cc816818102f615c42f885ef0aae064c0a580e506ae22c405080e1081208cc1fe83d5050e3f02293c1c30711135e2ff835b1d2a0d1c293861f0e421bac2df84d68a4f0d6c5938b35044a248c23d8121062e0c6c07082f103862d0459f85271d21135e26e91951652135c18d45bf82420d0426e89ea8ad716a42df4543a0b615ac0f543898cce09221c0d04d0ec50d860e183d70dc503fe17d80fe85c7167c171412b87020e2207ac12b01e9017e296805e864f119c8b340ed86c203b2082c327020909a613481de81b71854321405381b6014a1afc5f506bd084623e8542806300c4108408f81be023a380cf9913491b8e16f87011efd131e37184c7098a229235ccb43059b137459640e181c24134166468783ea0b1411d42cd81c208a40708fb10c421e9208bc2c5047903860708fb5022e0be430981f701c215e48ec86b9102d045e0708fb501c215e408b870705f608bc07f8fd51fde0094009852b0d0e0e8c06380cb059a07d4890865b09a647d42858a1b0f491a1e2958013004a1f72070c0e1015a184c17c81f71dc6476419b87951ece3b840a287b1077208d434385188f2b02b402d881682232fcc27288c681c30d6c02d80ad0c260be40fb8333066e0dbc77191d9102e3d9c08881cf101a038441887950e6120c60e186d6901b0d6c4068812902f0be430981f706660cdc0cc88171d823f247938819828608ea40bc61303ee0be41998817017702f405d48178c2607dc182853b0d0a144c32983cd0ac51b5e1ad8bb117461b5c5c64813971a130c5bf481188fa1932406c7391331202e9008c3490132fdc26e8c26900f1ef4401c5bd00411ffe23a84328ffb0be40fb91d88ff72c6c26f8b3e8fef2a5c26e8aaa845f1c1c11747f585f617d43998f8303ae3f5a3f8ce5d0caa39323f5c37321f91f863f08b248fbb0bec38385f50fb91f9626187e189ca21c2183c87909ca2cb2010c557004103161a380c4835b06b426e83068fbb182c32f46f38de6252c26f89428fa728f426e8a22818b456c4ed40218c0e008406242ef85020bba07fc0ff1fa91f1e1da87c59d7e06640a847c39d2624b449547bd83ae407a3dcc84b098621323dbc7b709ba139445c47b797ca138445547b590621394862477f8efe2264456477f89ca139c5df47758eea1dfa3d9c4c7098628b23d8c7b1115e13845f447b189ba139445e47a7952e130c55246f182a603ec0a844db8de2131c821416382c6136a3c3c16309b112ee17d84bb1fa900be01782408d470d143518b3e8ddf42a4377464b8bf61e1a275c64b09d62f2a3d2c793068a1d8a3d0c8d109ca2ffa084c109032a3fa418b479da3ae284a092c79d151a138c54a4061824a075c0e780608f3b137c26e8a8a8f332d2426e8b3289fb13f48ca4125862a0c6c092855680c3155c03083168f2f1e5c45984e311451e5e27284e717891e4e8cd84e51a851e4642284e514cd1e3e25383450843108454a84e110950e8e17d8ec106ce0e8c762436785f63b047d183668f171d8c3c5878f068220da3c7c4e70682283a3c5c4e509c60d0441a47638ec62a2c273884a8ec7))) (q (ReplayFast.packedGroup 6 0x3c17c826d1ece00fc2fa82a31e8e07742c191af095619aa007c897054a003c026804f0b02125c84c80d8809f0694027404d912e0ac4096803f01e6003c0c1804b009a0fcc10585831e8e03620c1c03f07e60a22026c5f5009a012c18981cf044e15342aa8240809b090c2a9823a801f03cc44b803f089e06bc007831b062e3bc434685ef05fe013421983cb1fbe144c4ca400f912e03cc22781af001e3f7c0c1868d009606820d7c00d00f602040d0c42f0865060e7ef8ec1062a17c4844400f81e6225c01f85f50c220fd41f9859d03420a24346804b0626003c3998182801f0c4c02585f5001e20420d0c03f045e0112079c0f3054a225a079c2e501e6012c096cfd5008903ce09680f3112e3f540da831681e70b9409680f3035e225c01f81a10c1a086c1058204843742642c0821b01b3296c06c431f92aa13744b2421b807e086c827859c843706f434685a30fa243a20d0c2e5062604b408d8897007e17d410d847d0341086e7c1847f20a605141dc868d043610ca172c12d112e3b0418d8315024606d62de8556835f04b40798897035e0c5c18a804b039e15ec01081b50482189c2de41b5807e06bc18a83170096008490c82cb05ba16f440f8367209e0df20d7c2fb100d04b6383804481e7225c152803f0c220b94195831f062e012c09681b5035e03ca18fc2e5063d0cae18a831f8b061e6a172c03f112e0b940e781d7025a0c5c2ab803f045e16f2096c5f5062604b2172c03f045e0c6c091880285631c1c04285a320650a8e3fe803e828b051425e4289862a048c2ab4277862a085417e8f1e828b051425941a5839e15ec0d242638ca6158a026c04d07dd08b606580b905d1089e88b8425004d0366056893e807f00fc06c9035063500fe090803e84273d9c76083a48193067406440d9807e048406c4205815a24fc4d28ba1176e2ecc1518ba883a7103c066418b8e0e0212082c2b1070103d6040840b004101c6239863f017e19e201fc479007d017e2c885930102047201fc07100be40d401f405f80be18ea073ce2d1c1e365c3978d5a80bf01c406c8fb500bd036608283b480bf0c4c08d804b031601c41d385f51f560ee41da82cf03a60544073805f01b2432c28f90cb0e921c4a06cc30b01ea036202fc32d0656157402f83de83a701c4265818b0d8604ba01fc31b007e3ed427a404f862a0bf4027418b877201c42e38fc0830b26645d740d9830a357a038c49b015203640c59035062a3d9c18d82fd02461c6c03880e103a60ec4102823c83a740d418d81231ece3b0438d8071040e05240a1835b074e0c2c11682d105960a9c32590cb076a0a2425783a481b302a406c8f670159062e32e80a8830b0c74761832b1c9a084c3f841358bea1c1c17d865e81cf1f1417283b081b302a432e835b0616039c07081cf01b205440c2813521961f1c144880d06fe2dea09acd5f026a38ea0c2c24111e20ec209ac207074e1a3411382cb1b4204d439787f11c260c740c940d981ce074c0e781d701520384103835b0cba0e9c2fa830b099614341dc83b50d1a04147618313028a062c1ee8733078a3f04214851b0c62185c18e917906a2042435486ab0cfa192406c82b10309062e1dc82cb01ee081c0c580ac8443188c23485a48317132c1da8105028a0d6c32e83a706160c741c2818b044212d20c5c18b06a1088639f84330c0e1014066418b8d561924354867d0a1a145431f848b03160362073c51d01ce0ee41da82ab07da0ba4077851e81cf14740a9804b0de20544054865d06b60e9c18590cb1abe08848458f471cba39341098655063a0c7c0738e72844302a41ad865d2196357c0a98151074e0c2c0e88277076239b43e28221063a495c1bd838304c61fc213bc26501520d6c32e90cb00961a3413b8e5d08de0f1474085851d1911be8658da11abe13f473c86450ca23dc43818e89082e11ba28ec0a90cba070c1ad84bf07720ed41b782ab020a012c1f68f470a3a016c1588eed0dad19762bd80e10b05192e6fe8e4d06421fc231dcf67092f3b0402240d981b2125a2ffc95509ca207206cc0d101b236022b6c49d16f914760ee82e9004a06d405c911889fb432c2658da10d8e357a227c44f0b3913d638d807087bf3db475e83de8977051428f42e582a20b9475f43c5878a0f8221ec6f91af90ece1418fc0820b0c5c082814a85632eac21e41a5848208141d940d981b20692027c2b107650136026804f063512d62d28fc0892f35746ab85851ac1122e7478e610b0a3a1223bc5a908ed10f65d38bb485130ee41da82ab213e0e2c3e38eb701d60c5418d85eb024601c414480ab01b9108e12389b487cb1394464439d91a613946014381a12a2ec205ac3b9076a3fec15580b486ff130c0bc8b88865f130c25f84e3087a2d82175c84309ca28aa159c87f09ca2cca14ac6eb03c63f6c8f4837e84fb09fc3ed84692421080680486530c75066e2fd85fd166d039633b90290812057c013406780b6283201ac03501ca2a0a01ac2eb01ca0cbc01a84c900ce2a5c27184e509da3ddc54788510a3a0484211818080cf0bac197803509920ce4072835b00ce1d8c3c887151eee0ffc0cd820104fa1394429882105761fe42458b5684fb0394175832f006a019c3c8834f067208040cd85f90ec63ddc2048f49120603fc14a42018ec63ddc2048f4909da) (q (ReplayFast.packedGroup 6 0x232c88e88c28077187c38f86dd0e421bac29c90bd183e14f4290875107ae102426983d51ea213a41f38bf9093e3062010cec10e0e0be42fa8646802b01a417c800f0042005430981f7226646bc07091d9033214a41d085630196107a00ac00f004201a4069831d040e0c2c09c866d0c3e1c7c74e80150eea0af46048bfb165e2bac1b990651c9613a47d680a6802b19b430f871f1d3a1c9c3208015088600ec04ec4e5013a477c4d8403b9196090443040158cda187c38f8e9d0e4e190437b87210dd6079c27284e7028207d40c783510fc22cac35384990a46158435e803b002a3c220c7ca5120ca063c0d7875083eb1bac3d082b30f2e26dc2b0818f1d360f5c22c8eca828305040fa8aef04462b9a0f3c66d0c3e1c7c74e87270c821bdc3908227045e09041a887e110ee145c35284990a4616ac1bc868103ce152a120c7eb14a241943a881af119908be0f186eb0f420acc3cb882f0ac23a6c1df83d708b23b2c46a4227828207d44348863044716ac8ef40a18b621d0a010c0690a760be42fa860f014207dc07085290dca158c7b68020814301a40cf806901a6028433f87b7117617ec19a40a180d214ec06988970cfe1edc8c887210dd602842b0418f814e477c0c7898a83eb2b142728858831f26cc52889b68283208c272898a8273003c7e7826703e646248a88fea8217116414a40a187ae0502034c03f00d2003c01a810b09e235dc4878061004a004c0c7402f9fde02840908c3302721ef4017410b80d2003c01f803502161e92034c00f006a07d41118069024a0d142df40698f0601a2111c00f0f1d05fe3df81d31d31042e278817f07b6042c454421b89ba2bda105caf909ba2baa102cac709ba2b120fac70703ea035403041f58bea08120e9c24502aa11020dac0c704ba20520d7c4e91f59064e18c80cc82e714a48068ea90ab5058e5e484e317bd051657e82471385050640081ef1d95039e08e807f00bd02862f885eb01cd00be0c082ef014238a40174139824210b461940e79fda3ddc2768061079644c206ac1610906104c26c403f84b600fa05bc0a709ba0d8c6158139101502be601842315d9029e0d7911b180102765f78bf70b562fca017c0b7005d01a6030805d8a5e0984073404f9c52060201fc00f0bea0c2c10387bd01ea1c1c17d921501fe3b041058145007e0f0c1e6804f0a1a0a947a880351d8a0e8c05b80c7052602742198f7709a6064c28a920f04463afc29f80691d6e01741b8817280bb017405780a713b22eca057ce811bfa39346d08e3b1cda01e4224818706420354057405d9c9e37fc7378e8d00ba38f2027c0f505f617d438380ff007e3db41e6814504164854007881f0746031c11384ad09a500fe0a2820b01ea1c1c07f80230f7a013c1528f7702c6050424184d30466074c77580cd103e00fa0d7cc09220e301201fc00f006a3b040e1803f09d21c1c07f84831d82070c012852b03ea04d41ea855d0bee0f5c2b281af0e6a08bc0da839c83a7082c027814501ea1c1c07f800f0906134c27482a51d82070c90a87bd0bea14547a88035074602dc04e843307ae1fd41ce85f7043607d42ae8565035e1cd411781b583a609042d481b48483139446b422f8c522eda0d7c6eb0a7a06820b1c00f01ea082c90a85f5018e06ba027c145041603d438380ff004a485417d87bd001e013c0b182278906134c28580cb103e0e8a0b1d16302c5013e07a87070f7a3f5407f82fb04164854007804f0bce089c0a4806f045e413c3198241006a080a120c25701cd089e00787bd01ea485438380ff0416013c7ea80250202051411384d309620542117d16322a5089e0a280f50e0e03fc00787bd242a082c0278fd5004a040425284d2828b082c07a8707081203fa027c7071faa009408082fb0bea0f240a285f30a5e0e8c05b8623013a167c75c804e844703d417d85f50e0e03fc7b683cb0aa23ddc30b421b8992185a02ec321044500fe02e803e83a7301c2d48c0a81eb082c07a87bd001e00d410940f58f7a03d43ae80210a5e074a109c5bd0f120082096c0210cb604b2105c00f0f4a2282102cf51112d074e2cd858e836b139446c405d80ba2c4c5438375176d06be7a883a2834b15e490f8529237a1a2a096c023025906861f28bf483171f8c26187ec8307469c7668240827316ac614412d882616da084c8f301e71dd43a887ef0f2d039e2058f6081b311440e9857c816b11542cb400f801e02d481a8f66816b003c81a8496807f02b45d98ba9176e1fbc5d0400f807e3b8c007409f8ece138c3b4404f88fe414c2f984330a5e169201fc25b001f013c007803f0992493a027c3b9007e003c02782d903160ed416784c902a21c4c79b404f8772013c1d983b90316003c01f84c90729013e1dc80b5209a013c18d8ec105ae027c1da8109074e160c02a83dd04ee0a5c07340b58772013c760800f007e0ed415582e9016a03bc3b2404f8772003c01f82cb076a132419c81510272084a026c3290771003e01f800f1ece09b40268fb103a203648209227009e15fa06cc00f1ece01340e888970b463ec401f826d20664794027c2f90bea4004134404d807e003c7b38897009a4794152804d001e00fc30a82f904da3b847b388970bea073c399829b1f9e0dec084804f00f6020405880bf0ffd013e32c810107a61362026c897054a) (ReplayFast.packedGroup 6 0x90a051c0a30f15036600f80d88047008c09e41c1800247920a2c52d028906ee0e5841c836f1c644ac41b58b0606da0c9d02d0822064a0cdca1707b2288a0cccacf09862b420c7c5bf06961e72028c09500a1062e74a834b0989061e2fe85fb0a82066a0a9c79306961ed20a8cd53037642020a5c13b02721324791815080d7054c035814a826b04d437941838bfa1fb20bbc761069a1ed20a2c3030381013e0a4804e82830dec8824139899204ec0a64135869a1e72099ca2b144e28748f18a1e824723bc26e88ea8213281c39c89de81ff19844e840c5818a03fa083c8f9238a23ba081c347139d03fe486834111ed03ee51384dd1481034679480d081eb470c1a585ba807b255c48f894f007a3fcc4a940f183f207048d78c1b026e3eca070c05b0002255c261895e8147003c3d2406991be137446e4017802e249a032c65b06bd01862948064802f0adc5ad82b7002d00fe08d8123004d00ce26f84dd134d005e15c89968017240c27189008003003c000800b0e0e0bec00b81f7235e3b847b3926d01f6073c0eb80e106bd005e01f80010c16002c38380ff0f7a00942958134801700cc01f80170a020ce481d847d001603d426980610812475200bc001001e17d400b803f05f2184c0fb91af0666066405d83a101960ebc342403385f23fbc034401780d2005c3c18061000230cc090852b0996054c019823724d101a608380178002003c2fa801705f2184c0fb83330a760c140cf8f670176073c32d8200802f000400b803e805f13745a0402188d210d2000c13900d2028c7b381cf1f620bec01785f500023d4428740018016080c03480a31ece073c7708fb105f60504017870703ae196c0da80210016165418e830b046603c41c6858908d212ec03780cf040e05b42bd8e3f1c0235841a981870d5a0002078c06901463b847d88f670282073c1b38fa903e60cc40a1857b030500867b381d71f620bec30783912302040c01040a380d20bec7f7800b040600fc0348707005e03fc27885b280d30424078802f021201a47f787bd05fa00ea034c10900d203c204ec65b081213642698a6f02ee452c21a4069821218840848ee302120484005802f054a0504007831706360bc40e180690266027420184dd185a0dac608409d96a202746d580a282672bb45fe81331661050614d802e8213002c017810903ae084a09cc2a5005d04ce4da8bf5180e300c15d856700e5042618d8123005e002c10941078016080a046d15102f900be0468621005e002c8ea402f811a3b8c017808c81e33b8c01f40e18cb602ec60d40a3987e310461e80a32375035e307827f01560b84066846d23dd028e0a28c3e813b2ae461f8afd20f2270a046c00b114101a62f5904880bf141c0ad400b801e002c7d88fb70069002e005805f0af203842cc86e50cde47ec01f405f801617d403482f900be02743838ec11faa3b140e781d701fa009c0da80a30c2a414c87d808d071a035c2cf83bd0861035e0348ee300be01a404e80a30c2a3f5476082f91d8a03f438381d7039e009c2fa90531eee225a051c00b0bea3cac0348ee300d2002c04e805f05f23b040e781b51faa3b1407e870703ae009c2fa80a30cb60f7444b80d70b8a11b42328589019a1b3c198814324e9035e762851b200a133c27783d505c2179c2e990fb046e03c42c440c3801a030a04ec00b054a01a406b805f021202740e785f504ce04ec0f98033029615bc08340d780d23b8c007806901a6017c04e81c30212225c33680d70d8a470c40989991afa1ba43a8832f1d3a16bc8868ace81af01a402f809d0212002c0eb81cf01ae0ffc77090890f96196a084c0691dc601a40cf8896820f185417c800f0bea14ec7e7813b0176462432c8101004e0f3c25e40d78efe23cc3a88d6f0f2d030e00f83e121e1029e8a8918909a9017e2bb800b801601a402f800f01c207dc30985f50a52041c17c8333235e066429d91d901ae02ec06182f90666003c7e48ec11e4e029a06bc52903ee184c89a8f6d07ee0fe4865405f801612fc03482f90bea14ec06b87071d8203fc0e7865b00be18547b6873a80bf017c03480d71d82073c29d8ee30e0e196c0e180ff0282002c069800f0212102426986c51332204c07284e920da35f2072cb7b09862e2206bc0691dc60504005800f027202740e180d70036020405d818b01ca16dc60d81e50d8a3fc43e040d780be02740e781c3028201a409c8ee3001e14ec005865b0266144c2de80d70b6e0ffc4cc88130d8a034c21e832f223504ce25f811b026605320a0c069001612fc0cf84a92195017e02f870701fe207c00780691dc6017c760805b038604263cb88f30ea21e4c3ba8109075248f2096cb3d09862cca06bc4db0dde3a542638c0f01ae0aec91e84e70e222ef202fc0690a7602740e78ee1023604b403e807f0ef2163402f412d8a763b8c09640e58fae130c3f340a790320cda04ecf6700d1002e0348ee3001500ee81d80e4802b148c2a5400b80d20be42fa853b002a1c1c7608fd501fe073c08d803b0c2645bc07086530cc6002a01dc0690a7600543838ec1039e196c0078fd5023600840e180ff01a60be42fa803b0c2a05e406187b70cfe22ec2fd8c1e807717d4336861f0e421bac01d8111057a3fd45fd403b8cda187c38f8e9d0e4e190401d88f30886102426984e9013a)))) (q (q (ReplayFast.packedGroup 6 0x124816861303ee0c140468674809301d402681f70c26012203ac08d01a602e426580751d4501360268179215e03442d0808d05aa173a068d0af030e023406980f500b6067439087270dd61bdc32080d1038600560c689d502d616ac00a810d224503460c690bd02d503066a28622809b013482f409d842203642e4404d840e0474046826501a6027420b809b1db23a8c6a28c8d009a0344638409d818202742388770813b030408e8ed90276185404680d300b6027430f87210dd604dc0e182d3022e08442be8de901b2474a08bc1f3022d030682f8187011a034c0c5811d028e0b5405c82490386030460f8a0706960b3487240c185aa030209bc53d1fea04dc0cd84e3224d051e08e80d30292063a09bcb1d142d031e0668609247d02360638147011904c609687970bf2307c3bf412d8446470a08acb2d069e2542070c05b025a0d3c070408d811a04541dc82d90b05045604690ae81db138c0db40cb8bf217f459e834f12bd031e0468582818b18741a684808187007400681de813325bc503408d811a026406185a109923efc927823123b1030e114857b01320234016c1f70c2a132409d8d5323d63a8425b802d09ee1f240a7409984520262053ceeb018612e204cc0c50132029c16a822b0002092408e4099811a029c062800102620b542d180c705220a2c04c80ca818f476418185e50c2a0c140ea80c70b8a150a065cd5323b2151440f80ec818f1854000822b046e0c14703806a818b023409d80a70b4615ec0fb8fbf235d030e1fa80cc813b17e42fd822e811b08a40464093813a009a046c0c30126000407a80cb011a0b54129408d8186024c2d180c5000203d406581151ffe04640878295018e026c069857b0c2607dc329819d011a1c840dc86eb0d3e04dc34385db004104de00081c3039a08d46be85430f9a281c234834b0622092c5654115887e05742bd40cb818e026c20b820704ca132c7518c8901a231b2063c239046e0922046c0c7071e04dc0468330818708a400080b981720d2c14340b993f6138c4fe40a78002063a049c229032e184c0fb8195009304542d180c302ba012404985bd071a209a049c2c503ee184c1828657047601b432980ca8093029c2d180c3012611a405c81d7060208cc20385e30091075e1d08c1b024106e62d18060814f031c1c78137066219a4053419d92da440a0aec1f702ba0fe43ed809388d20334339809323dd065e2bd85a1022a095c0cac0010239032e065910082bb0e6436a4153968a13745974149830e062c30f87210e4e1bac32081490fa6054c7fa856109ba070c1eb83891481052639086eb0e3e0d2c0a484dd16822cd42918ff508f60c3431e41498e4e190439086eb165605245974153944e288c0a4cff50a4e1582090cfed0466033208ec4a70696120208ac00102a504266d7859b0c46057414a85e104b103fe1f0851123b9031603e801f018a43c207ec1e103621c5a06ac40d0b360762064c0d500b9031690683e0816b166c206858f0bda04740af8fc480e3026c2cd82df04923ffc0be824d04a2447c07e82ed086a414421c404d82923ffa01bc59b1d563f1a005c00f00150066000812118660a547ff8f728017002c2b48575015a075c1a08fb511fd002e0518019009a0ee47d582d1018a002c01b81150212079a026c04d0f3a056c026c019014600dc07f809b02fa0b441518f9e806f026c0be807d076a0e2c75283b9055e182200cc0c900323ed400540198146065c064858b009e132425f83b507720aac816800b01ee08344028119023e065434d80371e2e013400c8071023a02d428d4037876a06541dc82ab14e613ec01b85e90821065e064879d02b70d04092410b8b523f9c23b810b0e69032605182b7076a162c1b784bf01920a24877843f245e079a064c0a3019206e44d540c9856e065c05183b9076a0134064815a82f735a439386410dee1c8437585f90a463fd42b09193225216ac2a5854905421a24369415d82ba04640bd415b9ff63aac0ce815a8573047416442b7815a3ed407f42b38dd6202c26e8d7d136e072c515410788a2413c34d40ff820e137407f42b187ee3ab422b851a855f141490942698f9a09a412442a39e2e1f3214dc59f1da1096640f900d04b2009a14ac11f23b907f6370834d0989065e05184f1205a116a08ac09b0b463b440be8ea5205a07f47de8197052a04541db4295833a0e94157900c8513119c2cf91a084ef00948a4426d99a234946388637196509a60d883e2845f08bc5e941d786b6075c473425d9a0e40e2107c20f1fe1042631281090e720d0412e40ff81fe0d0452541b98b36188c1da85e3037109764858a06816720fc2728a26814702b40598fab01460a94134825d084209a610480a284bb0d0424041af835e1cc212dc1af2175095e233915f0d85090e2d186230bc20b22120c4670b3e10340ec420988ce1d046d7859f05c6174443d840705b507f6206820903fa17b40dc422f89c62ffa0f8c1f123b1089e3c98223869e1d82109c7ad09861eaa101cb0d13ce172c2e641f58a461b9c37691371fe9079e488834d11f5075e2cc81d7140907968b9872a83af15e47e5410382960ee2011c4c90272493c011806d024d002e0058102839f436c37e400b869a0d0400541039496138c08188e88213281c39c8109068e244209ec06f05ba) (q (ReplayFast.packedGroup 6 0x13e0e58275053a1a442eb90c880770ee416580f7019a162c26483b51f6a104427785e30bd217b4241851b056211842268221009e165c7548ecf0362346c11f4027802a00ec25f90cb027600f41d6924f029a3bac036811901b2009a01dc015008200ec1d6803d1f6a01ac08c811f004e078406c82dd00c901ae01e813b00d606040a6804f217201ba01dc0410076020e4cf84dd133500ee00a803b1f6a427c5b18083099a034c6b4871f1d3a04cc5138a230c72184c0fb80b88107034c6b4871f1d3a1c8434786eb0bf2072c2239067183e14e408784910a420604041827304ea091415a900d076e2f6c7f28be6807700ec00a406f875a3ed4228904f020e0334032c06f027a34dc11d403f938213744db403ba13e2e6426e8b7e802b0054020803b04ce000422e403b807605e400a403ba0be00540bc811d002a00fc020803b007a04ec264802d1dd6199c19c83ab249e15ec74f806d09f2078406681f31aa647ac793823c8077005401f8ed9007a04ec2a7806500761e62032c04101a635a439086eb0d62080c0fb8d5323d647641b7820505e21cc41ae84e90ab100ee01d806d0d91012e8ff8a44807f00540bc818e807b0c0c0f840158096005404e8ee3007a470c0008065007e1394435403f81a6187c39086eb000201044c8909d0df61e7c595811507ae14a44008ecb007e03a48b58fc880cb1d1c48f403d802a000401e834f009324cc2618934807b00547718001069e0274069861f0e421bac0258049008200f40e181bd221e307c29c8521007e0454272881a807f2004368900c807b3b8c00080d30c3e1c7c74e82f900b617d47608fc904d616f408d803f00ca15fc01e84e5101d00f6361803c80cb080432980f080933b8c024834f094d0126000861c802b42bc025804101a603d40468049030e187c39086eb0406067c07a81870c3e1c8438f8e9d0e4e190437b86eb0696019c50285611fea0f5c0e1801508ce43bc76584e92486281a00ac57b00290126046804b04fa07dc05d89e70082034c07a819d0e421b6c375804900ca03e42e64065813e034c07a8613008226440e58c1f00ca2cb2024c0490a7902ee02080d301ea0674393864103ee184c1a580c1017617340c6806705763a6c2728b5708b220cc50380c901a903062bc86c281770d2c4fa87f312ee477c2d480b980ca281a046c04b0082034c04680f5030e187c39086eb0a9e080a04cc037135502360fb805b023a034c020861301ea023404f8099183e019435c409f8bf214ca04cc08d1326072c4f74049809214da046c0f5033a1c7c74e872106961cdc03289ab07fa280419182b280cb166c03040518abe281a025c0b91dc6000411340498bb20d2c0e5830f09262642020c041001e012c03f80490082000402885a31b5e1a8a028c0410096016c05d8fcf013a3d9c0e1800101a601443d1809f069e084c60f87ae80a30104025805b017602f47b3800103fe306c7f6404b808217d40468f2b001e01040698ee11ece074402885f50096046c0468f970b46070c0328098813b016c00080ca8133016c3368099183e2e9412e8bac8133016c33680e1238603940c28105021635f41d48744811b010400780d300823b847b381d100a23b8c0e1805b000204c402085f51fc2034c0208ee11ece0744028811b1dc6070c025806500b60004336808d0c3e1c84375853d08560a5c12e834f0c862d9a046c00102590126020904d0091014608d804b05f217d40e081010c9901260208ee3112d0106024804107720ed416b82c7070a01440468099025e40b404a828504f606040a28193023e196a04cc3b9058e0b5c7528120811b01240208229076a0e141dc82c705ae09dc06182830502013404a817680a301240208229011a489c1da8387070a0ee415a80d3013204bc2c5902d097e1324304866d0c3e1c8439386eb0c8213bc28d84590b860144215856081330274024804104520ed41c3838506de0ee416380d30b46117c1ca814b0c1211a425f866d0a36187c27484550e421cc421a8f4d0dd609e41eb8fdb0b26026204ec04900820ed41c2838706de0ee416382d70452023491381c304ee030c1418281009a03cc04ac6230bc6064a026c469221e10e2020c049011a489c0638613026e010481680c109820ee402685a305be0a547ff80db023207e4866854308a61672026c049011a031c09b804101820ee416b902d03f60134142827b0302051408f809c809b023402480c7018204dc1ee804d0082034c1da83b9098204ec81681fb02d2184c1d383850c120fd422980d1028a0a3c04a835701b60c94768826d0cb1034629a90cd23e50306026808d01a607f426581350b460302020c0c7009a0234068810d0082012c035410d8186077c0fc80da818f0134024810d026e40b41dc82d702a20e14063904f02690436026808d0092489c26580d1026e043408b82d7026a1cb416f8fff028624f48138214826f013406240d18996432c026808d04ca034c062816901a23adc1408a58822f043415a804d01a6012484f866d03fa187c39386410b86116409a85a305be07ac22f90270dea101c304410d809a092409a40d187720122028c75912d501361148049a15e01340fb808d0876013430981f7060a0234024902d00a201d614a865323e63aec2178f7e80a301241ee807503aa01b40284075809a) (ReplayFast.packedGroup 6 0x9c0818027002a161c0ed91790b06029c03a861303f602ac12f8e4500c202ba055c5870b0605cc053407596fa2ecc27280751039029e0d183dd1c9102864708349132d01d646c8075119d027e4df84dd136902762c18e4681033a940c94071813601c438e880080eb15cc30085ab03ea1c3c2e08219041d00be0178b2a80df0a3414881b1028101b661d84dd1815017602e809701fe2002028c59b05923f140af80e6805b14245214027804e005403d807d0fbe13940be875a804f007c00a8027005a01b47da805080db0004264858b0045014600a801f004e00b48bc8229213e0054103831d074e0d54354867d0d4a1a0435386cd00022df40b6857b074e1434103831d09ca138c052805100de07cc04384690a36401471984451c6a1154036406f9c2e3bd470d826107f6247471f8c49188e16b40f6405183460142016c02d00d707dc37a8613027613241d6806e80cf45e40fb86f50c260c14035816700ce01b2035c3b9052a0b2c34d865308d23d1428d406789de463445f4063845200ea016c1f70dea45e4114909f000200b45be803b00c31394433882d1082236445b82f50396180c34e8159073900b6114803b1141009e013802d002a2df427284e311222db404d8bb8806704244d5402d802a009c5be849d05ee26ac14a80b4804f007c01980270b420b54016860f04fe0e5c48b8062805b00cc013801f005a00545be82d509ca138c0bc806700c215940c88b6c80cf068c129889080c31684000825700a3138c0b18bd114322b8423d8f3100a1009e00f819f005a000400a80271626282c56e8bb717522ecc17a86010a46294439a86eb0ce2122409f402d806600b42d082d510b900b600f819f0c2607dc182801f005a00cc00a8b7d00c2159427284e3112201d45b64061802a007c0198b7d16262b745db8bb306e600b45c58bb70c0607dc30984e316da168c08581b9175d012637586db0a7a0c3c2494033803e0124019860f04fe0e5c05580d7019a03a49084033800200545058015003e01240198b7d02f22c4c56e8bb717162ea43ec82f506e611ec291902b09c613a48778b6c80a3148c17a83588067000401680c123b606942bc805115ba2edc5c589a500662eba028cb31181626d457680af18060dcc39581bb0d862f0a024c01f033e000400a8a0b002a007c028816d176605e45db8add0fb22c4c5d489a506e616ac0244051802a007c0168b8b002a007c016805116fa2b7400a801f005a2edc30181f70c262c4c4d28067175e01842b2917c80c3072c030859b0939019e0e582f50d3901861848061175d01465be8001189e307452b8b010c060bd4271869d17aa056462540498e16477a019c1cb0065011e02381ee80833aec0d9843680670bd4301869c804f00545be401f802a0eea00ec0330ae226ba00ac015017a02c403d800d00fe007402080d3004e077400f8f67009240b40978daf05d206d2024c75f069a1dba013c01f008200540068001004e40b4097807d2156006c0698049024e1d7409c81850ef616ec0cc804f8772072c15a807280930034000902d025e36bc03e90ab017e02c400d80d3024e1d7439f81390d7e11641dc83b5056a04ac2e1870f0e4635a40c1861e803f005400680bf0162020403d801f205a04bc1f084330e9211d2013c01500021d5c3d44015802a003c028806b02f2009c2dd834d0091009e00a802700a245e4020806b03b604bc2de8695082e14341d380d300ce35a404e82090e420ad42c1809f069a013c789409f9ad21c9c32080b30b862d5c22c80d5140d013e02781cb088e3acc70a409d81a60edc79f836f070611a4777873080df3a84053406b802a009c028806b097e146428f84ef09e61a6c1db838308d204ba035c01500a21a540208027040e45e41d380d3063a01ac2fc8d690e421c9c0f1864100de0d443da86a7041216f436680b3011a281c2b5848e811b35a43938641035e03541b7845924a20eda037c7e901a635a439086b10dd645e42fc81cb088e419c60f85391fea1244290806f0592044c456817102ea3c74138804e80df45e43a8877f0c2607dc37a830502ce2394036c69b077101ae0288041002a009c175806b105e13944db406b839605e48bc80d30f2e16f40d38be10bfa307c0358241180901ae0bc80d317c230242fe825d183e2ffc0ac8c0480a3014401380c480a3005402884bf2196185409d83ad11da3bac27f850301990146013801500a2034c020806d113646dc3db8d690e421bac7fa85230bf212043d8806b061a072c0bd867108f626ba036cd690e421ac434f868f0dd6120444b861900d6221c27289af0396111c0b7853902e222ec29086c11f4901ae44b8d690e421bac2fc84dd09c220a40e58c1f0a72157c45d4051804e005484f80a0804f005402080d3213e009c02883b90b160ed415584bf06de0e14034851b09d21cc4033406981de033423282e880cf019c1a6894080a3009c00a804101a6014430d81fd00d612fc09d814d021e493c30a845111da13a427f806906de18b439a90bf088e1c02034c3b102ae354a028c0d300d635a439086eb0bf2009c020813500d2048c26b81c70df6014429c406981a635a439086eb0bf201041a680690396419c2238c1f0a7212442af895080d7009c00a909f00960d34032d14d12cd009e00a8041004e0ed48bc83850075))) (q (q (ReplayFast.packedGroup 6 0x1fdc404815906b6006410b86af0e3e434c6b4401d801a010c028805b002e002c3fb8299000e09940208085101200740274051802e003400587f706820a947da8122803b0a64003826500820072027c299000e0994020804906ee005c3c280050e6a006435882168087005c006834700161fda00ec0b70086017415c4017802e003c0164017802e451200cc62f1841005e00c86230532001c13291d50082109c02a91ad00a2013c00e836f00be01b41bb800d002d017e2ef863480ab014414c800704ca00648ea804106161034021805d01fa01543a682b880ab001c0e5805519d2188a02ad1d5043e0b22028c2990032001c13291d50082109c0e5830b053601442b2804f059246b2028d1d505360b2414c91d50c46001c1328041084e46b412385cf1f960a9c0ed8cd6809b246426e891480330064003829904ca4754020859b0b3e109c8d6801d06de0ed200ec525048e0bd40e5872b073e1acc35a86a10dce1a4c188901304de12442dc8c068033001c0e5826505324754020859b084e46b46be824700e61ba415a86af03c9001e006801d0106090c00e80830b46001c14c80191d4640f42f185df055e017c8cc860904d1006600380191012002c03640198106001c00c800b002e18148d68055084e0ddc0288565009a055478a86b70e7a3f9c913841a80ab0a640b0804c80a30a6400e808300a2001c00580171e2a055402640518a4a1acc35a86e70dfe0c1c6be404d853200741e88082803300643fb404984362b9200cc299003a451400c81ac807f28ec26e8a20803b001c01f801c8077003401d8124807f0034092822900771bcc19f800f0f39001e00680070b7e00ec8ea4007800e137400691950092001c26e800d153e00fc5a34049800e1374006821c800f001c2d1800d1f82089201fc00106860c7a01dc3450249001e02d809f003a00fc00384e900760c747d68034800f027c2fc8299003a0104003899306e618b439a86b1001a0d840bf80348087057c2428fc4808300dc179403d87fa0cf4102403b801a0d82003c98b09ba2632002c60506ee18ac39a86b124ca074c78a40038896151c00281e9000e000c20a83ea80733b2401c81c50b0e25ea01cc969038a270a015c0a30b0e1eea013c00d015a15b401c800d015a2e84015804516fa003c01384e5112208a404c40398056003c505800d015900ae015803380660034590800d14c60d045894033801a41ec4f3402b801a00ac000829f150d00ae0068001053e00ac1a1893e80570034000829f1625009e015800d004d00ae1a6800d0f01009e543893f067e282a011c00d11c5008621a8431012e0f8200fc00d001600d200dc00d1fc5005e55984dd153d005631185e506d9003600a902d001a1d4c27287d4802b00547718015002e0004006877d00560d3c2214017801e00560068015004e2e8200ac01b02f20034275801b002e00840068015003e026c2d1803d05a20edc14a8fff00de0404028401b80460034019803b0036008401c85a10182095a01cc023001a00cc00fc01f009100ce00d8fab0041008e00b801b004200340118bcf09c62fd2011c00d0066068200dc0210452008c006801b009a138c394401b80362fd2011c055033e008c0108fff0232168c04d8041052a08a401c861303ee098a011c02104520034011802a80730034021803900c216ac0b6857b0042168c6a5862280ab0034010801500aa1c12030c4871879015604d85a3213e0a548a18fff039a04640494049a40a3092010c021009200341e3403b8e52138c00d40238baa139400d4021801a008401380488043008401d877700d6008a01dcfb5001a00848bc803b11e6021c031403b8042019c010917900aa021c01d405580920034088800d213e45e406986c50cda187c39081e30b7a01545ba84e510c2232c46183bf011a231202ac9b109ca20aa026c4e3179d01260068ba0805700340d040278ed624e2010c021001a2e3a010c00d0cc9007e26e801a802f005c0068c24803745ec594401789ba00345fa40158cfe003600a800d1dc602a2006c027002a005c03e800d003601ec3b6878d01860724816875b024e022a00bc01f033e0054505802b002e00540138d9501da009c00f86bb00a9005e00f804d004e00ac00a80171b2a008407680338b42026c23382950fa20c9a010c015004e00ac6ca80ed003e00ac01384d1009a005400b8d950142199c0198a1b21de167c2338cbb097e11ec279883b0042111c2488048804343bc27984ef0c0613a450d84bf08ce167c36f84a102520cc42e882a91e6603ac36580211dce1b248634017804e00ac00a8d9501da0054013802b009a007c00b8d95229e13442d1809b02f201c465d85a70c0611ec29282c10736177422c830d147d013600a80270056018443740178b0e076c1738017009901862728d94809b015404e402b803e009c00a802b1f560ee416382d7009a01542c1806100d20a0c04a4061839225542718081128d013600f802b076a0e1400a802707720b1c7d580550b06018403482770d1a0a0c02688a080d333a475180a680c307242ff402b803e0e9c2868027002a076c2c3806107720ed404382ab00d2146c01584ef0a6100ae0b480550b0608b41748e15014e03740678091014a105c6a88d830cf600ac0444061803e00540308209114101860138055003e) (ReplayFast.packedGroup 5 0x10c2003c59f1f82093c00440058b3e443c02384368007000c15680070022167c002843521c6271443d40099d56134a003c0030b3e3f0412784cf0029000e001840d0b3e001c87f840700fe3f0400886230bca439c8b18255077a00248da85d105c2008a004c59f00061034003862321fe101c2f2916306d20fc4171801a800f133c31185f5049d000e2cf862300fe00442cf84170bc617d42ef878709b21f3c269816506ca000c21a843708ce118c23583bd03560f0420c82930726173c8a58495000e16d410385791d62002466c8d0f1a1633b468481a9003a07a2004c00919ea31fc6798cd5088a193c02b40098012004c42a8c82802706a400986830d3207a415f8c8e80271b34328844500ae3212004cceb19c2337c2258f3c800f12542f085df0bca17d42bf91610e4a128c19d8007192e00246724007807200ac0e740038bc613641b284d30f9e1e1c2ef807f00223c2c00c846708c611ac0f783bd07d20f0420c801300520e4c8a584950b3e173c1db8007216e000c6698cc5198632f46638077197d001e2fa8022800716d410390b7000e343c6308ced00063422003c0071a26319c6988d2919e6062403c844900a5001e06f8021000e316c0188ce0804331946938d1d1a2233c422580790312014a003c0df000e34e40188c72800f016403b844b19ea33bc03c80068033178c3e780110b3e438c43d40118b3e188c008859f0ba200162338004802f009400981e0800f0b0c0478696800b010c0028343067a001a002c00500860c7400b8035168d001e021831d002e001401a802d00020c7a002c299002e2d8c2cd8005000e099402081bf1f82010c00c80fb067a054a00cc29916c6166c003826500823f040ac840d0192010c00c833d07fa00fc3e9817f0ace008435a84590919006600b8b630b363f04021801906822d1a002cb63000e099414c804116c6010c002802f007a2022017c049000b010c5b18017000e1034002868b005e00f43cc803b02fe1acc373833d213a012c0008064807b10342cd83771f5a164c27482451dba3c94932402f8086005c102804d000200ba002c043002e013c0008051000a00f2017c33d07f900160218017000a1e6419e804a800b010c5b180050b560564017833d0fa501460218b63002e082c0a9840102fe3c9412d404f8086005c026804f02a60d0c3a5404d8086005c10283430099013e0218017009e1e641a18064809f010c5b180050b56056401783430e9d010e00680e2807730bc26e8bfe805f005c017401da0de111200cc9ef002f003400c801d00021e740ad8016803b00ec00cc00d002e002c02d801d0532001c13280410092)) (q (ReplayFast.packedGroup 2 0x340058fc10065000e0138005000615b2002c00d008900060008005140500060068a7f0002003c36c4005801a29fc1a08ba080070044001859f000a058401b8012800b000c2cf8fc10022001c2068004800f000c2cf8011000e002426780138c46179476240098022000c2cf8fc1000b005c2cf8005221e) (ReplayFast.packedGroup 0 0x6001400f8000800b009c00080030b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24259 : (runProg 6 (evenMask 217) (s24259,get4 s24259 0) p24259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h80 h94 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24259 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4724 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R (R Z5356 u36 36) u100 100),Z967,Z967⟩,⟨(R Z1893 u45 45),(R Z5783 u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z3029 57),(R Z7292 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4991 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5449 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3498,Z7838,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),Z5091,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5584 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2439 109),Z6478,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3809⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5212 u106 106),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1583,(R (R Z5673 u36 36) u100 100),Z1583,Z1583⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6944 u80 80),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4922,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),(R (R Z5376 u106 106) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u46 Z1942 46),(R Z5839 u114 114),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3204 126),(R Z7437 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z296,(R Z5010 u124 124),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5472 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6162,Z2212,Z2212⟩,Z3566⟩,⟨⟨(R u76 Z478 76),Z5118,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1349 28),Z5605,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2507,Z6614,Z2507,Z2507⟩,Z3859⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1603,(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),Z1603,Z1603⟩,⟨(R u126 Z2813 126),Z7032,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4376 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4950 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1021 u92 92),Z5400,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5860 u114 114) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z327 71),Z5041,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,Z5507,Z1206,Z1206⟩,⟨Z2243,(R Z6302 u80 80),Z2243,Z2243⟩,Z3644⟩,⟨⟨Z545,(R (R Z5137 u36 36) u100 100),Z545,Z545⟩,⟨(R u28 Z1398 28),Z5633,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2619,(R Z6686 u119 119),Z2619,Z2619⟩,Z4062⟩,⟨⟨Z859,Z5297,Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5714 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7154,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4504 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4973 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R Z5425 u114 114),Z1074,Z1074⟩,⟨Z2058,Z5986,Z2058,Z2058⟩,⟨Z3388,Z7685,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z343 7),(R Z5071 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,(R Z5540 u124 124),Z1227,Z1227⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6378,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3719⟩,⟨⟨(R u109 Z635 109),Z5173,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1484,(R (R Z5654 u36 36) u100 100),Z1484,Z1484⟩,⟨(R Z2664 u119 119),(R Z6883 u119 119),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z4126⟩,⟨⟨(R Z915 u114 114),(R (R Z5328 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5760 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u121 Z2951 121),Z7261,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4905,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5360 u36 36) u100 100),Z971,Z971⟩,⟨(R u109 Z1902 109),(R Z5787 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3034 57),(R (R Z7306 u80 80) u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,(R (R (R Z4996 u36 36) u100 100) u114 114),Z269,Z269⟩,⟨(R Z1123 u94 94),(R (R Z5453 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u46 Z2141 46),Z6086,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3505,Z7844,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R Z5096 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5591 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2444,Z6506,Z2444,Z2444⟩,Z3825⟩,⟨⟨(R u7 Z713 7),Z5221,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1588,(R (R Z5677 u36 36) u100 100),Z1588,Z1588⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6981 u119 119),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4280⟩⟩,⟨⟨⟨Z35,(R Z4927 u106 106),Z35,Z35⟩,⟨Z999,(R (R Z5380 u106 106) u124 124),Z999,Z999⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7457 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5015 u106 106) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5479 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,Z3583⟩,⟨⟨Z493,Z5123,Z493,Z493⟩,⟨Z1381,(R (R Z5611 u106 106) u114 114),Z1381,Z1381⟩,⟨(R u121 Z2544 121),Z6630,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3863⟩,⟨⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1611 28),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2827,Z7054,Z2827,Z2827⟩,(R (R Z4424 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5405 u114 114),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5868 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,Z7544,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5045 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,(R Z5515 u114 114),Z1212,Z1212⟩,⟨(R u76 Z2275 76),(R Z6326 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3651⟩,⟨⟨(R u76 Z587 76),(R Z5148 u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1405 28),Z5637,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2634,Z6702,Z2634,Z2634⟩,Z4080⟩,⟨⟨Z879,(R Z5312 u124 124),Z879,Z879⟩,⟨(R u65 Z1695 65),(R Z5723 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2920,(R Z7191 u80 80),Z2920,Z2920⟩,(R (R Z4512 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4978,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1079,Z5434,Z1079,Z1079⟩,⟨Z2071,Z6006,Z2071,Z2071⟩,⟨Z3422,Z7714,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z364 71),Z5077,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1231,(R Z5547 u106 106),Z1231,Z1231⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,Z3775⟩,⟨⟨Z652,(R (R Z5181 u114 114) u124 124),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5659 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2668,Z6909,Z2668,Z2668⟩,(R Z4152 u106 106)⟩,⟨⟨Z940,Z5341,Z940,Z940⟩,⟨(R Z1787 u36 36),(R Z5771 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2956 121),Z7267,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5364,Z976,Z976⟩,⟨(R u109 Z1911 109),(R Z5800 u124 124),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z3058 121),Z7388,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,(R (R (R Z5000 u36 36) u100 100) u124 124),Z288,Z288⟩,⟨(R Z1128 u94 94),(R Z5462 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2154 46),Z6102,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3530⟩,⟨⟨Z450,Z5101,Z450,Z450⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5595 u36 36) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2463,Z6570,Z2463,Z2463⟩,Z3829⟩,⟨⟨(R u7 Z723 7),(R Z5237 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1592,(R (R Z5688 u36 36) u100 100),Z1592,Z1592⟩,⟨(R (R Z2767 u119 119) u125 125),Z6990,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R (R Z4324 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4937,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5385,Z1006,Z1006⟩,⟨(R Z1971 u110 110),Z5847,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3256,(R Z7470 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5019 u106 106) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5491,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,Z6214,Z2234,Z2234⟩,Z3591⟩,⟨⟨(R u76 Z520 76),(R (R Z5127 u36 36) u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1388 u92 92),(R (R Z5615 u106 106) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2551 121),(R Z6650 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R Z5271 u106 106) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5704 u36 36) u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2848,(R Z7074 u80 80),Z2848,Z2848⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4960 u114 114),Z87,Z87⟩,⟨Z1056,Z5412,Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z5954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,Z7634,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),Z5050,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1219,(R (R Z5523 u36 36) u100 100),Z1219,Z1219⟩,⟨(R u109 Z2339 109),(R Z6342 u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3689⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5153 u106 106),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5641 u114 114) u124 124),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2647,Z6804,Z2647,Z2647⟩,Z4096⟩,⟨⟨Z895,(R Z5317 u106 106),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5745 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2928 u119 119) u128 128),(R (R Z7201 u80 80) u119 119),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4982,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5440,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z6022,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3428,Z7778,Z3428,Z3428⟩⟩,⟨⟨(R Z386 u80 80),(R Z5082 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1235,(R Z5553 u114 114),Z1235,Z1235⟩,⟨(R u109 Z2430 109),Z6418,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3783⟩,⟨⟨(R u46 Z659 46),(R Z5190 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1554,(R (R (R Z5663 u36 36) u100 100) u106 106),Z1554,Z1554⟩,⟨Z2677,Z6913,Z2677,Z2677⟩,Z4196⟩,⟨⟨Z945,(R Z5346 u114 114),Z945,Z945⟩,⟨Z1791,(R (R Z5775 u106 106) u114 114),Z1791,Z1791⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4915 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R Z5371 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1925,Z5807,Z1925,Z1925⟩,⟨(R u28 Z3080 28),(R Z7423 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z292,(R Z5006 u114 114),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5468 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,Z3546⟩,⟨⟨(R u76 Z467 76),Z5108,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1339 u94 94),Z5601,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6598 u119 119),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3837⟩,⟨⟨(R u71 Z748 71),Z5246,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,(R (R Z5692 u36 36) u100 100),Z1598,Z1598⟩,⟨(R u126 Z2800 126),Z7017,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4943,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1015,Z5389,Z1015,Z1015⟩,⟨(R Z1976 u110 110),Z5851,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z7482 u80 80) u119 119),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z5037,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R (R Z5497 u114 114) u124 124),Z1195,Z1195⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,Z3613⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1392 u92 92),Z5621,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6670 u119 119),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R u65 Z851 65),Z5278,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5710 u106 106),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2885,(R Z7127 u119 119),Z2885,Z2885⟩,(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5416,Z1067,Z1067⟩,⟨Z2030,(R Z5970 u80 80),Z2030,Z2030⟩,⟨Z3380,(R Z7659 u119 119),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),(R Z5056 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5528 u36 36) u100 100),Z1223,Z1223⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6358,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3696⟩,⟨⟨(R Z621 u45 45),Z5158,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1461,Z5649,Z1461,Z1461⟩,⟨(R Z2660 u119 119),Z6837,(R Z2660 u119 119),(R Z2660 u119 119)⟩,(R Z4114 u124 124)⟩,⟨⟨Z911,Z5323,Z911,Z911⟩,⟨Z1729,(R Z5756 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4987,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R (R Z5444 u36 36) u100 100) u106 106),Z1105,Z1105⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z3469,Z7813,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),(R Z5086 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5569,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2434,Z6434,Z2434,Z2434⟩,Z3801⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5201,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1568,(R (R (R Z5668 u36 36) u100 100) u106 106),Z1568,Z1568⟩,⟨Z2699,Z6928,Z2699,Z2699⟩,Z4244⟩,⟨⟨Z958,Z5351,Z958,Z958⟩,⟨(R Z1814 u100 100),(R Z5779 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3019 57),Z7283,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4688 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4730 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z968,(R (R (R Z5357 u36 36) u100 100) u114 114),Z968,Z968⟩,⟨Z1894,(R (R Z5784 u106 106) u124 124),Z1894,Z1894⟩,⟨(R u57 Z3030 57),(R Z7293 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z247,(R (R (R Z4992 u36 36) u100 100) u106 106),Z247,Z247⟩,⟨Z1115,(R (R Z5450 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6074,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3500,(R Z7839 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R Z5092 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5587 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2440 109),Z6486,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3818⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨Z1584,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1584,Z1584⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6957,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R (R Z4268 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4923,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z988 28),(R Z5377 u106 106),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1954,(R Z5840 u114 114),Z1954,Z1954⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7440 u80 80),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z298,Z5011,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5474,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,Z3568⟩,⟨⟨(R u76 Z480 76),Z5120,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1358,(R Z5606 u124 124),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6618,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3860⟩,⟨⟨(R Z781 u12 12),(R (R Z5255 u36 36) u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1604,(R (R (R Z5697 u36 36) u100 100) u114 114),Z1604,Z1604⟩,⟨(R u126 Z2818 126),(R Z7033 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4951,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1022 u92 92),(R Z5401 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1987 7),(R (R Z5862 u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z5042 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,(R (R Z5509 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2245,(R Z6306 u80 80),Z2245,Z2245⟩,Z3645⟩,⟨⟨(R u76 Z574 76),(R Z5138 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1399 28),Z5634,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2620,Z6690,Z2620,Z2620⟩,Z4064⟩,⟨⟨Z864,(R (R Z5301 u114 114) u124 124),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5715 u106 106) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7166 u119 119),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4506 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨Z141,Z4974,Z141,Z141⟩,⟨Z1075,(R (R Z5431 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2059,Z5994,Z2059,Z2059⟩,⟨Z3390,Z7700,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),Z5073,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R Z5544 u106 106),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6382,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3722⟩,⟨⟨(R u109 Z641 109),Z5175,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1485,(R (R Z5656 u36 36) u100 100),Z1485,Z1485⟩,⟨(R Z2665 u119 119),Z6887,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4130⟩,⟨⟨(R Z916 u114 114),(R Z5330 u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5768 u106 106) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2952 121),(R Z7264 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4588 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4906,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1903,(R (R Z5788 u106 106) u124 124),Z1903,Z1903⟩,⟨(R u121 Z3055 121),Z7346,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z270,(R (R Z4997 u36 36) u100 100),Z270,Z270⟩,⟨(R Z1124 u94 94),(R Z5454 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 Z2147 46),Z6090,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3506,(R Z7845 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),Z5098,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1288,Z1288⟩,⟨Z2452,Z6510,Z2452,Z2452⟩,Z3826⟩,⟨⟨(R u7 Z714 7),(R Z5225 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1589,Z1589⟩,⟨(R (R Z2744 u54 54) u61 61),Z6983,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4931 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R Z5381 u106 106),Z1000,Z1000⟩,⟨Z1963,Z5844,Z1963,Z1963⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5016 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5488 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,Z3585⟩,⟨⟨(R Z514 u12 12),Z5124,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R Z5612 u106 106),Z1384,Z1384⟩,⟨(R u121 Z2547 121),Z6634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),Z5267,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1612 28),(R (R Z5701 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2830,Z7056,Z2830,Z2830⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4956 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z5406 u114 114) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z5869 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R Z5046 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1213,Z5517,Z1213,Z1213⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z6330 u80 80),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3661⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5150 u106 106),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u28 Z1407 28),(R Z5638 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2635,(R Z6710 u119 119),Z2635,Z2635⟩,(R Z4082 u106 106)⟩,⟨⟨Z882,Z5314,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5732 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2923,(R Z7195 u80 80),Z2923,Z2923⟩,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4979 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨Z2072,Z6010,Z2072,Z2072⟩,⟨Z3424,(R Z7717 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R Z5078 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5548 u106 106),Z1232,Z1232⟩,⟨Z2407,(R Z6398 u119 119),Z2407,Z2407⟩,Z3776⟩,⟨⟨Z653,Z5184,Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5660 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2670,Z6910,Z2670,Z2670⟩,(R Z4182 u124 124)⟩,⟨⟨Z941,(R Z5342 u106 106),Z941,Z941⟩,⟨(R Z1788 u36 36),(R (R Z5772 u106 106) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2957 121),(R Z7271 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4911 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),Z5366,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u109 Z1914 109),Z5801,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z3059 121),Z7393,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,(R (R Z5001 u36 36) u100 100),Z289,Z289⟩,⟨Z1129,(R Z5464 u106 106),Z1129,Z1129⟩,⟨(R Z2160 u58 58),Z6106,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3531⟩,⟨⟨Z459,Z5102,Z459,Z459⟩,⟨Z1322,(R (R (R Z5596 u36 36) u100 100) u124 124),Z1322,Z1322⟩,⟨Z2472,Z6574,Z2472,Z2472⟩,Z3830⟩,⟨⟨(R u71 Z742 71),Z5240,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,(R (R Z5689 u36 36) u100 100),Z1594,Z1594⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z6991 u119 119),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4940 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5386,Z1008,Z1008⟩,⟨(R Z1972 u110 110),(R Z5848 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7472 u80 80),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5020 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1177 u119 119),(R Z5492 u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2236,Z6226,Z2236,Z2236⟩,Z3593⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5128 u36 36) u100 100) u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1389 u92 92),(R Z5616 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2556 u114 114),Z6654,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R Z5272 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5705 u36 36) u100 100) u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2850,Z7107,Z2850,Z2850⟩,(R (R Z4470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5413 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5958,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z7636,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R Z5052 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1220,(R (R Z5525 u36 36) u100 100),Z1220,Z1220⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z6346 u80 80) u119 119),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3690⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5154 u106 106),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5642 u114 114),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2649,Z6807,Z2649,Z2649⟩,(R Z4100 u114 114)⟩,⟨⟨Z901,Z5318,Z901,Z901⟩,⟨(R u65 Z1704 65),Z5746,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2929 u119 119) u128 128),Z7227,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5441 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),(R Z6026 u119 119),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3430,Z7792,Z3430,Z3430⟩⟩,⟨⟨Z387,Z5083,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5556,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2431 109),Z6422,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3784⟩,⟨⟨Z663,(R Z5192 u124 124),Z663,Z663⟩,⟨Z1557,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1557,Z1557⟩,⟨Z2679,(R Z6916 u119 119),Z2679,Z2679⟩,(R (R Z4206 u36 36) u100 100)⟩,⟨⟨Z948,Z5348,Z948,Z948⟩,⟨Z1805,(R (R Z5776 u106 106) u114 114),Z1805,Z1805⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7277 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4668 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4917,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z984 28),Z5372,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,Z5810,Z1928,Z1928⟩,⟨(R u28 Z3081 28),(R Z7432 u80 80),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5469 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,Z3550⟩,⟨⟨(R u76 Z469 76),(R (R Z5115 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5602 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6602,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3839⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5248 u36 36) u100 100) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1600,Z1600⟩,⟨(R u126 Z2806 126),Z7018,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4945,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),(R Z5397 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1977,(R Z5852 u124 124),Z1977,Z1977⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7484 u80 80),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z5038,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5498 u114 114),Z1197,Z1197⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,Z3620⟩,⟨⟨(R u76 Z529 76),(R (R Z5133 u36 36) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,(R Z5623 u124 124),Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),Z6674,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3885⟩,⟨⟨(R u65 Z853 65),Z5282,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R (R Z5711 u106 106) u114 114),Z1659,Z1659⟩,⟨Z2888,Z7149,Z2888,Z2888⟩,(R (R (R Z4490 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4967 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5417 u124 124),Z1070,Z1070⟩,⟨(R Z2052 u36 36),Z5974,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3382,(R Z7672 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),Z5058,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5529 u36 36) u100 100),Z1224,Z1224⟩,⟨(R (R u109 Z2347 109) u125 125),Z6366,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3708⟩,⟨⟨(R u109 Z629 109),Z5162,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5650 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2661 u119 119),Z6861,(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R Z4116 u124 124)⟩,⟨⟨(R Z912 u114 114),Z5324,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1734 u36 36),(R Z5757 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4988,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z5445 u36 36) u100 100),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z6042 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3470,(R Z7814 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z415 65),Z5087,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z5570 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩,Z3803⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5206 u124 124),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1580,(R (R (R Z5669 u36 36) u100 100) u106 106),Z1580,Z1580⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6932 u80 80),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4248 u124 124)⟩,⟨⟨Z961,(R (R Z5352 u36 36) u100 100),Z961,Z961⟩,⟨(R Z1815 u100 100),(R Z5780 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7286 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4690 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5358 u36 36) u100 100),Z969,Z969⟩,⟨Z1898,(R Z5785 u106 106),Z1898,Z1898⟩,⟨(R u57 Z3031 57),(R Z7295 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z267,(R (R Z4993 u36 36) u100 100),Z267,Z267⟩,⟨Z1118,(R (R Z5451 u36 36) u100 100),Z1118,Z1118⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6078,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3501,Z7840,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),Z5093,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5588 u36 36) u100 100) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2441 109),(R Z6490 u119 119),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3823⟩,⟨⟨(R u7 Z707 7),Z5218,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R (R Z5675 u36 36) u100 100),Z1585,Z1585⟩,⟨Z2735,Z6971,Z2735,Z2735⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4925 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z990 28),(R Z5378 u106 106),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1957,(R (R Z5841 u114 114) u124 124),Z1957,Z1957⟩,⟨Z3211,(R (R Z7443 u80 80) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),(R Z5012 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5475 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2221,(R Z6174 u80 80),Z2221,Z2221⟩,Z3581⟩,⟨⟨Z483,(R Z5121 u114 114),Z483,Z483⟩,⟨Z1378,(R Z5608 u106 106),Z1378,Z1378⟩,⟨(R u57 Z2512 57),Z6622,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5256 u36 36) u100 100) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1605,(R (R Z5698 u36 36) u100 100),Z1605,Z1605⟩,⟨(R Z2821 u114 114),Z7046,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4953,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5402,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5864 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z7510,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R Z5043 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1209,(R Z5511 u106 106),Z1209,Z1209⟩,⟨Z2248,(R Z6318 u80 80),Z2248,Z2248⟩,Z3647⟩,⟨⟨(R u76 Z576 76),Z5141,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1401 28),Z5635,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2623,Z6694,Z2623,Z2623⟩,Z4068⟩,⟨⟨Z875,Z5307,Z875,Z875⟩,⟨(R u65 Z1692 65),(R Z5716 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2916,(R Z7169 u119 119),Z2916,Z2916⟩,(R (R (R Z4508 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4975,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨Z2064,Z5998,Z2064,Z2064⟩,⟨Z3412,Z7701,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z361 71),Z5075,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1229,(R (R Z5545 u106 106) u114 114),Z1229,Z1229⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6386,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3756⟩,⟨⟨(R u109 Z644 109),(R Z5176 u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1487,Z1487⟩,⟨Z2666,Z6889,Z2666,Z2666⟩,(R (R Z4142 u36 36) u100 100)⟩,⟨⟨Z917,Z5333,Z917,Z917⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5769 u106 106),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4908,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R (R Z5362 u36 36) u100 100),Z973,Z973⟩,⟨(R u109 Z1905 109),(R Z5796 u114 114),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z3056 121),Z7373,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z272,(R (R Z4998 u36 36) u100 100),Z272,Z272⟩,⟨(R Z1126 u94 94),Z5457,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2149 46),Z6094,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3519,(R Z7851 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z436,Z5099,Z436,Z436⟩,⟨(R u28 Z1290 28),(R (R Z5593 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2454,Z6526,Z2454,Z2454⟩,Z3827⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R (R Z5679 u36 36) u100 100),Z1590,Z1590⟩,⟨Z2751,Z6985,Z2751,Z2751⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4935 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5383,Z1002,Z1002⟩,⟨Z1966,(R Z5845 u124 124),Z1966,Z1966⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7466 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5017 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,Z3586⟩,⟨⟨(R Z515 u12 12),(R Z5125 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,(R Z5613 u106 106),Z1386,Z1386⟩,⟨(R u121 Z2548 121),Z6638,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5268 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R (R Z5702 u36 36) u100 100),Z1614,Z1614⟩,⟨Z2834,(R Z7068 u80 80),Z2834,Z2834⟩,Z4436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4957,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z5407 u114 114),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R Z5871 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,Z7628,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z333 71),Z5047,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1215,(R (R Z5521 u36 36) u100 100),Z1215,Z1215⟩,⟨(R u109 Z2334 109),(R Z6334 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3663⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5151 u106 106) u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u28 Z1409 28),(R Z5639 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2642,Z6793,Z2642,Z2642⟩,(R Z4084 u106 106)⟩,⟨⟨Z891,(R (R Z5315 u36 36) u100 100),Z891,Z891⟩,⟨(R u65 Z1700 65),(R Z5736 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7198 u80 80),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4980,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1088,(R Z5437 u114 114),Z1088,Z1088⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z3425,Z7728,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z367 71),Z5079,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1233,(R (R Z5549 u106 106) u124 124),Z1233,Z1233⟩,⟨(R u109 Z2428 109),Z6406,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3778⟩,⟨⟨Z654,(R Z5188 u124 124),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5661 u36 36) u100 100) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2671,Z6911,Z2671,Z2671⟩,(R Z4184 u124 124)⟩,⟨⟨Z942,Z5343,Z942,Z942⟩,⟨(R Z1789 u36 36),(R Z5773 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2961 121),Z7272,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4912,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z979 28),(R Z5367 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1920,(R Z5802 u114 114),Z1920,Z1920⟩,⟨(R u121 Z3060 121),(R Z7409 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z290,(R Z5002 u106 106),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5466 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z6110 u80 80),Z2189,Z2189⟩,Z3534⟩,⟨⟨Z460,(R Z5105 u106 106),Z460,Z460⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5597 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2485,Z6586,Z2485,Z2485⟩,Z3833⟩,⟨⟨(R u71 Z745 71),Z5243,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,(R (R Z5690 u36 36) u100 100),Z1595,Z1595⟩,⟨(R Z2770 u125 125),Z7001,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4941,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5387,Z1009,Z1009⟩,⟨(R Z1974 u110 110),Z5849,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7477 u80 80),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z5022,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5493,Z1182,Z1182⟩,⟨Z2237,(R Z6230 u119 119),Z2237,Z2237⟩,Z3594⟩,⟨⟨(R u76 Z523 76),(R (R Z5129 u36 36) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1390 u92 92),Z5618,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2576,Z6658,Z2576,Z2576⟩,Z3882⟩,⟨⟨(R u65 Z847 65),(R (R Z5275 u106 106) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5706 u36 36) u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2878,(R Z7117 u119 119),Z2878,Z2878⟩,(R (R (R Z4474 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5414,Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3376,Z7639,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),Z5053,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,(R (R (R Z5526 u36 36) u100 100) u114 114),Z1221,Z1221⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6350,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3691⟩,⟨⟨Z599,(R (R Z5155 u106 106) u124 124),Z599,Z599⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5643,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2655,Z6816,Z2655,Z2655⟩,Z4108⟩,⟨⟨Z902,Z5320,Z902,Z902⟩,⟨Z1706,(R Z5750 u124 124),Z1706,Z1706⟩,⟨(R Z2930 u128 128),(R Z7237 u119 119),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4985 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5442,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),Z6030,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3441,(R Z7793 u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),Z5084,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5557 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2432,Z6426,Z2432,Z2432⟩,Z3787⟩,⟨⟨(R u46 Z670 46),(R (R Z5196 u36 36) u100 100),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1560,(R (R (R (R Z5666 u36 36) u100 100) u106 106) u114 114),Z1560,Z1560⟩,⟨Z2681,Z6918,Z2681,Z2681⟩,(R Z4214 u106 106)⟩,⟨⟨Z950,Z5349,Z950,Z950⟩,⟨Z1808,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1808,Z1808⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7278,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4678 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4919 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z985 28),(R Z5373 u106 106),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1931,(R Z5814 u124 124),Z1931,Z1931⟩,⟨(R u28 Z3091 28),(R (R Z7433 u80 80) u119 119),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z294,Z5008,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5470 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,Z3563⟩,⟨⟨Z472,Z5116,Z472,Z472⟩,⟨Z1341,Z5603,Z1341,Z1341⟩,⟨(R (R Z2505 u80 80) u128 128),Z6606,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3854⟩,⟨⟨(R u71 Z751 71),(R (R Z5249 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1601,(R (R (R Z5694 u36 36) u100 100) u114 114),Z1601,Z1601⟩,⟨(R u126 Z2807 126),Z7027,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4946 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1018 u92 92),Z5398,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z5855 u114 114) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R (R Z7485 u80 80) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),Z5039,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1200,(R Z5501 u124 124),Z1200,Z1200⟩,⟨Z2241,(R Z6294 u80 80),Z2241,Z2241⟩,Z3633⟩,⟨⟨Z535,(R (R Z5135 u36 36) u100 100),Z535,Z535⟩,⟨(R u28 Z1395 28),Z5624,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6678,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3886⟩,⟨⟨(R u65 Z854 65),(R Z5283 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5712 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2897,(R Z7151 u119 119),Z2897,Z2897⟩,(R (R (R Z4492 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4969 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z5419 u36 36) u100 100),Z1072,Z1072⟩,⟨(R Z2053 u36 36),Z5978,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3385,Z7683,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z341 7),(R Z5063 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1225,(R (R (R Z5530 u36 36) u100 100) u124 124),Z1225,Z1225⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6370,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3716⟩,⟨⟨Z631,(R Z5163 u124 124),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5652 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2662 u119 119),Z6872,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z4120⟩,⟨⟨(R Z913 u114 114),(R Z5325 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5758 u106 106),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7244,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4582 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5447 u36 36) u100 100),Z1108,Z1108⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6046,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3471,Z7823,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z418 65),Z5089,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5575 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2437,(R Z6446 u119 119),Z2437,Z2437⟩,Z3805⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5207,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1581,(R (R (R (R Z5670 u36 36) u100 100) u106 106) u124 124),Z1581,Z1581⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6934 u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z4254⟩,⟨⟨Z964,(R (R (R Z5353 u36 36) u100 100) u106 106),Z964,Z964⟩,⟨(R Z1816 u100 100),(R (R Z5781 u106 106) u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z3021 57),Z7288,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4904,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,(R (R Z5359 u36 36) u100 100),Z970,Z970⟩,⟨(R u109 Z1899 109),(R (R Z5786 u106 106) u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3032 57),(R Z7303 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z268,(R (R Z4995 u36 36) u100 100),Z268,Z268⟩,⟨Z1121,(R (R (R Z5452 u36 36) u100 100) u124 124),Z1121,Z1121⟩,⟨(R u46 Z2137 46),Z6082,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3503,Z7843,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),Z5095,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5589 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2443 109),Z6502,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3824⟩,⟨⟨(R u7 Z710 7),Z5219,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1586,(R (R Z5676 u36 36) u100 100),Z1586,Z1586⟩,⟨(R (R Z2740 u54 54) u61 61),Z6980,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4926,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R Z5379 u106 106),Z997,Z997⟩,⟨Z1960,(R Z5842 u114 114),Z1960,Z1960⟩,⟨Z3231,(R Z7453 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z312 7),(R Z5014 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z5476,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6178,Z2222,Z2222⟩,Z3582⟩,⟨⟨(R Z491 u106 106),Z5122,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1379,(R Z5610 u106 106),Z1379,Z1379⟩,⟨(R u57 Z2518 57),(R Z6626 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3862⟩,⟨⟨(R Z784 u12 12),(R Z5258 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1606,(R (R Z5699 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2826,(R Z7052 u119 119),Z2826,Z2826⟩,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4954 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5403 u114 114),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5866 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,Z7520,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R Z5044 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5514,Z1210,Z1210⟩,⟨Z2254,(R Z6322 u80 80),Z2254,Z2254⟩,Z3649⟩,⟨⟨(R u76 Z581 76),(R Z5146 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1403 28),(R Z5636 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2632,(R Z6698 u119 119),Z2632,Z2632⟩,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z877,(R Z5310 u124 124),Z877,Z877⟩,⟨(R u65 Z1694 65),Z5718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2917,(R Z7187 u119 119),Z2917,Z2917⟩,(R (R Z4510 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4977 u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1077,(R Z5433 u106 106),Z1077,Z1077⟩,⟨Z2070,Z6002,Z2070,Z2070⟩,⟨Z3415,Z7708,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5076 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1230,(R Z5546 u106 106),Z1230,Z1230⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6390,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3763⟩,⟨⟨Z646,Z5177,Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5658 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2667,(R Z6902 u80 80),Z2667,Z2667⟩,Z4148⟩,⟨⟨Z938,(R (R Z5340 u36 36) u100 100),Z938,Z938⟩,⟨Z1765,(R Z5770 u106 106),Z1765,Z1765⟩,⟨(R u121 Z2955 121),Z7266,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4909 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R Z5363 u106 106),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u109 Z1908 109),Z5799,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z3057 121),Z7375,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z287,(R (R Z4999 u36 36) u100 100),Z287,Z287⟩,⟨(R Z1127 u94 94),(R Z5458 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z6098 u119 119),Z2151,Z2151⟩,⟨Z3528,(R Z7852 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z440,(R Z5100 u124 124),Z440,Z440⟩,⟨(R u28 Z1302 28),(R (R Z5594 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2459,(R Z6530 u119 119),Z2459,Z2459⟩,Z3828⟩,⟨⟨(R u7 Z722 7),(R (R Z5235 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R (R Z5687 u36 36) u100 100) u114 114),Z1591,Z1591⟩,⟨(R (R Z2766 u119 119) u125 125),Z6988,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4936,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R Z5384 u114 114),Z1003,Z1003⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7469 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5018 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5490,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,Z6206,Z2233,Z2233⟩,Z3589⟩,⟨⟨(R Z518 u12 12),Z5126,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,(R Z5614 u106 106),Z1387,Z1387⟩,⟨(R u121 Z2550 121),Z6646,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5270 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1623 28),(R (R (R Z5703 u36 36) u100 100) u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2836,(R Z7070 u80 80),Z2836,Z2836⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5409,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z5872 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,(R Z7629 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z334,(R Z5049 u124 124),Z334,Z334⟩,⟨Z1217,(R (R (R Z5522 u36 36) u100 100) u106 106),Z1217,Z1217⟩,⟨(R u109 Z2336 109),(R Z6338 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3668⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5152 u106 106),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1412 28),(R Z5640 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2643,Z6795,Z2643,Z2643⟩,Z4094⟩,⟨⟨Z892,Z5316,Z892,Z892⟩,⟨(R u65 Z1701 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7200 u80 80),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4981 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5439,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z6018,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3427,(R Z7729 u119 119),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),Z5081,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1234,(R Z5550 u106 106),Z1234,Z1234⟩,⟨(R u109 Z2429 109),Z6414,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3780⟩,⟨⟨Z657,Z5189,Z657,Z657⟩,⟨Z1553,(R (R Z5662 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2675,Z6912,Z2675,Z2675⟩,Z4192⟩,⟨⟨Z943,Z5345,Z943,Z943⟩,⟨(R Z1790 u36 36),(R (R Z5774 u106 106) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4914,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5368,Z980,Z980⟩,⟨Z1924,(R Z5806 u114 114),Z1924,Z1924⟩,⟨(R Z3069 u124 124),(R Z7421 u80 80),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z291,Z5005,Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5467 u106 106) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2190,Z6114,Z2190,Z2190⟩,Z3545⟩,⟨⟨(R Z461 u12 12),Z5106,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5598 u106 106),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6594,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3835⟩,⟨⟨(R u71 Z746 71),(R Z5245 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,(R (R (R Z5691 u36 36) u100 100) u124 124),Z1597,Z1597⟩,⟨(R (R Z2771 u119 119) u125 125),Z7014,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4942 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,(R Z5388 u124 124),Z1012,Z1012⟩,⟨(R Z1975 u110 110),(R Z5850 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7479 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5027 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R Z5496 u114 114),Z1193,Z1193⟩,⟨Z2238,(R Z6234 u80 80),Z2238,Z2238⟩,Z3596⟩,⟨⟨(R u76 Z525 76),(R (R Z5131 u36 36) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1391 u92 92),Z5620,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6666,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5276 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5707 u36 36) u100 100) u124 124),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2884,Z7119,Z2884,Z2884⟩,(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5415 u124 124),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),(R Z5054 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5527 u36 36) u100 100),Z1222,Z1222⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6354,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3692⟩,⟨⟨Z620,(R Z5156 u106 106),Z620,Z620⟩,⟨Z1447,(R Z5648 u124 124),Z1447,Z1447⟩,⟨Z2659,Z6827,Z2659,Z2659⟩,Z4112⟩,⟨⟨Z904,(R Z5321 u114 114),Z904,Z904⟩,⟨Z1712,(R (R Z5755 u106 106) u114 114),Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z7239,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4986,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5443 u36 36) u100 100),Z1103,Z1103⟩,⟨(R Z2082 u100 100),Z6034,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3443,Z7812,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z5085,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5566 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2433,Z6430,Z2433,Z2433⟩,Z3789⟩,⟨⟨Z683,(R Z5198 u106 106),Z683,Z683⟩,⟨Z1566,(R (R (R Z5667 u36 36) u100 100) u106 106),Z1566,Z1566⟩,⟨Z2684,Z6920,Z2684,Z2684⟩,(R Z4216 u106 106)⟩,⟨⟨Z952,(R Z5350 u124 124),Z952,Z952⟩,⟨(R Z1813 u100 100),(R (R Z5778 u106 106) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3018,(R Z7282 u119 119),Z3018,Z3018⟩,(R Z4682 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4921,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z5375 u106 106),Z986,Z986⟩,⟨Z1937,(R Z5838 u114 114),Z1937,Z1937⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7435 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z295,Z5009,Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5471 u106 106) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6154,Z2210,Z2210⟩,Z3564⟩,⟨⟨(R u76 Z477 76),(R Z5117 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1346 28),Z5604,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6610,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3858⟩,⟨⟨(R Z779 u12 12),(R (R Z5251 u36 36) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1602,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1602,Z1602⟩,⟨(R u126 Z2812 126),(R Z7030 u119 119),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4949,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u92 92),Z5399,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,(R (R Z7488 u80 80) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z5040 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,(R Z5504 u124 124),Z1205,Z1205⟩,⟨Z2242,(R Z6298 u80 80),Z2242,Z2242⟩,Z3642⟩,⟨⟨Z538,(R (R (R Z5136 u36 36) u100 100) u124 124),Z538,Z538⟩,⟨(R u28 Z1396 28),(R Z5632 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2613,Z6682,Z2613,Z2613⟩,Z4056⟩,⟨⟨(R u65 Z856 65),(R Z5296 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5713 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7153,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4496 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5421 u106 106),Z1073,Z1073⟩,⟨(R Z2055 u36 36),Z5982,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3386,(R Z7684 u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z342 7),Z5066,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,(R (R Z5531 u36 36) u100 100),Z1226,Z1226⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6374,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3718⟩,⟨⟨(R u109 Z632 109),Z5164,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5653 u36 36) u100 100) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2663,Z6879,Z2663,Z2663⟩,Z4124⟩,⟨⟨(R Z914 u114 114),Z5326,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5759 u106 106) u124 124),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2949 121),(R Z7247 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4584 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4990,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1109,Z1109⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3472,(R Z7829 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5090 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5576 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2438 109),Z6462,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3806⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5210 u36 36) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1582,(R (R (R Z5671 u36 36) u100 100) u106 106),Z1582,Z1582⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6942 u80 80),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4264⟩,⟨⟨Z966,(R (R Z5354 u36 36) u100 100),Z966,Z966⟩,⟨Z1871,(R Z5782 u106 106),Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7289 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4716 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24259 ok24259)
