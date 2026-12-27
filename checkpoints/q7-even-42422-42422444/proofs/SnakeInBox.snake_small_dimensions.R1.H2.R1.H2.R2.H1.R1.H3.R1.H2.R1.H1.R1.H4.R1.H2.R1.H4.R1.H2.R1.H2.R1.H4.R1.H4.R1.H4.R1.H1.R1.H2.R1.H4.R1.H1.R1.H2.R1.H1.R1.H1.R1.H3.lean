import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s43355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 8781695123058330501190) (lf 57349)) (node (lf 10537353356) (lf 1080992562489983082) (lf 10537353356) (lf 10537353356)) (node (lf 15637995717) (lf 9150566944242804670516) (lf 15637995717) (lf 15637995717)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363))) (node (node (lf 10268844169) (lf 3457383) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 8412697194487219961932) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 1130514570432561222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 1080949681536499740) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 116557561364534) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 136355548954736) (lf 4228309039) (lf 4228309039)) (node (lf 16711950553) (lf 1103496267847827476) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 1044917583901622294) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (node (lf 15638077577) (lf 963882476215304246) (lf 15638077577) (lf 15638077577)) (node (lf 57731273482311) (lf 1130500274633703462) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112709673787525) (lf 3391859) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816082665643) (lf 8412526031313100505116) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 8634085149367948017748) (lf 16040714443) (lf 16040714443)) (node (lf 925773) (lf 1130534361910591562) (lf 925773) (lf 925773))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1103486371437723656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 891789696731185164) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1053944576715079738) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 8043699245025388494892) (lf 13356277955) (lf 13356277955)) (node (lf 1126021967331868826) (lf 1130512368188047382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 7969849208440028119066) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 1053925882802389016) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1035947767908483126) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 1103500667370799146) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 3288703019) (lf 8486484144393913319452) (lf 3288703019) (lf 3288703019)) (node (lf 16174948559) (lf 8855446079352376918102) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 5682227753418909384712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 16644104312) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751396) (lf 125358553464916) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571270) (lf 134699569905676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 6125012668180596998164) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029725442067) (lf 1080980466318344203) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747289283) (lf 8855446056262632734764) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025162959) (lf 1103489671180615706) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 8560081973902582349860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 8634040080386325397528) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 8043744288718243676218) (lf 1679437) (lf 1679437)) (node (lf 1621361843598311524) (lf 1130514569895690302) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695879) (lf 1026904286984699928) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 8855491117547673960538) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913457) (lf 7305658325498614562824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309060) (lf 981883683873701940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638576050203) (lf 131956025983066) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1130525561656688652) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 8560081965106489327636) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 1117012562409111563) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687948871) (lf 8412634130898297126964) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 134703328296992) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 8560289142783976652842) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548869) (lf 3326257) (lf 8560262142076933308496) (lf 548869)) (node (lf 2214846491) (lf 1117021358502264843) (lf 2214846491) (lf 2214846491)) (node (lf 14027382921) (lf 8855446060660679245876) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 126455515504774) (lf 117658213859356) (lf 126455515504774) (lf 126455515504774)) (node (lf 5302214727) (lf 8634112166567665778764) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 1130522267014070342) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 11543830572) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 12482723894) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109380) (lf 1130480481410842632) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056437) (lf 7969660049559096819724) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 123154631229494) (lf 1677910037) (lf 1677910037)) (node (lf 12819325087) (lf 8633886968994110799916) (lf 12819325087) (lf 12819325087)) (node (lf 9150593986187843240088) (lf 1130525562193559572) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3252619) (lf 8560036930209727168534) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 126454038577176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044949476048404616) (lf 1080976068271767606) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 65428391780423) (lf 1130512369261789222) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 9150395794262824747036) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 9150611997831264501844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 630829) (lf 1103509466014089296) (lf 630829) (lf 630829))) (node (node (lf 7748434236364146507923) (lf 15301927012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 128655343566906) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 1130522262853320712) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 7453250294686092181516) (lf 2007269) (lf 2007269))) (node (node (lf 119307280507029) (lf 1026932874555457612) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624729795) (lf 8855355984270085161004) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 936845484885409824) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 8412634115505134338072) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1080987063388209206) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394310) (lf 1130531061228175402) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 1105931) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8634103132980131954716) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 9150621006130030886998) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994831) (lf 7969660047360073564168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516071190661) (lf 1026915282369413164) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405351) (lf 136353669906516) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 8559982885914686996500) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 1008923970718318603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369609413) (lf 8634112148975479734316) (lf 15369609413) (lf 15369609413)) (node (lf 8265145767599913156766) (lf 1130517866014703642) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244315) (lf 7453376409769309945894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 8634058094784834912280) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 8634058113476532584506) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 1103509464806129726) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581133446) (lf 10470121500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8855464099248444571744) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074449) (lf 8191246156226359771144) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836371475) (lf 1035926879402246196) (lf 47830836371475) (lf 47830836371475)) (node (lf 1414162721943142426) (lf 128657893703776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 119311441764505) (lf 1130488178797658132) (lf 119311441764505) (lf 119311441764505)) (node (lf 17181917428) (lf 7969885233938512265236) (lf 17181917428) (lf 17181917428))) (node (node (lf 8043618171440365453450) (lf 1053965465221333003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504854511622) (lf 8486457135990288580660) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140752589668568) (lf 138002265882656) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 8781623053369664536624) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 8560289168072744091736) (lf 286739)) (node (lf 2080595991) (lf 8486204919017992585240) (lf 2080595991) (lf 2080595991)) (node (lf 14564335813) (lf 9150611980239078457396) (lf 14564335813) (lf 14564335813)) (node (lf 125909316706469) (lf 1103500666968145956) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3539307) (lf 1269899) (lf 1269899)) (node (lf 58827026571307) (lf 126454307012636) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 9150666036628746534988) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764498567338) (lf 1130534361642156102) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812111379) (lf 1105974) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 14630469686) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070629994644) (lf 1130488177992351752) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056439) (lf 6125012663782550487052) (lf 2056439) (lf 2056439))) (node (node (lf 1677910025) (lf 128651921014838) (lf 1677910025) (lf 1677910025)) (node (lf 17181425840) (lf 963864884029079596) (lf 17181425840) (lf 17181425840)) (node (lf 1558297154224275482) (lf 134700240994326) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 10625473221738958618640) (lf 8412526029114077249560) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 1026937269984591926) (lf 1663051) (lf 1663051)) (node (lf 128108608643271) (lf 1130525563401519142) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7526974222789667537028) (lf 3473785) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 8855274910680699322396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540220432) (lf 9150639019429028773972) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211047) (lf 1103512765085892696) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801155093) (lf 15436177510) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 119860458373196) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130531058946473992) (lf 119311441649815) (lf 119311441649815)) (node (lf 991351) (lf 8560181039900245147660) (lf 991351) (lf 991351))) (node (node (lf 972861642219094152) (lf 981901276328181844) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 8043744281021662281772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001951) (lf 134700509429786) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 936856480001851424) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 9150503878454858579992) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 1080989262411497526) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1130514568956166192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 123154362793995) (lf 1302673) (lf 1302673)) (node (lf 96768634470564) (lf 8855491083462813499420) (lf 96768634470564) (lf 96768634470564)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 7969669054559328321544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 1116987274916986924) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1130507969470382092) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264484952) (lf 936830091722489876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87421711769747) (lf 1080981567373705302) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369543813) (lf 918833285130797108) (lf 15369543813) (lf 15369543813)) (node (lf 1004422578034032798) (lf 1130531060154433562) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375389) (lf 8191291208715307974694) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 8486529178191163850776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 8855464078357723643962) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 1130512371275055172) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957261) (lf 85771235541020) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 12080037940) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 8855491120846208843872) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 5534689831825006821388) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546408279848181766) (lf 1080962875676033076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1126004372998078618) (lf 128658162139236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 1130494775867523092) (lf 16711885015) (lf 16711885015)) (node (lf 210014640521278) (lf 8191327227616722354196) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 8043744285419708792884) (lf 15503777987) (lf 15503777987)) (node (lf 6913040483) (lf 138003205521440) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 6375596055) (lf 10200989720) (lf 6375596055) (lf 6375596055)) (node (lf 14564237449) (lf 9150639001836842729524) (lf 14564237449) (lf 14564237449)) (node (lf 9003056068993060733092) (lf 1130531060825522212) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 774704901438930972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 9150548947436481200212) (lf 14966989007) (lf 14966989007)) (node (lf 876645) (lf 1130522267282505802) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 15704342582) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1130493675550572552) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 981886982677020730) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 1053936877918666796) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 1130494776001740822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 747682203089240090) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 963853888912801816) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1026938369496236086) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805324288199) (lf 1130507971483648042) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 139275) (lf 3416479) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 9150539909450900865052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448525) (lf 8634058128869695373398) (lf 14027448525) (lf 14027448525)) (node (lf 7449960495) (lf 1130534363252768862) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190675) (lf 16107044871) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187605) (lf 136353133035596) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068487) (lf 1103464381473275916) (lf 135804653068487) (lf 135804653068487)) (node (lf 974951) (lf 6124994653782087483412) (lf 974951) (lf 974951))) (node (node (lf 118757524668552) (lf 1053958870097805396) (lf 118757524668552) (lf 118757524668552)) (node (lf 11953940565911115702276) (lf 8486484153190006341676) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6376087583) (lf 1130494776270176282) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 1044949469739221024) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 9150539907251877609496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 8486421110491804434490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755045) (lf 1130531061630828592) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 954846692946640920) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 11543167020) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8634103167064992415834) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 972852292208558088) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 954862086109429812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120606745) (lf 123159932829786) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882073) (lf 1130514566540247052) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 1071938082556870676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120407060603027) (lf 1053962166686400519) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1116991671687888948) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 137999849668640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 8560289140584953397286) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 8634112137980363456536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968260748) (lf 9150639005135377612858) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 1103503967650562116) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 8855491123045232099428) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 6124985642184786214924) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 711652314142883974) (lf 1116991671687872523) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (node (lf 123709622493337) (lf 1103489670777962516) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248952545) (lf 747680004065984534) (lf 17248952545) (lf 17248952545))) (node (node (lf 1279038238836817932) (lf 1080989263955099748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127008023109831) (lf 9150548929844295155764) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772459235) (lf 138004279394336) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 8560226107782356140102) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 8560289160376162697290) (lf 90117)) (node (lf 86321998758028) (lf 1080992560946429963) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277897) (lf 8412724202890844700724) (lf 13356277897) (lf 13356277897)) (node (lf 15504007331) (lf 1103478676735262756) (lf 15504007331) (lf 15504007331))) (node (node (lf 684626317392527492) (lf 3178857) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95668720124038) (lf 10469425180) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164155175485482) (lf 1103496271203270726) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940557) (lf 1080949679992307723) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 119855827861558) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 15101272217) (lf 1130517865612050452) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 1071939182068498454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3309887) (lf 1138823) (lf 1138823)) (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (node (lf 15638143113) (lf 1008918473160097846) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 8486313007608072929308) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 8855446078252865290324) (lf 14966972615) (lf 14966972615)) (node (lf 925741) (lf 1103500669920936016) (lf 925741) (lf 925741))) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130512367248523272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8560027917512914272268) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 1080966172666970123) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 8265060173910305767468) (lf 13624713411) (lf 13624713411)) (node (lf 1126021967331803290) (lf 1130514567211335702) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 8191210137324945391642) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1116976278525100056) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1053962166686400566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941383) (lf 1130522265135022122) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 3473791) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 8634058096983858167836) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 9150593984532266614870) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 5534689829625983565832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657349) (lf 16644137080) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152566751380) (lf 126458065109076) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 137998104789004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 8634103141776224976940) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 1130511268944838682) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 8781442903887011250214) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 8265123213309972791320) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 8265105217603160948794) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098150) (lf 1130517868430622782) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433759) (lf 1053925884748972056) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 119858310889516) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150639022727563657306) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 981883684142137396) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 136354072559706) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622509781) (lf 1103509461450686476) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056379) (lf 7969849205141493235732) (lf 2056379) (lf 2056379))) (node (node (lf 6862900449933387776138) (lf 1117012563684425818) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027664488512300269574) (lf 8633995059783214399540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141302345490649) (lf 138001863180320) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 8781541988576371720240) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 8781623070961850581072) (lf 155659)) (node (lf 2214846487) (lf 1117021359777448042) (lf 2214846487) (lf 2214846487)) (node (lf 15638143175) (lf 9150593965840568942644) (lf 15638143175) (lf 15638143175)) (node (lf 57731139264549) (lf 1130512369127571492) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 1035923583015338118) (lf 119857237147676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 8855473095452583051340) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 1103503967784779846) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 936845489248239752) (lf 11543863340) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11216124826914795126800) (lf 13690830902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109332) (lf 1103463281693196296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 125353386082358) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844126878) (lf 8855247897879028072492) (lf 105015844126878) (lf 105015844126878)) (node (lf 1794139) (lf 1103512760522489876) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 8191210135125922136086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 53328528793629) (lf 128653061865496) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044953874094915720) (lf 1117004865827602486) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082649251) (lf 918820090991263772) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 8634112170965712289876) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130531063778312272) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 15301959780) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 1103503963624030216) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 8560054939110678544396) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507017) (lf 1053954472319729740) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235342531) (lf 9150503889449974857772) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 1103509462121775126) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 1044931877552914464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 8486421091800106762264) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1117015860944044086) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870068535266394278) (lf 1130534359763107882) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 98965106622475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8855464061865049227292) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8855491115348650704982) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994799) (lf 675614713043927048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108257235077) (lf 1035922481624170540) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309031) (lf 119861129461846) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 1130496974353940492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136356019618006) (lf 8781343814799604269076) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 85232590831888008332066826) (lf 1035945571099918422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931077) (lf 8855491092258906521644) (lf 13758931077) (lf 13758931077)) (node (lf 1008928926708973726) (lf 1103500666297057306) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 1026919682631049378) (lf 8412724187497681911832) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 8855419042361449857082) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 1130531062570352702) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 810733703893778460) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 128654404042796) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9150612004428334268512) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 8781541966586139164680) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 1053941277911760948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 131956428636256) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 137998641659924) (lf 15101272279) (lf 15101272279)) (node (lf 7449862207) (lf 7674755343157132083220) (lf 7449862207) (lf 7449862207))) (node (node (lf 8043618172539877081226) (lf 1053965467436007520) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821735768159698950) (lf 8634031088580233429044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589668560) (lf 134704133701664) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 8191327250706466537534) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8781650096957661364312) (lf 548883)) (node (lf 4228112411) (lf 9150287705672744402968) (lf 4228112411) (lf 4228112411)) (node (lf 15638077637) (lf 8634112153373526245428) (lf 15638077637) (lf 15638077637)) (node (lf 128108474179749) (lf 1103503965503078436) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1400971) (lf 3162479) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 128653330300956) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 1126029114627145898) (lf 1103496271471706186) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1812127763) (lf 1138742) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 15033172022) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 134699301470216) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 131950724382774) (lf 48929945346057) (lf 48929945346057)) (node (lf 2097342) (lf 981879282806997036) (lf 2097342) (lf 2097342)) (node (lf 1558297154224209946) (lf 137998775877654) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 8191291199919214952470) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 8486313005409049673752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50033081294923) (lf 1053958868151468086) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608643239) (lf 1103509463195516966) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 8412670146501176623132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461298487312) (lf 9150666041026793046100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584210991) (lf 1130534362850115672) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 15704342535) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 125358016593996) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1130534357481406472) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 8781541968785162420236) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757524684948) (lf 1008922873824018516) (lf 118757524684948) (lf 118757524684948)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 137999044313114) (lf 6510338079) (lf 6510338079)) (node (lf 3293455) (lf 972885277557686304) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 8043735262827291246616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 1053968763756265526) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870067985174806694) (lf 1130517867491098672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 9150638988642703196188) (lf 96768634470540) (lf 96768634470540)) (node (lf 16174948497) (lf 8486511200076538052698) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913600174) (lf 8191029983444245594120) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136348821) (lf 98965106638900) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421721) (lf 128657222615126) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 1103489670241091596) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185305) (lf 972858889278324756) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102815008792731) (lf 1008926172627337306) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 1026919677798301748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8560226090190170095654) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 1026919682631049348) (lf 8634103130781108699160) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724033677) (lf 8634112156672061128762) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 1130514570298343492) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731785) (lf 954848891969896476) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 9150639026026098540640) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 5682263784414951669772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546408279781031942) (lf 1080962874132037643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 131956697071716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564384921) (lf 1130496974890811412) (lf 14564384921) (lf 14564384921)) (node (lf 17249018097) (lf 8781623037976501747732) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 8265105214304626065460) (lf 14430101703) (lf 14430101703)) (node (lf 7181475939) (lf 134705073340448) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 8560199086184591867974) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (node (lf 15637979273) (lf 9150666023434607001652) (lf 15637979273) (lf 15637979273)) (node (lf 1099004218327990436) (lf 1103512761596231716) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8043555121041219354652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 8855419056655101018196) (lf 16040730831) (lf 16040730831)) (node (lf 876621) (lf 1103503968053215306) (lf 876621) (lf 876621))) (node (node (lf 12013707411) (lf 14228217940) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 16107044918) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 1103473177297993736) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 7969687071156861091852) (lf 2056403) (lf 2056403))) (node (node (lf 1677893641) (lf 1035930177937129530) (lf 1677893641) (lf 1677893641)) (node (lf 4765294659) (lf 1080958476085542956) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 1130496975025029142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 855768595756744730) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 981868287690719256) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1035945568885194806) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288167) (lf 1130512369530224682) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 9150566962934502342742) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 1103512766159634536) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108257235091) (lf 16107233392) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1130485979237498892) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 7674521155976508391444) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1053958868151468043) (lf 1269787) (lf 1269787)) (node (lf 13758931139) (lf 8634058105779951190060) (lf 13758931139) (lf 13758931139)) (node (lf 105784551419033653416149022) (lf 1130496975293464602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 1071971067906097184) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 8043744270026546003992) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478226456714) (lf 8633995063081749282874) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528037642343) (lf 1130534360165761072) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 963853892201398296) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 102266124582956) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8855464095949909688410) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 999873890375434248) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822230220957885309074) (lf 954862086377865268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 171527438237720) (lf 125358956118106) (lf 171527438237720) (lf 171527438237720)) (node (lf 66526963769429) (lf 1103496267310956556) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 7969741118750436147220) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120409073885339) (lf 1053962166686400523) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172895966150788) (lf 8412553066105004310580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 138000118136864) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 8781650069469870669862) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188963496369373188) (lf 3514795) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 8855491081263790243864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 8634031101774372962380) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449960547) (lf 1130525565414785092) (lf 7449960547) (lf 7449960547))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 9150639028225121796196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731607728) (lf 6272559594774731063308) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7895918115861830975622) (lf 1116991672963498036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 1103490770289606676) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 891795194289324054) (lf 2105585) (lf 2105585))) (node (node (lf 86322065875085) (lf 1080989262411497483) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 8412697181293080428596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 138004682096672) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 8781587036667273412678) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 8781650089261079969866) (lf 155653)) (node (lf 10537304204) (lf 1080992562758418538) (lf 10537304204) (lf 10537304204)) (node (lf 14564335815) (lf 8486511179185817124916) (lf 14564335815) (lf 14564335815)) (node (lf 15772442819) (lf 1130500274499485732) (lf 15772442819) (lf 15772442819))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8634103159368411021388) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 1130517868967493702) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 131953475846196) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 9150666053121420951658) (lf 117112149942421) (lf 117112149942421)) (node (lf 1666396739890462770) (lf 7453151215494289850380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619768341) (lf 119856096297014) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 8043591158634331406380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930329) (lf 1130522263658627092) (lf 136904298930329) (lf 136904298930329)) (node (lf 3219847) (lf 7969741119849947774998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766020804) (lf 1035940071326974006) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029942616103) (lf 1130511269750145062) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 8633886960198017777692) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 8634103163766457532500) (lf 16040714439) (lf 16040714439)) (node (lf 827469) (lf 1103503968455868496) (lf 827469) (lf 827469))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1130514566271811592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 8560036924712169029644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893705) (lf 1116994971498381370) (lf 5972893705) (lf 5972893705)) (node (lf 14161584323) (lf 8412634126500250615852) (lf 14161584323) (lf 14161584323)) (node (lf 1126020317460381850) (lf 1130517865746268182) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 8781505947684724785178) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 8412553050711841521688) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 1026943867054456886) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 1130525563669954602) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 8855419025868775440412) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 8634103164865969160278) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058063) (lf 666607513789169672) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339658901) (lf 810742499986800684) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 128657088397396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1130493675819008012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 8855464070661142249516) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 1130512368456482842) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 8191210143922015158310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 8412697165899917639704) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448843) (lf 8265123232001670463546) (lf 5436448843) (lf 5436448843)) (node (lf 132506789404901) (lf 1130522266477199422) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 1116976279532273688) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 9150666044325327929434) (lf 14430150867) (lf 14430150867)) (node (lf 7584161873) (lf 8781397851398063046664) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650343447) (lf 1008905281637974068) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629402) (lf 125359358771296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384981) (lf 1130534357749841932) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 7453367392674450538516) (lf 2105595) (lf 2105595))) (node (node (lf 8043492070650799079562) (lf 1026943869403299936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736546106338197510) (lf 8855355988668131672116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153045214564909264) (lf 134703462531104) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260709) (lf 7969930285327948841008) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 8560289163674697580624) (lf 286731)) (node (lf 4228128799) (lf 85772107743256) (lf 4228128799) (lf 4228128799)) (node (lf 14564253833) (lf 8634103146174271488052) (lf 14564253833) (lf 14564253833)) (node (lf 57731139018789) (lf 1130514568150859812) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8855491109851092566092) (lf 7449731147) (lf 7449731147)) (node (lf 1126030764498763978) (lf 1130525565549002822) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497424) (lf 14227767350) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9002984002601856041108) (lf 1103464381204840456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007251) (lf 8559955859918876213260) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 125353654517814) (lf 2214797335) (lf 2214797335)) (node (lf 17248542897) (lf 918828887084285996) (lf 17248542897) (lf 17248542897)) (node (lf 52232909840411) (lf 1130534358286712852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8560145016600784257046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 131951596797976) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766020744) (lf 963886874261880886) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 108203214782563847118798918) (lf 1130517866820010022) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 8043618171436002656284) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 8855473099850629562452) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 1130534362313244752) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1130525561388253192) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 8560081960708442816524) (lf 2007221) (lf 2007221))) (node (node (lf 119307280490633) (lf 1117004867103031372) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161633475) (lf 8634031084182186917932) (lf 14161633475) (lf 14161633475)) (node (lf 6510338139) (lf 1130531059885998102) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 1071953475719790624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 8633995044390051610648) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1035953265466703926) (lf 129207314784459) (lf 129207314784459)) (node (lf 8781695141208057757862) (lf 1130507971886301232) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 116557292929035) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8634112140179386712092) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 9150639020528540401750) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 6124994647185017716744) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136316053) (lf 1053936880133685292) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 123159664394326) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 747678904554356756) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 1053959969609433174) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369674949) (lf 9150638997438796218412) (lf 15369674949) (lf 15369674949)) (node (lf 1008928926708908190) (lf 1130525562596212762) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 8560199068592405823526) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 8486511163792654336024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 8634085135074296856634) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 1130534361105285182) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957193) (lf 810733704162213916) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 131952938975276) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 8634112177562782056544) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 8191291192222633558024) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 1053941275965161483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 1103472078591655956) (lf 136904298930391) (lf 136904298930391)) (node (lf 210014640652382) (lf 8560199058696801173524) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1286173) (lf 1080987064931844192) (lf 1286173) (lf 1286173)) (node (lf 13893165251) (lf 8855392017465150701620) (lf 13893165251) (lf 13893165251)) (node (lf 140752589619408) (lf 138002668584992) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227943) (lf 8781650082664010203198) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 8781695132953935151192) (lf 548899)) (node (lf 6375596059) (lf 94568200896536) (lf 6375596059) (lf 6375596059)) (node (lf 14027366537) (lf 8855473082258443518004) (lf 14027366537) (lf 14027366537)) (node (lf 1099005867797004484) (lf 1130525563267301412) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 8634040113371674230868) (lf 14027448523) (lf 14027448523)) (node (lf 9224444022773874507946) (lf 1130517869235929162) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3422740499) (lf 12483387450) (lf 3422740499) (lf 3422740499)) (node (lf 16174686383) (lf 15301640246) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 137997836353544) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 136348502523958) (lf 5972893719) (lf 5972893719)) (node (lf 17181425840) (lf 1008900880973873196) (lf 17181425840) (lf 17181425840)) (node (lf 1558295504352788506) (lf 1103472078725873686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 8560289131788860375062) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 10625756950164884619280) (lf 9150395792063801491480) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 50032947060803) (lf 1117009263874179126) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777095) (lf 1130534359494672422) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 8486457122796149047324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396716473473078771728) (lf 8412697199984778100822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960551) (lf 1103509466953613406) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980732527781374738436) (lf 15704580202) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 128656551526476) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 1103463281961631756) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 8781695091172493295628) (lf 8121147479) (lf 8121147479))) (node (node (lf 972861642219094152) (lf 1008922871206674443) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087639) (lf 1103472078994309146) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 999906875724562464) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8412670144302153367576) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 1117019159478976566) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 1130522265537675312) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 810731504870522904) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 9150666010240467468316) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353681) (lf 8634085152666482901082) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317645164718) (lf 8559964864919107715080) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283269) (lf 98965375074356) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 131955757547606) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 1103490769752735756) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360920) (lf 999880487445200916) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194837147) (lf 1035947770123173978) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 1053941275965177908) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 134701180551200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 8781587019075087368230) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8855464059666025971736) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 8855473085556978401338) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712081641) (lf 1103496271069052996) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288473609) (lf 954848888546885643) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 112162266251316) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804368) (lf 666609712812425228) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118207768879251) (lf 1116991671687872519) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126002723126591642) (lf 136354743648356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043033) (lf 1103486372243030036) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018081) (lf 8781650059574266019860) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 1053967666190827620) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503843527) (lf 8412679166894570913844) (lf 15503843527) (lf 15503843527)) (node (lf 7181492323) (lf 138003608223776) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 8781560015069509140550) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 10671579287) (lf 112160387203096) (lf 10671579287) (lf 10671579287)) (node (lf 15638143185) (lf 1053944574500094006) (lf 15638143185) (lf 15638143185)) (node (lf 1099005867796758692) (lf 1130534359360454692) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8633850931400998748188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 9150566961834990714964) (lf 13893198023) (lf 13893198023)) (node (lf 876589) (lf 1130525565817438282) (lf 876589) (lf 876589))) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 16643981366) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1130494775062216712) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8781343810401557757964) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 1053944576446644282) (lf 5972893717) (lf 5972893717)) (node (lf 5033730115) (lf 7822338316140471222316) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 1130500273559961622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 891797393312579610) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 1008889885857595416) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1117010363385823286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 1130514568553513002) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8634040082585348653084) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 8412724221582542372950) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 1130534363923857512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 16107044875) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 119860995244116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 1103466580496564236) (lf 135804653068439) (lf 135804653068439)) (node (lf 974903) (lf 7969669061156398088212) (lf 974903) (lf 974903))) (node (node (lf 50029859676187) (lf 1053958870366240852) (lf 50029859676187) (lf 50029859676187)) (node (lf 14295802051) (lf 8855419034664868462636) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195735) (lf 1130500273828397082) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 1071984262045827104) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 8265105198911463276568) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058123378647646346) (lf 9150503897146556252218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642341) (lf 1130511271360757822) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 981868290710913048) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 112161729380396) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8634112174264247173210) (lf 6107603027) (lf 6107603027)) (node (lf 7584210993) (lf 1044909887320227848) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 963869285364187188) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 171531867439128) (lf 126458467762266) (lf 171531867439128) (lf 171531867439128)) (node (lf 53332287332377) (lf 1130517865075179532) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410180968664) (lf 8560036929110215540756) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120407194820755) (lf 1053962168901124186) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 8633913994989921583156) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 138000520839200) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 8781695105466144456742) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496839159814) (lf 3539297) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 9150638986443679940632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362968211596) (lf 9150539935839179931724) (lf 114362968211596) (lf 114362968211596)) (node (lf 7449960491) (lf 1103509465208782916) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219409) (lf 1053928083772227612) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 9150666049822886068324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153054011328954544) (lf 6493920523659648335884) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 963853893275631750) (lf 112159514787894) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 131957099724906) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 1130512368053829652) (lf 14564368537) (lf 14564368537)) (node (lf 2105569) (lf 972859988789952534) (lf 2105569) (lf 2105569))) (node (node (lf 86321998758028) (lf 1117018061242564708) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027382981) (lf 8634058110177997701172) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 8560289158177139441734) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 8781695125257353756746) (lf 286725)) (node (lf 1302559) (lf 1117021359509012586) (lf 1302559) (lf 1302559)) (node (lf 15638077639) (lf 8634085131775761973300) (lf 15638077639) (lf 15638077639)) (node (lf 15772442787) (lf 1130507971080994852) (lf 15772442787) (lf 15772442787))) (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 126455045701766) (lf 112160655638556) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 1103500669249847366) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 136351522422836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307415701) (lf 1103458883646619656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 123154362794038) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 8412526040109193527340) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 1103503964429336596) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (node (lf 972891882010476680) (lf 1053954470104891446) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 8855247889082935050268) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 8855464092651374805076) (lf 16040845519) (lf 16040845519)) (node (lf 827437) (lf 1130525566220091472) (lf 827437) (lf 827437))) (node (node (lf 14161240211) (lf 15033524320) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1130517864806744072) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040053) (lf 8781397853597086302220) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 981896878281670732) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 8633995055385167888428) (lf 15235326147) (lf 15235326147)) (node (lf 9224371956382669815962) (lf 1130522263792844822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1044926379994693664) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 7896125281440327368728) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 1053965465221333046) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143297191) (lf 1103509463463952426) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 85770966892555) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 8634085118581622439964) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 8855464093750886432854) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058031) (lf 7674512142180183867400) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 918828891312324652) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566636692) (lf 131955623329876) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 1103473177566429196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7969687075554907602964) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 1008923973335646294) (lf 50031738707987) (lf 50031738707987)) (node (lf 14295867589) (lf 9150611975841031946284) (lf 14295867589) (lf 14295867589)) (node (lf 1008928926708973774) (lf 1130514567479771162) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 8560145025396877279270) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 8486484142194890063896) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 8486484160886587736122) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 1130525565012131902) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8634103170363527299168) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 7969849198544423469064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 1026919680147488820) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814563866) (lf 126458870415456) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136903762043093) (lf 1130485979774369812) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105589) (lf 7674728321559367811092) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539944263818) (lf 1053965467167572064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12027736550504384708614) (lf 8412670159695316156468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709958062288) (lf 138001997414432) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309861) (lf 8560262124484747264048) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 8781695128555888640080) (lf 548875)) (node (lf 6375612447) (lf 8412417942723020161048) (lf 6375612447) (lf 6375612447)) (node (lf 15637995657) (lf 8855464075059188760628) (lf 15637995657) (lf 15637995657)) (node (lf 6778560549) (lf 1103496268921569316) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155211) (lf 3506539) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 125354795368476) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 9150639015030982262860) (lf 6375989319) (lf 6375989319)) (node (lf 1126030764498763946) (lf 1103509465343000646) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1543675923) (lf 12080734260) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660481040) (lf 14362001462) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1098995421161226388) (lf 1130485978969063432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233367) (lf 126452897726518) (lf 48930482233367) (lf 48930482233367)) (node (lf 1556656) (lf 954857684640120876) (lf 1556656) (lf 1556656)) (node (lf 1558297154224275530) (lf 1130488178931875862) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 8781505945485701529622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 53328528777233) (lf 136349643374616) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044953874766004360) (lf 1008922871206674486) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 108203214782563847118798886) (lf 1130522264866586662) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 8633913981795782049820) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396644407632502292496) (lf 8855491114249139077204) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584211051) (lf 1103503968992739416) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 15435874315) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 116561923440716) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1103509461182251016) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 7969849200743446724620) (lf 2023543) (lf 2023543))) (node (node (lf 84122707067016) (lf 963886877550231636) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235375299) (lf 8855392013067104190508) (lf 15235375299) (lf 15235375299)) (node (lf 6510338135) (lf 1130534358420930582) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 972881979022753824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 8855355973274968883224) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1053967664244621366) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076843046387410583718) (lf 1130512369932877872) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 117656804573195) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8855473069064303984668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079633) (lf 9150666042126304673878) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 7674521149379438624776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 1080958477897957420) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 125358687682646) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 1103486371706159116) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 891794094777696276) (lf 8121032793) (lf 8121032793))) (node (node (lf 85232590957989897410068490) (lf 1053959967663112203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295801989) (lf 9150666019036560490540) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926440472734) (lf 1103509462390210586) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326235) (lf 8781559997477323096102) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 1026919682161262724) (lf 9150593950447406153752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082829) (lf 8634103149472806371386) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 1103490773510832196) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 85770967105564) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 8855473106447699329120) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314385) (lf 8560289124092278980616) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546404981246148614) (lf 1080962874132037639) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 126459138850916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622509721) (lf 1103473178103300116) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 8191291198819703324692) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888236565) (lf 1080987065200279648) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430036163) (lf 9150539922645040398388) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 134704670638112) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8191291225207982391364) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8781695136252470034526) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (node (lf 15638143173) (lf 8855491096656953032756) (lf 15638143173) (lf 15638143173)) (node (lf 1099005867797004452) (lf 1103509463061299236) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 136349911810076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 8855401042256591503444) (lf 14027448519) (lf 14027448519)) (node (lf 925803) (lf 1103500669518282826) (lf 925803) (lf 925803))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 15435874358) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1103472077786349576) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 918836587893719098) (lf 18143619751945) (lf 18143619751945)) (node (lf 2097328) (lf 1026915279751790636) (lf 2097328) (lf 2097328)) (node (lf 122610245066955) (lf 1130493676490096662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8781695096670051434518) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164750401552) (lf 954846689523843096) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 58829979623499) (lf 981902372551442486) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777063) (lf 1130500274902138922) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 8634031075386093895708) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716473473078755344) (lf 8486484176279750525014) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7449960527) (lf 1130531064717836382) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 15704612970) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1130484879725854732) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 675621310113693716) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757524684936) (lf 1035944471588290644) (lf 118757524684936) (lf 118757524684936)) (node (lf 11953940561512599404548) (lf 8412697176895033917484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6376087631) (lf 1130493676758532122) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 1044943972181000224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 8486457120597125791768) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 1080992560946430006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454243941) (lf 1130525564072607792) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 83571943850008) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 98967589650476) (lf 96768634421388) (lf 96768634421388)) (node (lf 8855446076609906966672) (lf 9150593986731289870426) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1076488969238724782) (lf 747672307484590088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6641530511650192507012) (lf 918833289090400308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623129) (lf 136353804124246) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348761) (lf 1130512367516958732) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284712) (lf 1044916484389994516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 102814874558611) (lf 1035947770391609434) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311429) (lf 1080962874132054068) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 137999715434528) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 8191327237512327004198) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 9150611964845915668504) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 8855491099955487916090) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621465828) (lf 1130517868833275972) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 8634112179761805312100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804336) (lf 6051198665889813790732) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 118208171548823) (lf 1116991672695062580) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227823600260169882) (lf 128658296356966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1130507970007253012) (lf 15101272277) (lf 15101272277)) (node (lf 2105593) (lf 8781695095570539806740) (lf 2105593) (lf 2105593))) (node (node (lf 1279039888305635348) (lf 1053967664244621323) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15503909063) (lf 8855401024664405458996) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 134705744511008) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 8191291226307494019142) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (node (lf 14564335753) (lf 954875276826345526) (lf 14564335753) (lf 14564335753)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 7896017197248293535772) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 8486511196778003169364) (lf 14966972619) (lf 14966972619)) (node (lf 925797) (lf 1130531063375659082) (lf 925797) (lf 925797))) (node (node (lf 10403111059) (lf 14362435670) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 117660227125306) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426780905495) (lf 1130496974085505032) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 747674506507845644) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 1053944574500093963) (lf 2214797321) (lf 2214797321)) (node (lf 5033746499) (lf 7896125292435443646508) (lf 5033746499) (lf 5033746499)) (node (lf 1126021967331868874) (lf 1130507970141470742) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 972862187813208090) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1026904284635512856) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1026940568519524406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 1130517867088445482) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8855401011470265925660) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 8634085150467459645526) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090855) (lf 5460866824533992112136) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670547) (lf 16107266160) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1130488178260787212) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 8559964871516177481748) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 1080980467862077524) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369543875) (lf 8634085127377715462188) (lf 15369543875) (lf 15369543875)) (node (lf 123710025195679) (lf 1130507970409906202) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 8560054952304818077732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436579) (lf 8412679151501408124952) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478159274122) (lf 8634031091878768312378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551800420) (lf 1130512370872401982) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 1008889888475185176) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 8855473103149164445786) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913489) (lf 1071931485487104008) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 963869285632622644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 1103503963892465676) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056427) (lf 8560054943508725055508) (lf 2056427) (lf 2056427))) (node (node (lf 120409073901723) (lf 1080983764853276683) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687883331) (lf 8855274923874838855732) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401457315872) (lf 138001460477984) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293473) (lf 8560081977201117233194) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 94568469331996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 8265123241897275113548) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1130534361507938372) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940489) (lf 1053928081825431563) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 8855491124144743727206) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947))) (node (node (lf 963857191877664902) (lf 116557292929078) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341791) (lf 136355146301546) (lf 4228341791) (lf 4228341791)) (node (lf 136903762026649) (lf 1130514567077117972) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162371) (lf 999881586956828694) (lf 3162371) (lf 3162371))) (node (node (lf 10537353364) (lf 1080990363466727526) (lf 10537353364) (lf 10537353364)) (node (lf 14564253893) (lf 8855419039062914973748) (lf 14564253893) (lf 14564253893)) (node (lf 15772475619) (lf 1130494776941264932) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p43355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449e3408b5ea24b1a046d1511b8112022c6dd480f86b605ac4079109916a1ee2883c0652211438e032803f01e6062c869c0750f97032c86987948683225c3e5428f8ec61d7c1478341011e441c75e82fd21c60b4412482b8a1c73af417e806f0682023c14787630ec21d7c1648e4b07160394113821f05063ae46e9803508be3a842c6867f16bd436611e808b08e611bc73f8ea100920e7400b4ebda1c638d43b190d91cb60bcc75e838b051e0d041648e4b05c6022c033822704463ae46d790cd01961ebc3c487ed069e437275ece3521b2396c88387191bf6387438480f301f634cc75690e9044636bc20a8e7f0c3610841a78b150c1a3af286cd1071c6a0d04047828f05761d8c3af830305a20be415c8031220a374c044911b21b203e46fd511b8ec60be43af8341011e0ae4013911b08fe433407482271d71436616e806721b143e687c87e8a24308440b55113916a1fa2883c341051e0b3488c50e180d6020a1a0c34101ae44921a0cd65051e447c6fd80ef05e6021c1a08e4b05aa444c89280dd044e088c10f8eb91b5e374c0f890e10306062c0c29120a1c3019486690e1220e032c17182831c69449614790e9223d448e3b1838aa2433634699805920d5444e147834105aa392c6b2911f1bf603bc87082f3010e446c00f8027006209048828e351ba6019c17181f1222644440c18083033e34ca889cd65051e37ec01891051ba607c41a08e4b05aa090471a82e300ce00d407790e1010e1d843af80e5044e088c22f8eb91b5e3a8486681130b1a444a3c2c8b70f8d0d06147911f05e61d8c3af82c70572007c01891051c3a0a3c15d871d0e120d046b280451bf603bc87080871ba608040f8809b15021e8c19d87851b1a1f640ab81830461447e3b1875f05a60b5c04982f9223b090c15c511b851e0c5c88cc765072d410623087610ebe41a4238846f1d2239fc756806909060e6c88a8eb9093e17342e885d30a26410288bc8b5105944562418069042a032c3d587af0f021e244218831095e16ac1f15113839643ae065883f8f8e0a4645b87ac851f43ac1398e4b011637ec87090ef01a2035c1138223043e3ae46d78dd3219a06348688113051e03bc07980fb1aca34cc756804b0166118423784731d4239fc2c6839d039610f43e58897107d0a3e089806501161d8c3b0875f220e032c1478291039231a43e285ad0f021f5c11951078226019488350bf809a42fc04150f3a1e61eca85fc765217d4446074847f0462443e06590d30fad44363b18761221702440f350d1a1a207c40478d64a213044c06591078f561eb43d787810f0a1e243eb87c70f7a08cc0e585ab02d9441610f90b6a2071e243cc807ca2031efc87fc8970fdd43f60b5807521f71ee487cc8b50f2909ce3b1875f012609ca87bc46f08b5415604a9054a1eb1f0411f90f384f243c63c687f0a1d71d843af871b0e222b8c87590ef044e087c75c8dd30b6a16345708ea120d2152a444c8bf11722222877c7630eca43b68738396a1d71d941cb822321d31d8c873c2f3071543963f880cb0f1a1eca86dc7630ec2436a139c2f9056909ae135801f04e5438e6fd90e1840e1d8c3b082090416374c6d790df8122436a86ec23f04f1436e08f81eaa1b30c1c86bc0cb21ab1ffc869c8b50f5543460f681ef03e236346b290cf80a602ba866c7610ebe123c24590cb9d2241a475050c98ec6037406f838aa18f1d8c862c0d101a60e2a861c06f05fa43061208282a17f04141cb50bd8e621dbc85dd0270ea142e638d8709079a142285bc7630ec242d604881eaa1671cac1e38508a1631cac2b38758a15f092c12687248f231e4445950ad845a177a855c0a508f942a63988770901722e440550a7a13e177a852d057006d428e02a826ca1431cf43b8509f90a222e443a509d8e5613942b481470a15426e25586f4a1331d1c2b890978eee425639387589147228c38250938fa6214e4578852a123219c43d881aa11f213c42fc8bd10bd423642f88bd1151422e4278857917a215a844c76306e20dcc19982b2901b22bc4065087863a0c540745085814a0802841c7430aae42060b38522a0ff1c643858768a0fb0be4158507b85ee0aca83cc3d308e941de2268474a0eb1d442ee9073915a22bc43b5071848a090c1ba506f86e20dd4049824305f20aca836c53b0a6604a2835c06b020a020a19fc33f0236055a2a4c3a90a9141a604a849d0752117a833c72d06811d763ba875ca0cb0c24831c7e9116a1ffa1bac76306e94186419905f912e1efa82ec6310c721c9282dc32d0681416606d80e1006d415e12282470e49415624f845ea0a71d1c2e350518dea1bf417a904f894e03a2826c7130e3e1512825c7770eb941263a2875aa08f1204259486b916a21aa822c11702b1410e2c0875ca0830f8c257903f905a40f645a8842a0770bd436a4549812a127422b45438a921c542a150399a4a163469645cb812a0e8c81c45c78b9603942e3503988da125422b503789de13c4391870d068240d6133825f006d149e29a8527036540ce17d82b4a0630924158502f8e361c343b4502d886e1652815c647203540a625f84d101d1409e4549025917a22ea660d0251946154466050258aaa156c64b502389d213ac01b501fa03e408634e8b7ca03f2bb480ec2631609406e12482f7051540662d584e30b1d) (q (ReplayFast.packedGroup 6 0x492632386d6a48f1a0474e52458fb208c2921c063008201da8d0c7610ebe4682920c2ed1c9548fe90387650db21bdc3238e3b1c9e397c17280f5061948f607280d700c61d843af8e0d20d2117c70583990a3a0f8a91dc34d1c7148e61a68e6ca46f187c14252358bb212d2919c0e501c61d7c31b86d6a463038c06b875f0ec6437413c915f1bb543f6031914310de1fc413c8011000e43f2917d15f1c89450e031879d0f82450a916c493219944ce899827e9bf337e43758dfaa45737a48348de69043225c41052298de60c7a913d2151a7548963b0875f0916123c6d190691b41488e72683511b3948863b182f323b1447689b87c88523005c06582910f051ff643787fc9c0b1d7c3b18e051c6e024c88e521f85ea1b5a90cd2191ba5480e1219202a43b20c41f1521b80da0894296817aa4330d84725482b914e20aa90bc24305a520de4128836a42b023c3af876305920ad2909c6eb0da5484643787cca41f45fc065520d848609a2905c7ad019520fe065883f039140f606584b5207a1eaa904c2f50de9481e049913ca40b0efc81a52038ebe1d8c04982c7056d37c68d582309b4f37c46d3520186c207228ffc06301da026c03b91fda3521e928fdc11302d547e61b08296a3ef138c2d58590a3eb01bc49a51f385de0ae289ec75f0ec644f240ac8b9102947c603180f3041608c40b591efa26e1f6a8f6c7bf112e20cc1f451eb914e47a641883e4a313023c08082cd23111e3e3c7884ca27b092417b82b8a20b1ff400b878b90de1e2a860cda90ed636ba85fc2f1050537c66f88d930342343a6f8c193031e34526d3cda71be2062c6944d6b81a2037489e4d69873e0f8a5a9c6ed0da51e463c88854926b0bc486048ad917e218645c8860901f22bc45647598f66032a384cdbf21b6367a0f3c76503ce0cae1bc839283cf1d7c3b18b29126e1c243b0871d23ca0cac6d990db238a087c88281e71b2635ac00e8205101e1d641a188bf160622e4192881506c9203e3af8935145646e40c38d14865747943af832b1456203c877432b865647943af8935030606640cf8b5321b635a485f8d1096a7363c8e28d669267217443d88c490a322e4428480f8ec21d7c5af8765043e089c5a98dcc8657082c3af818d14561d6445f88b9102a1d7c3b18b291266474c1b2832b064a203a3acc7610ebe2d7c3b2875916fe42a42d48b538b5a16d45b48b5323cf15bc2f447598ebe1c2438887650eb215d42c28b5323ba2da28f2c7650725478e22f8e60a3c30ae471c51df853a1fe43fb88a7116e1fb4400915d0c3e0c3436c86cca3bb1cec2d78770a3b739842468e6ca3b3087c1c551d7808201e28eac7650721436e10e90da83d302443b08763007600f46a88d77023207ec0f451d3864e0dec1b251d1917a22ec85451cf9b761a046e35039a07234422dcc1c50b7237328e6c49b01d1472e25385cca3930e7c00b51a1891e122c8d051c781fe45ea8e2c1192209470e06880d7219d47068e091c31a6e07bc69f51c383ea07c46b451c19ad636cc0f98d42a37f19ac37e512f840e376c104820b1b76436c6cd46bba25e019c3d887ef01961aec14051bd81960a443fb51bb916a1fd28dcc0ff010546de2f085468f131d843af8e3d20d238ea3c0c06705c2032c3d787890fda1eac3c087ff22ba1ac418651b58ec21d7c22d919908c200ec04e51b3847e18ac14051b1914e1fb28d7cd9b1ae6347c8d6c18702d546ae3ed91a9914e1e628aac7610ebe34948348d22810b1d8c3af80850112022c6dc8e1f043e45528ced19d00ca1d840b68513046a174c2e385af1c61469e3408e2aa34b062c11851a38ec21d7c2468491234338ac8348e28a33f0194065913502e5467608681132339204e45e8812a33b44146dc519b81ca0e2a8ccc7610ebe0254834845b1aae11bc742513f8fee44fc18451978ebe315c3588c52a32b38ac3158e80a283450404f5193916e1e8a8c8c7ff0619463e3b0875f1b72371c31590691b8946363d587f50196071414e47938f2622ec3b8518b9d0a4544753518980aa02ba8c3c08b00ce08fc8ae82990fd6461645b87f6a26744cc3f6518380ce45728a8c4a322a1460610481f1019602748bfc7ab116a1e828bec057016545ee047804b015d45e63b1875f0d5e31ca8bbc7630ec2337c63a81c3159d45d601d912900f209ec3ca80150f0220b41f250f7892a43da8b9c48d09223a023c6d17322ba1fc4894878d1a4a20d48ad51738ec61d843af8db91c561a041cf8c7319ba0f940e29171906e1e3e065878f0f6944a63f487f10f021e343ca8835225145be3c4916d8f5e032a8b5c0cb0f561ebc3c087890f2a20c4894d12900f145a61cd916781960f943d79165914e20c28b1c2cb056945863f8886f1069457e11c82b8a2bb08fc13d515b873e0f9287bc08f0ec21d7c87b5159873e14741f551518ec245428abc62b07c9455685b82f922a700c415c51518a7617428a7c7610ebe12342488e5120d2393a8a6c681073e163422150db8122436a8a5c19121a545268348e8ca28f043408991051b7545166e290691b8d450e03a800502d50c2e18580caa2831e8c89fc8b7100144f60268082a277025489cc49501d144c689880caa26f229c3de51358f7a44ce45387aea2631ec4897d05f02d544b628e8cb886171ecc185912b8f1a201a894c00907c9) (ReplayFast.packedGroup 6 0x446c6dd91cf01961a04834845f0f5e463c8f58dc4a4ef493410380e300c6485469f8087007649d606592718f5622d43ca8078a4a743fc11192530ed6377a929c493244e081c0318089019649c43d588b50f4243fc111876b0112038c06b875f0ec638e415a92150576494c6a852738ed638e2938c493244e081c031808901961ebc45388310f5a22dc41d87f70f5622d43d090ff0446039406b87610ebe49c4834845b08be11841cc9273074612ac87b927524f249dc6ab81f1236949e60448e251a9201040f8809ca4ef018c8ab527580c649d2939c0d701ca1d843af90ff0446124c10380630112032c3d688b70fee20ec938845f073241a43d788a7106249cc93acdd922ae379a939d0ff0ebe035c3b080e50446124c10380630112032c3d688b70fee20ec938845b08c21eac45a88430ed6398c2ec84aea4e30224249876b1c464784730858d24d31a0493452258ec21d7c3b192251bbd48c63408c68a44f43fc11187a7249a038c3b0875f0ec603cc07a80ed01ee36cc6ef8df51bf637746a18ded242a43dc6ed92259bd20d84340858d18d143fe3d38085249a081c07180d700c61d7c3b18d8f1b3236a404490ff244a48c46cd82b9006a49c46d782eb24e6439407a80ed244e3672939c0e501ba1c4438d861f0c5618946d08dad07f6102c2a25271810a49346c787a71b52035c07287610ebe1d8c07192311b360ae401a845f1b4616346cc922521fe022410380630eca1b5c369861f24e2439416e8d9d0dda364c6d285eb0bb22d62872d0e504f548c604287a71b5248946cc90ff249a363c044820701ca038c031875f05c648c46d786d70da6187c13d87f110de1ecc065927181ea03dc6ce86ed1b4948c60428d9905c61e9c6d4922521fe49346c78089040e018c9188da30b1a1a046c980f301961eb445b87f7107649a614c86a9088148c687f80e501ae018c3b0875f20d2117c6d083990c560f9441a921390de1fc413d51eb873247aa3d4c0e501c61d7c90947a7810a08946cc90ff249a363c04482271b3e0ba46c980f3040e039407180630ec21d7c3d4827b0c3e48c436b8d9d1b5e18ac6d090691b46123406587ab0f5a22d445b87a10fee1e9c6cd83610d020a72918c76506060e5287fc0e301ae1d7c3b18239047e0ae46cd47a9844e1d941ca8225010a364c079924d1b1e02246cc82271b3e0ba410380630fe221bc3d980cb0fda229c3fc87a901ca038c3b087190e221d7c3d38d9b047e0d8414e86b71b5e1b5c36986eb0dda193c6d290690902368a3d3d24d044a363c0448d9301e6038c06b875f0ec60ad490a82bb24a634ea042c20701c6018c04287a721fe0ba41a8926924e203b493592311a861fb490a88a71bb6207c933527186a20ba4103926f832243f2936c7610ebe1234248922aa4d70de48ea5269a49a36ca87fd0ff010a377a932c6811c71494616e80e501c61d7c36b86d30c3e1b6413d919da0c60c3287fc0e3010a22e46fa87a701ca1d7c87f82dd05c60bac6ee8ddb1bf609cc18c86d2a1ff49346d9834f21fd450e15c8dda9173089c6ef48a19172228438250ff80c6044c87f8de9091602240b1820700e648c43f8886f0f661f0406591fb02e603dc6d3851d1bda10146f350ff840e039407180d70ec21d7c3b1906908be379c01a851d057205cc6ed87bf05c643fc86e4e05847e0d846b8c2bb052d1e9e6ec8085a49a081c07280e301ae018c3b0875f0ec603cc0c587a7044e35c46dc8e31234244647028e35010a387c15c9215006a3524100845f03e238ac2c68a8a810b021417380cb0f561ebc45a88a70fae1ef48ce4e059c62039407180d70eca1d7c3b186d306321bb415a8e2d0bd6387c2ec8ae516460a4c5b44d71869e062c079924d040e496470291431b7a36dc9018d711b7538161039259031603cc0318089022647ec8f887b90f7e07c445a88970f2a1ec43f7925b24a2381292dc06324ad49460c580f3040e49446a292031a9635c617190fc8f4f062c079924d040e018c92d87a724b235c46df8e4d022647ec8f887b903da07c445a8d510f2a01dc8c4803f1c0d35c6103925b0f4e062c07982e921f91e9e92d8163249a08a40c580f3040e038c0318db91c46044c8fd87a723e21ef46a481ed03de229c6b8881f2386499470f82e524cf0d841c2525b869e496a932c2bb00c648541658e211bfe0b7c01f830700ea498e8d488028f4f49346dc8089031603cc10380e301ae018c3af876303e208c493087dd06c2225c70f87a7056a0aec01d809aa4c3044c04487d9039139763e5807c8eff49346df81130112058c114818b01e6081c07280d700c61d843b2875f00ee1e5445a877f0f72005c0b683990a26117c2e38e610bda0e741cf8e5d07fe397a8f0c0e301ae1d7c3b18239047e47823ecc7610f921f1c45388b70f7a1f640b6925f8466497628985d30b8d496e1a68e22a4af00fc03a52538076494a8a1c18b01e6493410380e501c6018c3af823b21fa450c175886f1ba61fc492b5259831603cc16e90fca4af09f492ac61f0dad494e0f8809aa29f392c9018e1c9c0b081c07280e30ebe381411f82e301960a048a7861f0dae396a928c18b01e6081c07280e300c61d7c87e807505ba0b8c1758007007e381413e92150c3e1b5c725524f80c601da926c21f23c9492e07280e30ebe12242468e8d1d72))) (q (ReplayFast.packedGroup 6 0x18c248848f090645146e98e4b051e3ae475690f71cda08946b283611bf636bc0f89233831649823bfc3dd2232021407280e301ae01cc3b0875f0da648cc376877f0912120c74a922b88be0e8c214477f8efe03943af80e30dae187c9268085240e035c031876124564a041f28399073e117c6f45281a236081c41888a70f5e032c93fc2e51bb548ae03180d701ca081c0429207249a446c071875f0dae187c3bf91ed0da61b643b0928124fe12d42e9922b106220cc45388970f5e1efc06582e51b76391411285c71b36144c0c5811302d948ae031876107d20f94289839f0b8e48aa93fc77f223203943af80e30da61bb436b861f249a0214903911b040e49fa940c06301ae03941038085240e493488d80e30ebe1b5c30f877f23da446436986ed0db248d493fce3f05ca45aa8f6c7610ebe211c42688a7104a20c43da83e501960e641cf82e5207b117c71e4c638bb240f23bfd11901ca1d7c07186d30dda1b5c30f808507ba4934903911b040e1c443b287630e361dfc0f38dbf1b76372411182271b6617ac2a58d8f1b9a176428e916b052a318a3bfc77f23c647b46ef527d832205b28f6c20700c6088c6c981910226147403e90fb02d9478e45c8df48eff4464072875f01c61b4c37686d90dae187c10380630ec2478c2d482272286398c0c581130efe0f944168833116a225c42187bf096a49740b6477f801200543bf51e381ca038c3af86d70c3e018c8f1819f00fa1e5445a882d07ca0e7c91551e3a23203943af80e30da61bb436c86d70c3e081c03191e3044649f408991eca3c7039406b87610ebe398c2ec84b5108e229c41883e507320e7c8f1527da23203943af80e30da61bb436c80631b4a17640cf84b500fa49ee8d48846a3db018c0c5851d23da05b2924c75f249149e61728361002600540e7843b053945ae031916aa4a31474247922fa2e20fa2915c0e501ae018c3b0875f1d3a41a422f8e8d07320f92913d0691d3947c628e919ea34302149038e39249a446c07280d700c61d843af803f047a005c14c83990d02478a8b9c18b23e145168b98e9109123a828a1ce67044a367a87fc063007e433403a50d58f56032a866c799114e200c18647a9a1ee39823d3c06300f902163b290ff04460e540428dd901e649346dc8089244e081c03187a71c62468406587ab116a210c072875f01c6433436986d90dda48d47164085a44e0394071875f219a1b5c30f87a7249a035c0318763010a37346fa808901e6450c3d48e5724a208e411f90d48f5303943af80e30da61b5c3b087190e221ea4376864f1d4e41a42408e9ca287081c06587af114e1fb407180d70ebe1d8c872915d245d435615c8e44810b489c07280e30ebe433436b861f249a081c06b80630ec21d8c0428db301e61e3c72c82b9006a08e422f90e5011a371a72cd11b1b76386611f90e48f1f1d843af848b091e4512042d22701ca038c3af90cd0dae187c369820700c61d8404480850f1e37e4872848b091e48aa6fcc0f501ee37743768dec8f1f038c06b875f0ec608e411f9142810b0224042922701ca038c3af90cd0dae187c369820701ae018c3b087190e221d8c079878f0caa193c1ee90691bf208e4008823f05721e24245858d01961eb43d788b7114e1f1c3f681cf06f609fa6fcc6d921ca09ec242848b0fd23a5445a86ed0ffe0c34728478f81e6022491380e501c61d7c86686d70c3e1b4c10380630f1e08ec87284851bf21ea43768eaa8f1f03cc0448085244e03943af80e3219a1b4c36c87a7040e018c70c8df90f1e392606590d5061937e607280e30ebe1b5c06b87630916123c6fc9251047208fc15c87889bf3396431a8e4e8f1f4934866927901121aac072875f01c61b4c6fc9227040e018c3c78e48a4f336f43d48dd09bf337e46ee4e4981ca1d7c07190cd0da61b643d38e191cb21ba491a8e529c3303943af80e30da61b5c3b087190e221d943b187a90dda193c70c85eb1d5641a490185d91d3e39242c691e186c23192042d22701ca038c3af90cd0dae187c87f82230f4e021410380630e12377c8f08e67011203cc87292778ec21d7c245848f1cc2494e8348e5ea44f03943af80e3219a1b4c87f82230f4e02149268765244e0ba416e82e30e12377c7338e391c9a485437682011aa217ac5468e62a44f03943af80e3219a1b4c87f82230f4e49343b28db91bb2388c71882e505be387c71092150dda08046a485eb1c5a2a360f885d91519433687f8223219a47ae8f582eb05da388a8f5ce3505d239b2866d22721fe088c3d3924d040e038c06b80630ebe1d8c8f58e351ba637ec7368eb9219a022406587ab116a1e549298e4b0572090c70e819f24b5494e9268dd30112081c03190cd01961eb445b87f70f8e039406880d70ec21d7c1b0823f052e0aec86881c9039a004c002858d1d4241a422d8e9108c246046b290f7222a3ab28f5d22721fe088c3d3924d0ec21d7c8f58e311cce37349298e4506c249dc24684912293452474e5277a4a6391411f924d1b9a022410380e501ae018c3b0875f01961eb43d788b7114e1fdc418829d0d023a74834845f1d1a0e648ab5253a49a3734044820701ca038c06b80630ec21d7c3b182b9006a090c22f8e151d3a00fc2469274a3d743fc1118765072a124c913924d040e039406b80630ec21d7c92981e724ee) (q (ReplayFast.packedGroup 6 0x1d843af80cb0f561eb43d788b5116e229c3eb87c70fee20ec3de92191ae241a469d8dfb117237a493c8681087e0a6c2308099057602d46a14d3b8382070c0f682252232493404292072236081c3b081ef03e234ec0c592890a26171c6b3c5d3046934ee6b38d3b23124a2a6b8c1ed1bce07bc0f88d7d1aae46248e18d711c1548669268085240e446c103806301961ebc45387bd1bb6366c0c5923b23f546960f681bf2232493404292072236081c07280e32492379c6d08e3b1cbe07c417291079aae46248718e0a845306fc88c924d010a481c88d820700c61dfc92592190452497c14782e701961eac45a87d7247a441c6d491a51be9441e91e8085240e06fc3bf924d243208a492f828f05ce4464925911b040e1d843af858d24c241a46f491071b4549860df924d010a481c88d82071bce3684883c18b220d48f69268085240e446c88c81bf2496081c031877f243208a492f828f05ce032c3d688b70fee1d843af81ed038648f49308e8ca47b070c0f6924d010a481c88d9119037e492c10380630efe4864114925f051e0b9c06587af114e1ef441887ad116e1fdc3b0875f0b1a49f48348de91b4607bc0f88d7f1ab246248e182bb247949f60e082071bce36842da9288a4bf446404281bf249603940718063249246846f38da1108e062c8815219810a44640df924b240e1dfc926911b040e018c3b0875f044645341b082e50196497c3d587ad116a22dc42187c70fee46840e48011053a48647468eb920d2491a90cc1bf2431492e07280e30ec21d7c93e922d1d1a492c913527d8ebe1b4c92486ed1d1a1214742525f83da021490381bf0efe088c8a682e506c2493488d820700c61d843af80cb0f561eb445a88b710861fdc8d0925f1d1a3ae4930cdf520d207bc0f88e9d1b12358434091c305760a6a92fd14d243316343b590cb8ec21d7c86551a1837e446404280e501c61d7c36992490db21bb47468de7246a3a128a6c7610ebe397c73390690b1a39823bfc7890b1a39120dfd24d010a481c88d820700c61dfc93081bf1ba636ec95382e7019506fe941877f010a481c3b0875f0ec606fc8d08c69229a089c71c8e6d25561a04730514d8ec206fc3af8763234231a48a6877f07ba493438c871104520a3c35a86af18ce31ac3358648a34306fc8a69283040e018c8d09219044e22e49198d9ea4334534930877f249a0214903911b040e018c114828f2432032c173925f0226366a90cd1a12432044c95651a1a29a49843bf81c12342089c92f927c837f06fc8a6928324c21dfc9268085240e446c103806325664ad406592b107ba1d84388875f0e36152c1149285051d4ad68a6924d010a481c88d820700c61eac3d688b5116e1e543e381cb000a044c6c9819f00ed4ace0df914d250649843bf924d010a481c88d820700c6071c90c80cb24be4ac611392af9c720b9c736525f810a481c926820701ca035c03187610ebe08a414782e71bb6366c722851d0b1a4a2471e87bf08be225c1cc883307c5486694182070ec21eac3d788b5114e1f5c3de92190b52089c8a1c8b92286062c92f9288a4331ebc45387bd0f5622d43eb914d2506081c90c91a5255b4534930808501ca038c06e80d70ec21d7c6d4858d2502368a8a6d28324c21dfc9268085240e446c103806302c6088c8a18e391cda0b9c06587ad116e20ec955914d1cc14aae9268085240e446c930820700c64a0c3bf8e6d1c720b9c06580e501c6037406b87610ebe4a020dfc1c3037e4684113877f23420a3c11183dd010a481c3b087110ebe1c6c2a5927d250b0b9c6cd8e450a3a1ae465c527da342088c88c808503da4a0c930924d240e446c103806301961eac3d788b5114e1e543de921903e2495c944851d1ac246248718e14a4af018c69d819f2312495c6cb5219840e018c8f18d930a3a49f28d0c1ed250649843bf9119249a0214903911b040e018c71c8e6d1bbe0b9c0f781f1019635dc6a887ad2312470c45b8e0705761e0c3fb91a0a183446c90c81cf0226430290cd21906c24a1291ed24d010a481c88d8297053608f470e8e150d0248f2954d2851c954a9e930877f010a039407180dd01ae1d843af929325034a0422f52a588c2116a951cddb03de35ca950c461095d4a7e0c3816ca517366c69d8d97238635c611e8d70a513018c0c5816ca507493404292072236498410380630efe490406587ab116a1f5c9418e4b1bb64a2494587ab116a1e5488c8085240e018c0f691891c024a7601f8078a5071dfc9419293249a0214903911b24c2081c031924101961eb445b87f70f8e0d8494f829705764a74009839f039237a40f681ef03e235fc8e18d58a53f021407180dd04720a0a94ed24d010a481c88d9261040e018c3bf924101961ebc453883101c6037494c529b80c6032c3d788a710620e6c94cc3e5252f187c1445295803e0a12949c085240e4934948c1e7239e374a947c68108854a363b58ea0a5174a14943c085240e081c9435289810a481c6ed924d1b76081c6a581f10ed63914943c225234a366a942c76b1c8949061729240a50749843bf924d010a481c88d820701ca038c06e80d700c61d843af845f250a392c1769282a50b49849268085240e446c10380e301ba018c172928381964a063d788a710620e6401a8063246e0f92930c77f07ba0214903924d040e) (ReplayFast.packedGroup 6 0x36f6031875f0ec638f474a8093227a0bec07b8dbc9bc7123c1ee858d0112018c3b0875f1bc612ac24d8df91c7a376c41c809508b603cc01d846123020b6416f82290da537e624d87190e221d7c049913d05f61b4c36b86e90c9d378e247858d011202143b0875f0ec6378c04a84a108b6117c230803507320e8c23e80971bf238dc41c82fb057138de0448e0181ee44526fcc75f0ec60b6416f80e90572040471b4de380c61d7c3b18de91c7a03cc049913d05f636f615c8e2b04860ba470681bf819600fc93840858ebe038c072924d037e03d407680f7010a36f469f8dc921ee2d4c9494dd7880a15126b8c75f0da6492472786ed1d0929a675c851d1b5d24d66b090f71d4d22e66b290f71d591ea67338e631aa216343d448399c8a352c71f858d21ee38f2114ce370dda38fa042c1bf01ee03b40798085240e01cc3b0875f1bb6350c6f690f71bd208a46fd86811172379c41c83790446478c6c9858d032229a420281b6907306fc07980ed1a8603dc6f690f71bd202149038ddb045237ec34087610ebe1d8c6ef883906c20e746348de3086a11cc62d48b9837e03cc0768d4301ee37b487b8de9010a481c6ed82291bf61a043b087110ebe1c6c1ee839f10720de4111822723c6364c2a5858d225920e60df80f301da350c07b8ded21ee37a404292071bb608a46fd868101ea377405e924d223603746ef922506c237d41128d93022620e449a8dd69073018c01f823d220a0a72114c1bf01e60394071875f1bf21b4a0dfc085249a039407187610ebe06fc1148dc520d2492494947d986c2073a114c229037e493404292072236081c07280e300c61d843af87631072089c11291431c0235c43ec90692206441c3e388b70f5a032c91991db06c231a445c86b71bf5441e0e581cd02260d846cf510381c6039404281bf044e450c92692072236081c03191a52386032a6b8ce01107208941138229037e493404292072236081c07280630ec21d7c3b191031ae2441c834923323b6044c1b08c69039e1adc3e48dfb114e062c3de923923f5441e7488de7228a121c0f891989ae3440c70080e301ca02140df8839044e450c112822922324934903911b040e034403187610ebe032c3d587ad116a22dc3ca87c70fee20ec8688d7120d2441c08981cf06c2377c730818b24fa4a3a883cd9f1b4649e49474d719cbe0d846b851039c02038c0728085037e20e41139143044a481c8d292189c03038c0728085037e20e41139143044a481c9248e3b0fb2397c1b09102907308a40df924d010a481c88d820701ca038c8d091072286088c14782e71bb6366c8a3818b1072072c3e388b7248920e60429207220e468407180e5037e450c14782e71bb6088c6cd818b22321e249258229249a446c06880d700c607b495181f11a9646240298e01016200fc23080750f2a22d441c86b90881441e8d08085223206fc9258229249a481c88d820700c61d843af80cb0f5a22dc3e3883b24c2088c14791070396004c0898da11b3641a49478da2a20f1d7c3b0910720d24464936924d010a481c88d820700c6032c3d688b710761eac45a87950452495c6c98de903224a0c94752578ebe1d8483481ed249a0214903911b040e018c06587ad116e20ec3d588b50f2a08a488c81f124ae062c941928f1ab246248718e0ca507018c93ec00900ed441e0f681bf2232493404292072236081c6f38da103e2441a936c1ed249a0214903911b040e376c6cd81f11a9646248718e00a4c31eb445b883b0fee1f1c88d82070ec21d7c93081cd0396004c92f83611cbe39b4834928f1cc1498610380d101ae1d843af81ed24be43449308e5f1bbe41a40f781f11cc235dc6a8868100a6110423080b0a4c31d843af876306c235c46349069248f1dac92350d19bf639b486883610576073c0088296a4bf4aa471c523d8ed6392a8d0c085223206fc925924d240e446c10380e501c6018c8d0925f109a088c41291430f6b1ed4065523b86c24496340927905361aa421f50d99b5216346d147999d221dac7464229837e021410380e501c61d843af8229044e08943cc9143224a48043ec90692492476c1b0923311724362919cdaf091a368a45cc06324651f661128227037e493404292072236081c0318de71b4222e4089818b0fb148069038e3b249246928a1d14305ca0b9c72f92491cd9450e9038e391c76492492051258f3208a41128227037e493404292072236081c07280e300c61d843af80cb0f5a22dc3e387f7117241a492491c3228607240088113053a44946d7514384521e648e187af114e1ef43d588b50fae089c2d482070ec2071c1b09142a3871eac45a87d7010a481c9438dda9173368471d8e5f022648023ccc229044a070c45c80c922061e6486cd26d1bf51e660429207037e469406481c303da4464926911b01ca034403181ef03e24364243848d2332368c6bf8d59031646248e18e0d057600fc11e82970ff2229c3cc8076a1b307c406481c103861d7c3b190cb21a23594240843908660aec1668ead18b60a6c70e90d90ff2229c3c351a58f1212347255103837e44649268085240e446c07280e300c649246f38da11c76062c6b891030ff122e61148225044e021490391a5117234ee92092ae917308a41138225234a070c0f681bf2232493404292072236081c06880d700c6)))) (q (q (ReplayFast.packedGroup 6 0x39ea542c49b0ebe1224872861f0c4e1b343748eb68f670b0424d81c71d3a008c04480850ebe1b4c3768e571bc6391440382db01ea1d7c36b861f00c61ecc74692491c6208fc8ae90e50fda10e445387f905391ece07a848922d50b060e38e9d0112018c3af8ea701ee12043d980e705b20bd417f830105f6395c7188e671c8a08fc10990e50c3e1b3436c82c106151ece0e38e9d1d4e12043d98a851c8a201c81e517d861a418c86e503d838e3a7404287631c2a40f28adc48100c6456a70ac75f0dae187c24080f70112018c17280cb0f5a1ebc45b88a70f8e1fdc41887ed24f23564746924922ba38c26acc06307c92a163af86d30db2071c75380f70046022404280630ec6024c89e82b5057238c415d8027048603a418d8e5705ae0b7418580a3037a2a123d9c1c71d3a3a9c3d991231ccd201e1048df48f67071c2528e8d073e035406d848101ee008c04480630ebe084c0df8e4505ca032c3d587ad0f5e22d445b88a710861fdc41883e50c3e1b3c36c84b108c210dc2318467053639ec6b082bb22f906fe031875f0ec644f415c8e3104860ba40df8e14838f071c25587b305f60bfc17a82d901ce03642c68215004602243b0875f1ab241a422d90f708be0e648d08d4d098a018c3af86cd0c3e45bc4038e28a2df018c247916f2385353607a80ed1a99470e03191e8a343163410a808900c620e43c480ed0076123c93a4d5985f60bfc17a82d901ce018c71e8e511c5603d411f88070dd23a7c6ac8e8107fa39cc02080790f2a22d43fa82c1052d356607a848f0c4e45aa403c23f0ebe1b3430f85b721c9071e3d9830105b2039c06c858d0ec21d7c0e3914d1cc2398c22d845f08c20e6471b41c78f660bfc17a82d901ce03642c682150046022403187610ebe071c403906908b6117c23083990746356430f86cd0db246847298e851cee03d4247804124e9468610a808900c603dc242918181961eac45a9103908612c26acc215011235647298e8501ea440a6acc2150112018c07b84851c6e3864714480780c61d7c74a8e511c5603dc242823f019643943d587ad0c3e22d445b86cd0ffe1fdc36c83090d3a0a723d9c58d042a022404280630ebe356424d86d30dae1b64376861f1bc644b471e8e5101ea0b6c1868803100e229c43787ed0f6645740658e2b091e4924740512d8ec21d7c8964d59810a1d843b2875f23021b4c36b8d59012a116c22f8029074603a48d0847c9ab335648e15123810a448a8c0cd590b1a12848c04d59a1fe3562896c09508be00a488a50ff89361d7c91b4de38ebe1d8c04982b9004e44b26acd1c9010a1d843b2875f038e0b946ac809520d2128422d845f0da61b5c2308035005200841cc83a30db203a423e80eb014e040437e866504da48947058da11bce393c0c590fe9ab3071c17291c90b1a0854011808900c61d7c86c8e95022603dc24280cb0f561eb43d788b5116e229c42187c70fee20c43f681c91ab21b4c36b86d90c3e486474092491c560d4411f82809ab33a5424280f701b6038406a84a51d02433c6ac8296838f163410a80890ec21d7c0e38de3012a1284014845ea3931d7c8e4849b246f1b4c376926aa22b1d843af8095222a116a896c75f0ec6024c15a82b901d2090c89651c980da08540118089010a018c3b0875f1bc60b948e4809520d2128422d845f01d21b4c2308399074603ac36c847d020248947428e4f090a3922912c2150112018c2478e371c92394a8e4c58d042a0224031875f1d2a03dc24280cb0f561ebc45a88a7108620c43f691c90da61b5c36c861f24323a04924915d1c55486624280f700c612d42d583e8a39302242c68e9501ee0854031848501961ebc45388310f5a22dc3fb87c70f5622d4421879500da021406d80d5094a3a0486782971ab207240868013000a0f8c03b91478a26060c0bd50cf80c608e400a823f07ca48dc7154d5983da0aec6ac80af016a015c23a4d599d2a12146ac80990b5a12ba700c1ed01aa036c0f781f11afe433c6ac4de38b1a085404481c72236378c3c441c79d2a12146de4023838a071c700802301be0c048a38e66804702143b18023207b0e2c73340238ebe1d8c1b091471c8a009c01182b89c03070c0e2808900c640f470084ab23920b6417a830105f61ea471c92771c9a03b401d82bf241e026a8e4ce01093602143b0875f0da6472404a845b08be13348f1c02901d1472681e91c38b1a02143b191bf87163982881c48f22d5380681e80890ec21d7c88180950942116c22f846107320e8c23e8097237e0b6418087a91c0245328dfc75f220602543b084a108b6117c1d1847d005246fa881d03d0b1a460281ec58d0ec21d7c3b183612206009c011802901be038415c903ca28f0224042875f0ec60d847228093227a0bec15a911b057238c474e823904860ba470a803f23863a9c24d9146a387018c3af80f709024394065861f0f5a1b5c45b84a50f06472474651bf810a1d9436980e90dae468608091bea30302143b18e6106020e2a879d0f30195445626680e8a20716340e28089010a1d7c3b1836122061dfc049913d05f60ad415c82390486446c7409115092e451e36980e90dda44b608182d6a2371d8c049875f05f60ae401a87610942117a88ac0630ebe3a0474a8e2b094a03dc24282e9220f1b5c882c61f21c9440e1b081c51bc5) (q (ReplayFast.packedGroup 6 0x18c06587ab116a1e543d788a710621fb44cd806f0f5a22dc3fb8843010a0bc45468ea72082356430f828504721ad414e504185ce02543b0875f0732005422e829d08c21abc258499b9d720b9c7468491010a018c38c87110ec638c4329823f0c560a044cd83e507d20d4400485131b5201dc41cc18302fd1b7601181c71d721d7c3b084b320d23a3424880950112391489e8e3105d618ac41c86dd1cce084c8204839838e391425980f510720bbc72b50418ebe1d84834916b1d1912ce0e384b301e637d2724c6531a9b18ac63945b985de4852259c023038e3ae474e848d010a1d8c2598e670dba391434085b90f031dfc71845b98046071c75c86dd1c8a02240dd875f0ec61ea472b87810b722ca23d4c08521d11b76042876305f20e2a259c023038e3ae4246808900c6084c17680cb0f5a22dc3e387f7107612cc903923b1c8912ce01181c71d721234044821300c60bb406587ad116e1fdc71884b31c8a1a041b0823f053912ce0e380231d721234044821300c60bb406584b31cae1b741768e488967024c3d688b70f061eac45a87a1038e0224031875f0ec60bbc90a82b50572358415d8239007610d6820809b086a0b060e08016838f008c04281c705823534259915701e603b407b87a905fa448c88c5157a2ae4462726c2bf1c99455e011922d0112085416081c71a9a12cc71b82e700c6032c3d788a710621eac45a88430fae02143b182f1151a477c8964e25812a018c3b0875f1cb61ab47124e5b812a018c3b0875f1cb5389625a84b10b5611841f1839908b912ce10a80891c4a0bc48f48e2505e212ca712d1c305ca3894259c76b0965453626380e89cb735641f483990b564a8422e44b3a45a0b9403180cb0f5e229c41887ab116a210c3d0875f0ec241a47488e5b096602543b0875f11723ab415f84951c9b4a948204e258ed60214546922d00c6032c3d788a710621eac45a88430ebe1d848348e9109663ab26a6c1c7004639348bb8e2501ea03b407b87a905e63532712c023038e0b0472691771c6e02543b0875f01ce117c1d1839905b241a491682150112018c06587ab0f5e22d4453879510624534179922522de18ac8eb8e24a29b008c71b8063229a455c7115177812a1d843af80e708be0e6416c9069245a0854044806322ee032c8e1c0ed01ee1dac45c51778ed61ebc4538831245a018c74885b507c539360e380851c9a03cc07a80f71a9a448e5468dec9c9b0b040118e4d1c6e0b9c3af8761038e41a491682150112018c06587ab0f5e22d4453884323c648944188095010a1d843af85ad096645dc24a912308b6117c014839901d2470c26586b50d6233c2912ce371c521e0472751e3804648b404482150582393471b82e700c6032c3d788a710621eac45a88430fae071c0428a8d22ee477e3af876120d216b42598de7033e08d28d0cdd9033e08c2546c0950ec21d7c5465177810a1d8c896c38b1cc5393601181c70582085404483610ed63932891c495225944561d18e7b820211f2726ce4d01da03dc45c4e4d9c6a08fc172875f0ec20254916806301961eac3d687af116a22dc453879510861fdc41882971c9a396c8e482bf07463594238845c9c9b1d7c3b090691d220254916808509663ab4546c4950212478c22f44b380c602543b0875f0b6a16b41f184af0732118422e42c1810a1d8c16084b3240e38e43bfc2fd071512ce01182c11c6e48b410a80890efe12cc16c82f905de45347118e4d0c5603d48b544b38efe008c1608e37038e02540dd87610eca1d7c3b18839057200d422f849509660b841758e211c5a48546a485eb04022a346ec44b38ec21d7c04a8763057200d422e846108be125415a82bb0e2241a438c8653245a085404480630eca032c3d588b50f42210c8208e7b242a02b437d85ad1cda45dc2598e2d0c563a12736c75f0d5e1ac48bc81c3159938de1478e6c8eff0b0471c91230046392c70f82eb0efe071c04a87610ebe039c22d845f08c20e6471b91a08583071c16080e705b2445417791df23d303d407b8d4d9a9a43dc72951df80461d7c3b081c7012a117c1d1922d042a022403180cb0f5622d43ca876b2393018c8eb8e7ea22b008c91e42c1838e008c41c82c1240e48f241cc095010a1d7c3b180eb01ea03b407b88390572009c07484951ca648546ae42c180460de48f581c7245a0854044806301961eac45a87a10ed60b02820c03b013d39ee6a48d570f6718ac8b542c1812a022404287610ebe1d8c72582b505720aec01a824308ba38742309041007e027c6b241c78b1a008c916821501123a843d981c71c7a445473082fd05e639ec16051158b1a008c94641c78f66008c2c681c69cf703cc6f447b3804616340428763251a46fa160ce2b0f0239420e3cea105f21dac73040238112021403187610ebe008c0e382c1012a41a4250845b2236117c74684611c8a0e641d18e7b00821ecc75390f71ac203b454282d905ea0bfc72b8e31057e08fc14b8079207b46a43fc4a85812a12843b0875f08be00a488a86d28f67022403180f709061ecc16c83011cce084c93a47b3890603dc3af86d30dae1b6430f84b1207e3562160c1c700460224031875f1d3a0b0424d87b305b20bd417f830105f6395c7188e671c8a03d411f8213150a3a3481e843923bd40f603180cb0f5622d41fe879523ae) (ReplayFast.packedGroup 6 0x84c03180cb0f5e229c41887ad116e1fdc3e38023010a1d8493c90411bc537fe21a82e50112084c03180cb0f5e229c3f68dff1c5645061a590dc9cab10d417280890426018c06587ab116a210c01180850ec21d7c72a82f11bc63a8425386d321fe173436c8e95227b174c25a4de380de10d417280890426018c06587af114e20c43d688b70fee1f1c3d588b510860d8401180850ec21d7c3b192791bc6456c45c83e30c3e118421b84670a264a544d0829b0ba20aec06a84a70166359272ac3dd00461c64388875f1bfe3a842538e5185ea1b4c36b8e4d8dd6193a6ffc43505ca0224109806301961ebc45388310f5a22dc3fb87c70f5622d44218361004649e46f1808500c61d8445c83e3086e144c14e85d1047e129c71a4de3810a018c3b08e4d1ad312642538eac9173018c3b083e324ba12ba21ac213004602243b0875f0ec610d4218809520d2127c22d845f08c200d41d18d691bfe446c15c82b705de0aec45c90cb1c9e39c42438041233245046f148b98922120c73f88b9239201048fe809e9bff02543b0875f093e02142e6845b08621e2424184c31c7d35a63b08085093e174428980950ebe117c1d18399005200d4834837900c61d8c6b4913d22360ae48f582ef01961eac3d788b5114e1e5441891c91c3a37fc7144e1d80c60f8a6b4c761010a127c2e685d3012a1d7c22f839908b6118421880630f1238bc4168831116a229c42187af095e032c71f82d9150a490221ac213004602146b48e1d086a12448a2848d234a01c48a88093227a48cc8d183511bd2496472882ef1a8910d670e82ed0426008c044808500c61d8406587ab0f5e22d4453884310621ef421a92071c7a367471d91510946366c2e881130a2614ac0b681931c8536761cf8d9d1c5f021403187611c9936761cf920700c61d8424c8e3f1073456c1f185130b8e174c35884b4886b387417682130046388416084350046084c176808900c6032c3d788a70f7a20e46cbc08500c61d847149151094636642e881130a2614ac0b681931c5d20e604982ed00c6032c3d788a70f7a1eac45a87ff06f202143b0875f0ec620e406f80e70ba2144c6ff91510a5636746cb82b705760c1a6cbc7af114e1fb43d588b50f2a018c11c824304f20d4494e8d969b3b018c9118e551b3a064c0b84dff81261ebc45387ed0f5622d43ff879505da0214031875f0ec6393c6f182bb056e00c411c824304f2382c1a8925b1b42060c0bc4de385da0c1a41cc093010a1d843b2875f0ec60ad415d8839094617442e68de30db920e63d588b50ffe0bb41838e4e886b024c17680890426018c06587af114e1fb441887ab116a1e54042875f0ec60f7421a8e2b232a09ec13f8239002a001c1a882b907d601d46d180df0a2620e221ac08900c6032c3d788a7106202143b0839f086a37fc820c0e71c9b174428983e29bff024c3d588b50f2a018c3af87630572090c94e8dfe886b0e7c049806301961ebc4538831010a1d843af87630c560fac28985d101ce0ae411c90e48583024c04480630196008c042875f0ec60bbc90185b9056a0ae415d802704720b046a284351d0135163b08765094617442e680e90a5604242f644358f5a22dc3c187ab116a1e8404480631c16355c01f84348583022403180cb0f5a22dc3c187ab116a1e846a2803f1c1a38ac6a4839f058138360318e4c9a8b1eb445b87830f5622d43d0808900c638346a2839f00760b06160809a9c430bb4044821300c6032c3d788a7106202143b08e3d1c3e395c71d9151094638846cd4e57810a018c3b0839f0c560fac8ad85131c7e12642e84e1d804635a4042875f0ec6392c7508093227a38d470e9145087245446d7811306a237ec60e81c322e538767258093227a38d41bc91eb0426022404280630ec2032c3d587af116a229c3ca88311c3a3a448a884a31b5e38862e8811306a2144c8cf4e1d873e024c04280630ec21d7c3b183e300f2144c01d803f0ba2359470e80e722c537e63d788a70fda1eac45a87951c96024c89e8e3506f247ac04280630ebe1d8c8a782ef0476496c15c82790306009c018835102f236ba6b4c2130112021403187610ebe129c2e685d31c42481c17f92490da638ec6fc86d91ad220b441888b5114e210c3d784b501960b7c1144e218ec2021425385d1042624d47108e571bf2454429590411c3e390c6cd819321d30d4487e4df9a1d23a0471d84811bf23a12874c3dd0912120c71e8df91d29388616f82e91c41395e0428935094e084c04480630ebe032c3d788a710621fb46b490e91c76395c17d9254a1d31d8425385d10a26084c04491512082387c2598d9aa0831d943af82fb0da61b5c31a8de30df9395e031875f0ec638a471d809305f60ae411c827a9ad31d8404284a70ba2144c0318d691b7b0f7471e8df91b7924d63b084a7100f17442e687818e321c443b2875f05ea1b4c36b86ed0dd6193c36ec52b0bd912ce08981c786a2467a011c7610ebe008c0e384b320d23a3436e89351336399c4038eb9010a1d8c3c082e709220224031823f1c9b18ac872499b926a02241098361133524d607680f71269266e75c82e70ebe1d848348e8d0922025403180cb0f5622d43d0899b1cae45ac8208ea721ee12547268d60a0831d943af876309561b8c37d86b518ed266e3af876120d23ae4746849105ce))) (q (ReplayFast.packedGroup 6 0x20b441888b5114e1f5c42187af096a1e940e281c3019620e617591a08f4b1b6435887a48f1b2de435a8b7c8393021407387630382008c25181c90716397a0e4c08501ce1d8c0e08023093244b40e491188c531e943588c7683930704011849f01ce02143b191bf10721e340e08023094e38dc0e482e70946126423f80d501ce03842d4808900c61d943af8763073e1a0462c8c730c4618a43588c770dea19d41428c79047242a414e918d11761fe445a88bd114e210c4548831096a1d442aa83e298b31c64388861f0c92456c335882f063e22dc15d87f7053520e6011849f01ce07040428763237e11fc04481c10046129c71b81c905ce018c0e280cb0f5e229c41887ab116a210c3b0839f10711e360e08023094e38dc0e482e7093e128c23f80890376018c03987190e22194c62c8c5b232a1e3262dc023094e070471b875f0ec61a045944c598382008c2538e3703920b9c24f847f01ce022404280630ec607140e180cb0f561ebc45a88a70fae20c48d0862b22b646fa0e4c1c922311e963b1917918e9072607381c1010a1d8c0e4920705830e2c71c41c98382008c2538e37093e128c24c847f01ce036c04480630e321c4432981c90f4a316416085b91c3e0bac72b912f22e10b0616082091a85316604b846708f21e8a3d2c75f0ec638f48ca82b522f20c6463a47a38ebe1d8c62d86b518b107260e08023094e38dc23f80d501ce038406d8089010a018c0e281c30f46072416085b91c3e0bac6ed819f22210b060e08023094e38dc24f847f1a960b046a447a38382008c2538e37093e11fc71e8e2b05830bac16041c980760e7c233809d0f4a1e8c45388b71062211445c41c1804602143af8763038203ac07980f501da03dc6ee8a8506c2350c04781c91bfe35748cc8de91bce376403891511c9a364c6fd83510d0230726ffc49909463a120e4c1c101e603b407b8d43011e03d46ee8a8506c203ac04281c91aba353487b8dec9abb01bc17880e88393008c24f81c89a9b0f7438c87110ebe1d8c21a86531bd237ec6ec86811a992a166ed85b91a851fd66ae85b91c7d10d638c87110ebe39420e4c1c101ee03b407a80bf0046018c07080e70932129c6b48e951ca635741cf85b91c7e0d8434081c9086a22dc4179298886b1f1c3fb883b1bfd07261ee87190e221d7c3b18e491c5907060118085086a0b941b081c9093e07043fa843324d51fd604a87610ebe008c24f845f074641a473880891c5208fc020806300f21e5445a87f5053a1fa634e82968383070401180850392127c21a87650ebe12442418e010fd20bfc2198a8520821b4a3f4c0950ec21d7c24f845f074602142e6845b09860b940318e2d1cee010403c8795116a1fa48a04e01812a1d843af8023093e02142e6845b09863ab20e0c761004602140e4849f0b9a174c2e88513012a1d7c22f83a30732116c2309069086a0b94109808900c6032c3d587af116a229c3d0884310621ef470e8e71008207046cb84331c9e12bc8cc82bf013d10ce04a87610ebe117c1d1802908b60bc45468e7b01d107060e480950ec21d7c011849f08be0e8c83480850b9a116c23083990ba2144c21a82e50112084c03180cb0f5622d442187af114e20c470e8e7100821eb445b87830f42174c11f8017038212bc8da41c98426008c04280630ec2072423f85d10b9a144c2e98e1908663a048a8852b1b463a64089819302da1ee445a87d7046a37a24cec2ff249110ce0118435039238643b0808508fe17342e985d106c2084c039875f0ec6123424084330872316c4ce8e01228a3acc8a8852b21ff1ee445a8dfb1b4e1f5c11a4e0185fe35c418190fe933b1d7c3b189a1133a021423f926b1c9a380471a8351183943fe3b2875f0da61b5c2648e850c6a1bf2726c7190e221d7c17a86d30dae35147264e198ec2021423f85cd0ba6084c031848909063a542f08de91d32068403ec07d235608d20e4c43505ca084c0118089010a018c3b080cb0f5a1ebc45b88a70f8e1fdc41d87bd039238646ff8e8122a2128c6d185d10226144c295816d03263a6270cc1c9086a0b94044821300c6032c3d788a70f7a1eac45a88430ffe0de401180850ec219f42e885131d66433c6cb8e1909663a048a88da2a19f1d8404285cd0ba61d7c17f86d30dae411c31b923e9d671d84042867d0ba2144c0318e911c0214ac089816d03263aca823c2f106061d7c6b886d30db212d270cc7610046021433e85cd0ba61744289843505ca0224109806301961ebc45387bd0f5a22dc3fb87ab116a210c1b085a90ebe365c11f829d086e12cc7008e190d9a1b6482384cf1cab462c6d24e1980c64412700ce9122a236ba259c213011212ca6f1c0630ebe441a33ec4a3094e3a420e4c43505ca0224109806301961ebc45388310f5a22dc1b08023010a1d846f181c90ba2144c1f187f70112005433e829c839310d417280890426018c06587ad116e1f1c3fb883b1bc637fc70c806f0f5e229c418836101ce433c14b82bb01ce01bc044821300c6032c3d788a710621eb445b87c703924a5c6ac41c98112004c0e48e011bd138666f183dd086a0b94044821300c6032c3d688b710761fdc3e38dff1c56465470c4dff86c20b9410980892249378e01187650ebe39546ff8de31d42129c17f86d321fe410636b86370df9378e21a82e50112) (q (ReplayFast.packedGroup 6 0x22404280630ec21d7c3b1843505ea1b4c36b80710db2187c7028e651c62387c172836101961eac1fb88b518c2210c2d784b49ccb084c04482e91c5f018c06587ab116a1e5403c800721c938163af876301260ad418dc31b01d106fe0e080230112018c3b0875f01b6039c23f81bf1cce397c10a9069094a39848f58e3701961eac3d688b5116e1e843fb883b1a86002400a8e0524d238e2702c75f0ec616e415a8d510576119c04f4d43a51e10f471c84670b7235420dfc47f0382008c04480630426350c8f580cb037e1e626ecce9d1c8a10f42dc84671ac136b63d688b70fee1f1c1098089219637e493c8dac9b7b38c43b58e34837f1d7c3b090690f5a22dc41d8d491b5a1dac109847f01ce036c0118089037d36b63d688b710761f1c109847f01aa036c0118089219637e421e836108c2118c23381cd1cfe35940f68057016106fe0df8e9d251e39126a4c7ab116a1e541604d43842611fc07380db01121d7c3b184a1094a3a0471482e901961eac3d688b5116e1e843e387f710760f7c21e800924f238ec2dc82b51aae0aec04f43df85d2035406d808908c2118c2338e711aae16e402b8e3b1c0a02ca160c06305810706011808900c61d8438c87110ebe0f7424181c1086a47ac32983df1cce388c71b82150c56032c66e87ab0f5e1abc45a88a7108620c425a85af0f010f7e1ee81c1086a47ac241808900c6084c1ef80ca98ff4a3c2338e1f0b7235221efc06309060f7421a87af114e20c43c087ad116e20ec3e387ab116a210c3ca82130e221c6432987610ebe2abc1ef809508b6117c230839909621ac46ac43df89561d942f5848307ba008c04483df1ab2465431584431c6237643569234955f12ac3b285eb00461d843b18eb91bf637e42ec91e087bf008c04480630ec20024009839f07be01dc0e58de9045a334a3c0c3dd07c60fa41cc839f1c02465475041c189060f74011808900c61d8438c87110ebe07047338e23042a1e0471b91eb0ca618ac0658cdd0f561ebc35788b5114e210c41884b50b5e0fa23c0c0e70906008c04480630ebe1284730839f0f02456c30f86270d9e1bac7354781905e20c445b88a710761ebc21e80cb08ce0b8c6a885b91c71070624183dd0956022403182130f0247ac25480cb0f5a22dc3e38aaf0a2631fc0708023010a070263fc0890426018c06587ad116e1f1c07380db004606ec3af8763218229a40df82b90a3a08e47068d98955f1ebc45388310f5a22dc3e387ab116a210c3ca821301b6120c011808900c61d843af83e307d20e64004801308ba01dc0e781cb08c20d842578df9045a18ac6ec48bb80c61eb43d788b7114e1f1c418809707c51e062508213090612ac011808900c61d843b285eb0f02032c17282e91b7a38c470f8dd90b72176423c8d4908ce31fa3c0c4a101ce03842418023010a018c3af87ad0f5e22dc45387c71062025c1f18d590a26187c36786eb038207260e486271c6214746cc41c99d6e14746d641c18302084c07380db01121d7c3b18031021a045c15c81cf03960d8495140978426008c0448013073e073c1b08dbc8047021401181c1012e03ac07980f501da03dc6ef8ddd1a860bcc0478ded093222ea04bd1190f0202143b182f107160c0c0e480970f022abc1788d71010a10cc0e091db1c5d1e063c091189ca3044c94447818f521e04355809703821d843af8e5f1ca241a48ed47818ec2008c04281c90b9a17440e08e370f024462717d1431c5d39762b585469caf210c25a4e51a3d638ba727ce5f22a214ac6cf8e65022608440c98e49819644d40b64e2f812e008c3b08085039217440e0808900c6397c8a8852b1b3e399410881931cb9201e3b08085100d387606587ab0f5e22d44538795106201dc00483e29c33130c22d4c5b87320e7c7008e9498b3032c3d587af116a229c3ca883107c60b060048078812f025c88c41bd85fe06f204bc3dd0ec2008c04281c90b9a17440e0808900c61d8c04b843305e2316471b914505820b9c6a680cb18b646fa6a6c76304120e2c6ef4c5b873e144c03187af114e4872160d2070ec60b0262cc2f10eca1d7c36986ed08a92abe0e480230ec202142e885cd09561d9422ac56b0bd906f6241875f0da61b5c36c861f18b1025e1ee81c90382008c044808500c610d471b849108aa316c41c8831114e1ebc0658209012e37a46ef82f32245025e0e083dd039210d471b84910112021422a8c5b00c6008c41c8831114e1ebc06581bd038a082441688b50f4206ec3af87630862353454280970076027421b8201155d20e624883dd0ec202142e8851300c620e41cc839f1c0246541f44e018ec21d7c63ac09508bd316e16c82e705d647ac70f8e2d0126042445dd0c901d120e62488e2e88ab07041ee81c9086a38dc2488761004602142e685d30ba2144c04480631176115441c862b18ea0b9c06582091bb120e603181c900461d8404285d10a2617342e981c107ba10d471b88bb08aa124438887190ca602241f48c5b105a07140e188b501961f5c41c4c7587ba1d843af8763232a18ac04a845f1c3e00d48f94c5b892245e462cc3e9207e12d222ac49107ba1d843af87ab0f5e22d44538843106212bc1f183e908c20e6422a9194917707041ee81c9086a38dc24887110e32194c3b08023010a17342e985d10a260224031839f07c6) (ReplayFast.packedGroup 6 0x1eb445b87c7039a0bc4037802316a60d840e7801325312d4e9038e45093e275e3d788a710621eac45a8843240e37e46ce8e3c839b20e405a82f100de022403180cb0f5622d43ca81cd22d6187c1428241253a381a0e6c08900c6032c3d688b70f8e1eac45a879509560f742d484a901b602d4178806f00461d843af89d506c24a6c0e681cf0ed639fc0f6810d000a04441d180771b1a11740c1805b078e05624eac76b1bf120e605a920700461d843af8763094e128425288bb1072397c71d88071d0122ee10982151ccd20e625380b5240e022403188bb019620e404480631176032c25380b5240e008c49a829589561d942ec85eb052922ee25084a7016a0bc490380230112018c3af87ab0f5a025c45a88b70c3e1e5442187c70d9e1b6425a88bb1cce39c472248bb89421ebc453883100c622ec730839f0b5e0f8a45dc5af117524d693f8dde9073399c1728e44852b1d843af876318ca335414a837d1c71025e3d788a710621eb445b87c722b6356404b8e60816b02143b190e701691e660f88a8a846744cc06541bf85c6437205ac023010a1d843af81bf016a398c084823308fe1e048ed879924a508ce0df80b51cc604240118089010a018c3b082331cce377c24c82090f0217448f587990a26032c72f87af22a2229c6cf87bd1ca108ce0df80b51cc6042471180230112021403187610ebe0854119878123d638dc06587ad116e1fdc41d87991cbe01c48348e61105a03a41778e39047e49a2416c7610ebe024c93289dc8f3338dc71187610e321c443af876307ba18ac32989d513ae337463380e90d5e0bbc66f8e3906260a4c5dc47818ebe0bd45a94233837e02d47318e230112018c24a84970936398472f91eb1c6e0e7c3159166816b06fc01180850ec21d7c10980b508fe08cc2e885cd126a174c3c083df20d2454429592330f32468c1a886b718851e6603990ff1d650f7e3b0847f010a17343af914507be3a123c0c76108fe02142e6875f07ba12448a28ead07bf025470c42338ec21d7c119922d1d72124424692270f3108ce23f87610ebe10d417a86d320d21bb4753848b1d2902d610981bf0112021403180b507be24d48f580cb0f5e229c41887bd0f0220e46cb80b5037e0f7c109808900c6021449a91eb01961ebc45388310f7a1e0441c87ab116a1f5c3ca87610b9a174c2e885130b5201cc2598e550bc208cc8a88d931b4e08d2119cde71d120684119925b03da07c470591891aad1e063b080850ba2144c03187811d650f7e01187610e321c443af876301b6039c24c84a3094e127c6b48dff1c5a3a54329862b19ba1a043578e2119be0c6415a40b5842606fc04483df105a36f4109808900c606fc1ef882d23d6032c01187610ebe1d8c6f183dd20d202d46b28361248e31a26b2c071010a1dac7538e45052f042463f40b58426022403180cb0f5a22dc41d87f70f8e008c3b087631d5a37e4865810906c208fc93c843d1332073414b8461013207b415d80b51ac9378e8f581bf004602143b087190e221d7c3b186530f32378c31589d519ba319c1b0876b0d5e39147358cde9bc71eb445b87f70f8e084c01180891d5a37e4084836121a20732416c0850ebe10d417a86d300e21bb47028e2d1c7e0ba411f8de287bf06fc1ef91eb105a1e6424b8d499d4e1dac756482d8e321c441ee86531b7a084c044806301961ebc45387ed01ce036c01187610ebe1d8c416862b18ce0d841bd876b1c8a457c140482d8426022403180cb00461d843af87631d723ab46fc8495251a201e1b0867f18d10f7e0738213037e022403184a10936129474a8e2d1d0a0e7c17480cb0f5e229c41883e503831d7c30f86270d9e1bac75541bf837e070423f8483090e120440390ca8383070471181bf0046022404280630ec235242e885cd100e144c2e991eb1c6e393c3b087190e221d7c1ee83df0c56194c4168cdd116a1abc72b4d498046022425184a7093e397c71b8e610c560e7c8ad8d430f6720bc36ec8b7107507060df80850382120c2438481126a432a0e0c1bf095602143b08765038217442e6893523d61b743d94c7f81260bbc07447b38ec202142e88513126a0224109806301961ebc453883107be1eb445b883b0f5622d442187950b9a174c3af8e91095e11843d98e811173025422d47b3804602241608467251e355c2dc8e3a87bf018c3c041c1842606fc011808900c6128c253849f23d6032c3d587ad0f5e22d445b88a7108620ec41881c11c5238ac71a839f18fe22e20e0c0890426018c06587ad116e20ec3fb87ab116a1e5438884a70e32128c329849f01c2008c0e08e8107be0b0421e41c18112084c03180cb0f5e229c41887ad116e1f1c3d588b50f2a008c04287610ec607041b081cf18ce04340098005022618ac1f18077228e36ba0e0c0890426018c06587b31bf106fe011808900c61d843af81c1037e39946a48e671c46397c10a807120d2398473b91eb1c6e032c3d587ad116a22dc3ca883b0582350a73bc0850ebe0bd436986d71c0a187c71c82e31c5d39963b0875f090a12048a44d49837e070473291eb0f32022410980631a92032a6ecc34b050135263d688b70f8e1eac45a87950426008c04480631a923764738c361039e001403c4dd98ebe1d8483487ad116e20ec01180891bf21dac6ec4e6b85de3812732c2130046))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb445b8783094a128406d878105ea10ec4cc8e2d03823a5221dc08b0046079c04280630ec21d8c6e28e291d0207ac11f843b021a046400b803d1af9266601184a70452128423f80db010a1d843b188071b8e3a7471587f5a1b607ac6d1810d06a247c20e6c78105ea008c04287610ec61fd44cc92071c7e36ec0e68091221a07ac08c89d71aba2776080820493af008c6dd90db1b361d843b18091010a07ac08c8d73030e00f40f380630942129c252883b1c8a266c4eac43b00ef147403b83e3134f445c3ca478189361e02416c023010a1d843af87631b7e38e4048882c93331fd417a8023010a1d7c4cc84350dae1b4c03883dd0c3e38143c48e3f1b76387c046848101220ba46a282291c5d26663fa82f50046036c25084a7094a26644cd883b04520ba40e047f581da03dc3fa41c1811a11fc17a802300c6032c3d788a71062201c6e482950382436c8ac8da49337008c04287610ebe1d8c6e2882d1c75266601180850ec21d7c3b18db9105a387a41dc023010a1d843af87631b8e38f4416d15303d5201e01181e7086e02d2114c217043636a486d8dcc816b0234031875f012e032c30f87ab0d9e22d436c9102812f018c046917122b5008e88c87a9105a0214011809701ea03b407b880704521d843af80b51aa238dc87b91271cc102d63b18761004602d4416c09701ea03cc6ee809701da03cc54242298ec21c64388875f0ec6394c7318ead0fea0d843b58c691d4e1a0435a8e9518ce41a424f82290ca5201e403849b0f024752403c09701ee03b407a80230ec21d8c7298e63016a1fd23fbc06322f91fa63b0875f22911f1e8d38e3488671b8c1864097812e44621efc7610ebe338435a8cde816b0d845904097804602143b0875f060602d4037920705e2025c23f81cd086648046b883df1c6e1234114810901d21adc4ee43dfa45a008c04287610ec6269c1b083df13323512219c1cd08fe0bc41ee848904522a343c09144845310cc74a41cd88fe120c2438481219626742198e80812f02d41788085177202d417880850ec60e2c0e68097016a0bc4903806f0606008c044808500c608a46b8914301961ebc45387bd0fee275c3e387e88fef398c71b8109151a20b407447c78ec21d8c3e347e9a4e6392a114cdff04521f643f4876b134d1fa673184971cbd1f661148ead092e3a42232ce3f092e38ea114c49b094a3a120e6c0b505e202143b1838b012e02d41789207004602240428063039a08a469d80cb0f5a22dc41d84650fb2022403180b5240e0bc404b81cd045234ec065806f004602143b0876313aa1f1e1b089990ed603a40848eac84530c0c031875f0da61b5c3c082290c3e398c62d82e522cd073604b80b5240e022403181cd052a34ec06587c71cc6126473347c78f5a22dc41d8097052a02d4903802301122d4c4cd8499093e35a46328e94852b129c24d8ea6839b025c05a82f1240e008c044808500c6073469d80cb0f5a22dc41d829508cb38e47318e37151a319473042958112018c06587ad116e1fdc3e380230ec21d7c3b189d506c231a40e780110fd107363b0875f0ec6128424d8e951cc6201c71f4097816a0bc40428bb9016a0bc404287630716073405a82f100de008c044808500c61d843af80972286032c3d587af116a229c3ff88430f7a0a5423289d71c6e399c72f90691a8a20b64168e6093af0bc4903806f004602143b0875f0ec6269c2e88eb30866275c1b08c6913321a046a28e8093af144c0318e3b0a7614ac6cd8e430226064c0b649a78ec21d7c3b18e8d1c8a3ae4834836124623a72232c99d219e3a3214ac08900c6073405a82f1012e450c06587ad116e20ec3d588b51086481c01187610ebe269c14a8464934f073405a899d208e17646f34097839a02d49038023011202140318097134e34ec06587ad116e20ec3ec8e391c6e31942198e608fb31ebc45388310f5a22dc41d87c7016a481c0118089010a018c3b0899b0ba2144c21983e313ae004c3ec499b8046022475c8e451336319474e49a787ba02d417892070ebe1b4c37581bd134e399a0dec08500c61d842e885cd0a26174c0de49a78956008c03987610ebe1d8c7228e1506c2353474e4097839a02d4178920700de008c04480630ec21d7c04b8d3b01961eb445b883b052a38e471b8c651cc2025494042958b521dac5574097839a02d4178920700460224031875f0da61b6404b82951bbd24d623389a6852b16a414a8c62812f02d417881cd0ebe1b5c30f86d30dd61b6490385a907ba12ac011808900c601cc3b087650ebe1d8c2f58d43126a376c0658361012e35364cc922a9a871d842ec923513a647b20e6c0b505e202143b1838b039931ae8f7823498cb0e7c9474c4399aa16bc65c48bb8ec21d8c63285af18c120e618c80b2839b073441c82131176128c72f4839839a02d490388391a76008c04480630ec21d7c06587ad116e20ec62184659c72397c71b90691cc21a042328440988702d490388391a76022403180cb039a12ac01187610eca1d7c3b18dad0ed6310c1b08c690d021abc35a8c6b18ce1bd431e8e8d093e3a02621ce45094638ea0e6c0b505e202140e68bb9842635320e6c0b5240e20e469d80230112018c06581cd0f5a22dc41d8bb91cce38dc24f8e61073e350a5dcc0b5240e20e469d808900c6032c3d788a71062) (q (ReplayFast.packedGroup 6 0x37246e98a8d239d0a2e01180b50cfa08a407380db00ee079c04287610ebe1d8c8f5828b0fb21e2486d81eb0062043408c82b908ca1a0435d9069151a3a1235dc6bb0876125c74047899b92125c6e2467d81ce036c01181e7010a1d843af8763093235a424f8dc91d2a07ac3408031057238fa145c077016a039c042828b151a3522145c023045201dc8f580e701b6079c04287610ebe1d8c14590db03d600c4086811905721aec07992a91bf61a046f4428b88fe039c06d802303ce1d7c3b18dd31b72371c8e7808d0b720ae469f823901da383205ac0e101b601dc01180850ec21d8c05a867d04521e2490392410f5a0a2a3c4c023016a19f4114807723d61e2233ec0e701c2036c01181e7010a19f46a2849f13361a04740478981ee11fc07380db010a018c3b0875f0ec60a2c86d81eb0062043408c82b90d7610c483487891c5236846be808b06a2061c89846bb88fe008c0f380630f56022c06587af114e1ef43e386811c56368c35d8d7e8f8f018c6d78d8d0d7638d23d5c47f01ce036c03180731076387c6cd808d06a2032c89a91ae851703dc23f80e701b6008c0f380630ec21d7c3b18dc51ba641a48e78dc7240616e415a808d1b6e34fc15d80cb007e119c8bf809e816b01dc14580b501c20a563b0876301b602143d640b58ec6039c3af80db0ec202140f580310572046408690db0046079c05a849f052a085c6d78da306fb1a046cd4295a48203dc23f802303ce018c1be82950116032c3d788a70f7a1f1c031862b1b5e363435dc35123590df607b847f01ce036c03180971d4238ac41d8da306fa35fa05ad0db0e220f7438c86530ec6039c3af80db0ec202140f580310572490408c810d006603dc255847f0046079c031871b045212a42a5845d08c21aec05a925f0116032c3d588b5108612c425785d90fea1ab46fd47f58ec216bc65b46bb804608a492080631d7239147188da91b120df6045823f06a2061c35d40b5a48203dc01181e700c602d414a808b01961eac3d788b5114e210c41884af1c4a16ac6d781c71c690a56725862b1c3d02d692080f700c648f404580b48517008c0f38dd30516481c14a428b8046374c17680f708fe079c6dc862b05160a568e7849f03790a2e01180630b7245d469f41c9804607066e981bd8ed6373205ac0cb0f561ebc45a88a7108620c472d4077804602143b0876305ea1e0421d80b51b7e024488681eb004a04640e680230e1236fc3b08763012202140f581191aee061c0f4806308fe128425384a51cc2399c72f839f00ed02d63c082f5004602143b08763016a265c05a81bd0f02008c0e4828b0ebe0bd40e086d285171d7c17a80b50da6021421a8071210d07263b08091011e025469f8479126a371a0e0c06f010a421a05ac1bd0f0210ec01180850ec21c443b1871b01b611fc25084a7094a08a40e480b51b920a5474a90db03d602346d2854b021a1474630837d0381072601184a70452129423f80e101b61e0421d82f5010a018c3b087631336371404582e521b607ac0658da1021a04643d78d7d114e061c3de816b13320d4471440b58046129c11484a5094211fc06d81bd0f0210ec17a80850ec21c443b1871b016a20ec6e38e9d01160b9486d81eb1b46152c086851d18c207061bd919e816b07049038023094e08a423f80e101b61e0421d82f5010a018c3b08763016a436c0f58031021a0464145861f22b6025c41982e5112e39146cd8d730f7e147494f40b58382481c01184a7045211fc06a80db0f0210ec17a875f1b760b9405a809708c2118c233861f1b8634fc36780571071070601184a70452128423f80db0f0210ec17a80850ec21d8c0e08e2b1076371c74e82e901161fd20e0c023094e08a423f80db05ea02143b0875f0ec6070486d81eb00620ae40e482e505d2387a0e4c39f011a1e0421d82f500c61d7c04b80cb0c3e1ebc36788a70dd620c40e483e28383008c253822908fe1e0421d82f50ebe36e417480970c3e189c36786eb1ba106f63c0843b05ea008c04287610ec606f46df8091221a07ac0128119039a008c3848dbf0ec21d8c048808503d604646bb818703d2079c031847f0942129c2528e611cce275472f41bd8f0210ec17a8023010a1d843b181c1037a265e6e48807812244340f58025023207364ee80e8837b1e0421d81c1004602143b08763037a07344ce8dc5012244340f58d5d023227720e6c75f05ea1e0421d81c10dae187c0e682e5051a008c0f380630ec21d8c21a9069100e02440478db91b8e11e42408437132e0dfc72c48078ebe1d843c0843b038210d48348071037a0bd436986d70c3e0734172808b004602140318e4d0452399406587ab116a210c4038e2f1c55201e36c87810876008c0f38437096106f63af82f50f0210ec0e086d30db21b5c30f81cd05ca022c01180630ec20f742418435037a08a406588070f561ebc45a88a7108620c490c84b11b9a3a74230809108b510ee07980f71bd9070601184a704521294250847f01c2036c0e682e501161e0417a808500c61d843b180cb0f5e229c3de81c1133210ec6e4829521b607ac6d2810d0232147494f8d829333008c04287610ec637143d6c1eb006242fa21dc023010a018c3b08763100e371c74e90db03d6368c08681190a3a4a7c6bf41c1839a022c1728023094e08a423f80630196) (ReplayFast.packedGroup 6 0x5ee036817a8c2b1ca430a461d8e52187230cc7290c31186e394861a8a231cac288450d8e561432284c72b0a11143e395850e8d231d7c34846958ebe1a52346c75f0d190d0e3968342868f1cb41a347578e4e1d5a3adc7270eb50dde3b1837686e71d8c1b9436f8ec60dba0f2c09103c9078e04881e28b4f1d842d3404588620112011c02322a91efe396905a8f7301bc80d47af804634ca3d1c0231a591e860118d288f1f008c692471b8046343a35dc0231a6118a618091cc80eb37c403a407d8bb601f22dcc605006d10ee3be8768887315c43a3875487f70b7c07c830687bf012c03591b8852b01c41fd4273a26e207a0f4c5cd0b9e13b42d241cb90de208a0dec0f524dd021617480670426499c04290dc826b48443f840cb869e43f2042c7ed114e207a022d1e524424794179808d0ebe1d8c1c580e5040e088c1138085240616e4139820105760c64369828f008a04d406583df03cd032e8f282f30ec60e2c072875f010a09cc18c86d3011a081c1118227240616e415d8045026a0a3c06587a0808b008c0228d0e819747941798763071603943af808504e60c64369828f0b7208041138223004640e421b8295026a1e8c0f480cb1b720d3c6c740cb838618a2042c08501961d843af8b5e826b1c64388864b081e194a077c0231a1e0d3c68e40cb810a079c8f282f30ec60e2c1118135044e081c86c858d1bea38c4722818d05c60d3c87a91fa810b479417987630716089c111820701ae032c0778085037a10e49484085a3ca0bcc3b1838b01ae081c11180cb01de012c11390c90ec21c4438d91b9039607fc0d6854508720a3c042843b0d02387c721834f0a2e30da21cc04b23ca0bcc3b1838b01ca035c863875f0f0210d4369840306321eba0e5c2f30ec60e2c06b82070446032c07290c70ec21d7c8bd83190da60a3c04286811c3e0d3c58841bd826a081c072808d0ebe10e42c68df51c62391421d82e3047e1e0436b8ea70c3e06f2077d1e505e61d8c1c58223026a089c10380e50ebe072c6dc8db31b9a36ec9488d3f05c61e3c36b80ef0d75072e8f282010f720bcc3b1838b01ae081c11180cb044e03943b087650ebe072c3408ebd0f021b4c2f583190f7e2ab41498a9a8f7f1c4438d91c10f8a35ac3df81ad0a89072e0e58dda8f8b37d40f88d608f7f1d8445d8293176a1ef62d78bb08f73479417987630716089c111843721b216346fa8e31087635841a7878103e211e455540cb8046343c68e834f019518a621b8a8687bf1d843af83df0c521d7c0e18e6d15a118a63af87630c510f7e1ef86b119b91ede41288408f431abc1ef4799809e41aa041c04d0105072e3b087991a95026e2628474808b008c6888d15207234646848113008a07c4077809b03961e843d8c8b50f89032e0118d1d1a3e0b8c34080cb1a650a5614a84788f17005c3c587f0887710ec72247af88ea02ca09ac06500ce3662065c08d00ce008c3af876305ea1e0469381350902032c3d788a70fda1ec41408239047e0ae468f47b185ea008c3af861f0d9e1b5c37584a51a62189c69147ad894e35723d5c24104d91ea61fb85468f1346f414e4709812640ca35dc61f1cb111960d1823488bf0bec36b445b8946194a21dc6811d710df60338dd8852b105423d428b8f62032a114c5830bd907a60f486b5232d07ae084849701d107a63b0875f1882314c21b8c24839304240e0c49901d1027e907809e837b03ec87241358046345407d8d268107069c0414023a2321ea401140b58dc612c2042c37d1b5d01de26785ec8047475401181e7010a018c3b0875f0ec601dc05a8dbf0e1238dc04881eb03d200cc08c8d77030e04d404582e70d02398422f847f092a127c21d8e670432434a09ac0b5105a0bbc71c40b580ee02143b0875f016a04d490382f1052a119414584ab012a116c22f91151ab904d605a8023010a1d843af8763038204d404a906908be371401981ea826b070403b91eb016a008c0f3808500c61d843b181bd0122436c88681eb052a07b4086811905de07242e8851304521aec3408e2b1d02368c6bf823f0a560d4401e81871d3205bc3dc87bf116a225c3db87ef026a0a0427d86251ce6100474f46bba1b638f46cd82170d7508a60318daf1c9638d410b835121ea1f1a0e4c2ef004608a40e486bb0ed61fa235dc7610ec6024404281eb0232043486d802303ce018c046848d0d02387c6b98d9b030e0d440b587bf112e1ec406580f31bb5072601182290ec21d8c048808503d6046408690db00c6392c75c87c7011648b43df88970f621aec06541bd804602146e28dd3051601c404982ef1a8a06f20e0c07723d602d4011808500c61d843af87630382174428981c90862025422f803500660e6485b8dd31b72463c24883eb106a21bc3f891f30046018c8ae8dba839302d43b080850382174428985cd07ba01dc8f587110e36072486d8e5c83930f748a2802300c6374c6dc8dc7051618ac1cf920307d636dc41a823b2425070603b80b5004602143b0875f0392025422f8033216e07020e4c07707ba47ac05a802303ce02148a281c9052a0bbc954808b248e1d843b18091010a07ac08690db004608a46d78a691c6a0d448cf86bb81e637ea14ac7610ec6201a145c023252102d605a828b01ce038403b9207052a119233ec08b233d119601181e7010a))) (q (ReplayFast.packedGroup 6 0xbc418f5039820202ca2dbc5b70d6e1db2813d0270ee140ce5828b070cba2bfa815d02b072d40c62c387d88ebb16143ae502b9a6617b280dc4db0a9e13fa75bc4db1d6d3e8e26d854f0b5e429c27f4ebd8bbe3ae643788c49d6f153c8ee84ff10a62302759c14506853ab60a683429d571dcc3ab4ea789da16820b0c11903c5056e0b0801d02b53a861e486149d3b0f1c2884e99876613f274ac71f0c293a4627390b29d1b139c2844e89898617b2742c7770ed13a063b987689cff040c0594e7b8e42186a73bc747212939ce2d685de9ce3139c2854e6d8efa17b2735c32d06e9399e273850e9ccb19c430a4e63865a0d12730c0ad0409397e196834280ef1de403b4e5d89ca142a72dc5770a1139661e9861a9caf1df472ac72d0ed1394e2fc868c9ca31df41c94e4f889a167a726c5730a89392e43a85dc9c8b076c2d04e438bfa00da71fc4dd1c7b218c42984fe9c770f2423e4e398ef61da271bc1510a1d38d62fe85fb006d38c62ad84ff0256081218dc4e70b3d0c4e189831a9c5b1c1c3b44e2b826607e2714c319072d389640987d09c471ca43b44e2185521a3a70fc2a906dd38661548e15865a0dba706c32506d1382e12182b29c0f13742ca4e0585f20db48ec4dff80ce20d48b290f122da003413d4dfb811a12344384df9803a09a26fac057016137c645c8c75074611f26f6cd931f4537a68c9882e9bcf0e7c6f1c3e51bbf269c03c489b80ca147444d906102e5377616f83849bb71cb4394826e9bb301046e8c0f500f137362ff868c9b931d640e583849b8701041f28dbf934e493a6dec04b016136de17a86ed09361b426d9c5c309da167a6d7c21d023e078a6d6c0d501a631846d4c5ff0da5369e36f86230d7936961a6816a9b47160c2f34da18e4a415c01b85fb04e1367e10b835102d5367630983db082e142a6cdc179030214b40dc4d9984d609b419783429b2f1d3c3314d9383c6442c093859e9b1f0af411e8aaa9b07022403382e9042643ca6bfc03f00f116e630385b88c7f18fc32187249afb0d444114d77906e0f8a3c4c08b05ca0d843c44d73a1f209ea6b8c41f036535a618f8d658ef60e4a6b0c4a305293566036822301d1355e3ca91131a8535463cf883b0969353611281789a9717e430a4d4985ea1bac18f4d45884606ca6a1c34b037d29a653487da9a7f162c0e74d3b871203a2699c2f3044e0722684c2271a1134c61c687689a5b1b5436985ff0d2534a62b284e52165349e2ed84ae9a4b0e6c1f14d238d8203a268fc8250fe5347608b81808c53088c036862880eb00ec0f880749a3309ec68ac01507c934462538c609a1f0b7431286e10d793426180904e99bf17e43494cb7869e207a634cf6d08363d92377c6ef0ed1319e16e86250dc2419413d4c658a3a05ca630c3010da9316e838826898a7144c30f82949883189c61bc39b07c9309624b82949773088c5d8c11702f12d4e26786fc96430c04557c4a501d12ab626286fc95570b6c89f8298953706fc880881e951b21743824a87a212207a542d1a90f4d29a68d4924e93bb08240f7803d00e911ce08184730165275e0cd924e93ab0c1c49a8802874f40f403c43a5874e0e94392499da49e43ec40f499b8316207a4ccc1830f4d265e8b083e4926b46a403c407d80c601f204fc087013d22f603390e48467019c11940978912025a3fbc2dd0fed22ee0349128916f082c87148b5811647e2457c0f7095d229e2429234914b0b7c18648a3811a4a3a44fc08d18c912ce17484b2913b01a48d9489b8916456244cc08723fd225e3b1906e83d701c40f5489384164a22446c20b24b1221e2418d58910b0b8c8c348818e4e410a03cc06300f101ee031807a84f3019c13c429981160a620e7c089039d0f9e03483e687cb01a41f2443f811a10fa1f1c06907c50fae03483ea87d301a41f4427d80ce09f2140c067050109ee033827a84ff019c13f417380ca05ca0b6c06502d905be032816e82e301940b8416b80ca05aa21ec08d087911060468440813b021c04e429d81160a72221c08d08850a6e045829a88731c9c21c408380da020a43fc8af114521ee457887e90b722bc42d4017914e005a43cc8a7110921c645a90d4904f22d4449481d904e20723eac8270fa921be43d887890cf21ec433485d90f6217242ac87b10a921b644e888c909b22744404787917a1e1a412c82511352106412887090772094426483990de2262418c86f110d204643788108fcf21bc3f3482d912e21b23eec8970fb91e0e45b8782905322dc41447e3916e1f8a382c8a50e091e1e44f8704802f1e1c00b47838f06005a03ac0f300c601d2411c36104260b941c241bf80ce06fa40fc11300ca4482403c06f217d1fd63a390b08fe3024c83d47ed812641f23aec7270eb91fa63939048867f016419f47d98e4e412a22bc09508ad02de04780b68167023c05946178e52185a1a2c72d06891f1e037902a850701bc1414459812a116222ec09508b91a3e3af868e850f01bc143428580de0a12144c06f05110ae604982b88563024c15842b381260aca15ac09305691f160499030856f024c15b43718ec60dc23aac7270ea9142e395850a8b431d842d046938ebe1a4a2d1c7610b4516963b085a48b3f1d842cf417980da05e20bfc06d02fd060603681808163023c05840af811e02ba0bec06d02f9) (q (ReplayFast.packedGroup 6 0x36a246fc54d11be235c3bb839306f242848bec8c510de17728b9d1732105422e291908b09f945ee469891d02ce24428bcc2631cf739ec83351779222234c1a9890ca2eb17dc327517390ae21ca8b7c4db22de422c841516f8262406a8b3d0e1003e0a0a8b1c79b10664a0c1f151618d121a2c3244ddd841a37728afc2dd1179032e0c880caa2bb22ec13d51598476455e175827aa2ab14240ae5153895e24d649a8846a2a317fc34a514f8c7a43ca8a4c6c90bfe19228a3c0d501a61b5a8a2c47122870e8c22b45998b3242d28a0d0af050544fe2c681cea26b08440898172a2670ebc392512f8b361522896c2e3050144a609185370301449e2228db2860b0234340823f117a09ec44287f3060a209435e512587b2016430d4ab3899617aa507c4a10d0a0ebc22c48f391e64494507813115654496096813314a923ce5188aa1025e2f9a475d12511d604c44795125825e04b44ac512380de0a1401680e8a2431d8c3b451198e661d42612c42b184a10ba7f6c57b21652226444876c851f1d7c14783010d9d3fae10081ff00a602ca7e2c44d08f53b9e2fb8ee69f1f0cc40a083449f1716b42c74f1b815a0b4a742c3bf07a200da05bc057016d24564c48915124f1c9c742491f8d6a18ba48ac8f11326245433b8f9f0656250a48ac8f1132624fc48a80d9005a0a0c478899300ea02540498913123e337c34f892a923f24c406d80d9126e1b443568f97069e3f7248ac8f1132619547e289151f4a24fc48f8942922b23c44c9893f1f8a245448fc65b126124567e2865501b2245403a80db01ae250c48989310eee1d1c78d891f07161b5c1bd86b111023e3c7c589269f8b23c44c98fc50e8a24fc7f589429f8b23c44c9893f11e23f147f5c65d12563e7c1954fc58caa3e944a14faf8e8a3e963bb87569f4300ec04f4f9f811e024c13182d49f371ddc2bf90949ae735cc03c4f8b81b6035c28985af0b9e0d347f64f47909e3cbe42b85229e37025404987130d253c56097897c9dcf19a430a4ead92f604cc4834e778e8a1d5a6f6cf8b069e3f126f3c777072528160b38f7f033e3b4a4f7c02d050527ae2b88e7693a7215438248f78d5223da4decead029a1c8c4d8c57d0a15242e355876e91e3242c47886a7125526ae398875093531c8483348f1812a024c66f88f09293025404986a50d36252466f894c9327023c049831905a526363a487a88ac7158c72e498981b2035c4c2c38b23c923de04a80930d3a1a9c47b498189ba13fa4adc0950122256a4bec4db0aa613fa4b1c74302ce154c0978523211613fa4adc4e70b4901d603a802b01ae05e40c08575128525563378754929f376c16a48fb8912379a47bc9ab19be26a2478c69d126d23b64768a050d462532476c6970d3a253a474c65d127d0cae4898355121d01d601580d702f201d42b9818080eb035c015818112c6248c06b8075222a245406c832b0efa17b41c588ed11d2023c04881c306f63c547cd48ed80ee130c4c986a112f90cae06b802b030201d472e9115122a036c06c8095012223c41958765071607a447688fb11ee156c1bd85ad1fd523b604980950ef6036c06c8d2d0d2202440e1895b137a25544f7837b11d925561bd895491e323c488c81c312b50cae06b802b03023974195495b811e02444c08f4686570cac493808f012223a48e0832703860d9440b885306aa261472a895a930b023c04884dd0ab613fc4c0cf9f03ea3c6a03ac0d701b20e2c1c9802b01ae06044b1807513021df44e94981a22a24544c089850efa23ea4c2c0db01b20254049809103861dec3be89ef1a5a1a441bd88ed13d526063be898891db1abc7d240758056035c0bc81a7025606044b19115122a23b40a6807511e226044c281c309ba156c27f884f10be23e62d6859080eb174c4b1808f012201d44d8837b11f23e847d781f11e5d258e04a809109da169203ac18306f6023c4aa81c5038623dc2ad8faf1e5e01d477349558ba602548f280db01ae02447d08f9b0bae07a46f648ed8ba602548f2802b01ae445448a818101b6006c048815f09ca16944c6895512c623b40e181e906f616b46f6498d81ae00ac0c091150036057c272850906aa0f1c1e6897d0d4a26324d8c9b10ab6274a4dec9bd0ab627aa88cc9810ab6262288ac08f22230244100510d811e02440fe510790fe230284bc0d9019a0c7a7a1c6ed072d15d63a38575212d3c567a181f51e29441687d816aa2070bc487950ff80ae02ca87ec7670eca093e12782510e4943e63b3876506661c941288374a1ef21d42ef50f581160b6c3ac50f384820a12872c5cf01a2135a3d9c489073e0fac3d98442a1c712341cf862b07d5437631583e8a1b7044c72450d99d4e31d27f8c2e9043645b27dac26102920d1a0c9c19302e13ece7d985d50bb63ed27d9cff10bb23eca86ac101059202ca868c21f06da078a867c7390edd432e17782c704860ac2864d1d1115141f6036907ca18313b472250bfa0ca03a40488374a16f119c2318f009b7f36fc1f150b19e12064c77850a7915a164283ec0710a85377e2418ddf07d141ee3408d8ea0df01640ae506b8c8e0a12832c09305f203a2830c68f20d1416e08781131de539260328e48a09f035406986d2a0970c5c05382d2a0930b6c11e82bd0531411e248862307c9410e10e811f030141061b687eca07b) (ReplayFast.packedGroup 6 0x1bc0368d4f1a6a34e46a3813306a223ba01dc07100de01b403580610e4e11848d781871a0e23ac01d81331a37270c1aa897e807701bc036806b007623bc6908d1b06a23432683cd871b0235d46b78d0b090a03c410d82e91f41061e6a78d071a6a35546ad8d5f1a72351c10d818701ee123c087851d05d239228d7c72912cd0b2622280a7059133a634b869919d13d4615081df01d127964f2869913cd37ce7a885d50bb637ca8d3c2f921a2087c01280e89eeb1a5c34c8ca6994b32bc4ffc69f194927465f3869917d5240648089ff13a204cc35a85af1ee9469635a8c149fdf2f748e98bd49403341434f8cfa93f31ac42d790ba93eb27d434b869913f127d64fa869f14013ece17d86d29f631bf47b7c6fb05f619ac36b4f559ea23a8a164c2c91ede00940ee9065071d303e2a68c0f0baa176c7d984fb1ea9303e6078fef0bae3ec27b7c2c921a20e3a7a8cdef0bb23aba607c4fb1ede175c7a84c0da34a303434b8c0ea34b1a7c34c8c1692cf259c34c896aa2a703dc8a94d9d80ba36726cdc2251b351e26109878880fb03dc03e51a181ee47028c7c4a1235d26ce24789b2a2c703dc8b1443381fa10ca7f8c0671fe1439624c90e49bbf03dc6ef489b8432226a6d3c4911b4d06f616e81bc812f03dc04b47f781ea1fda4ebc03d13ad459e1789166a27f085489f50dd892243724b1c4db12c53696084922896a7085c6d249dd8ef22d4a0cbc19713b922d617288b4914f03ec45348a581f2229244fc489113d2276173889ca23701748df443d890210f281ec2f1234d38a611091a49ba708848c74dc78ef638a23bfc2230efd3716082903c9b770bfc83548818eea22026dcc0890ebe1d840468dc720d237140458dbb240e36e488d8dd30e321c4490049858ec6037c06e89848b3308842cc46338c6646824a4c6a912911f1617b87c493131d8c4c45203a40602cc00f80210566039c22c52198c56457290ac1db0b45484e0ed92118b421c8c1ba520f8112022c706520381a60354159803508b148063158653125d47fe25685dca3fb0db41ca51fb8402040c7f551b983b646e28fcc13112f947ce2b28508a3e315cc2a151ef85e20a2270ece1d0006003c6df51ed84820a1a8f5c7210c9d47a62fc8616a3c7062c77151d5873601041a791d50f2a445c88983e5019209fa8f0d0fb249d477e1968370a3b70e6c1f34d1d82fe34740dc43fb857a0fea8ebc4a105f61a24368515d936e45728eac19100f5474625382270b9944b611f912ca39f01640af4cf78cba196c67b51c9975a1a8c6574ec39e6e3b440c48ec8832b3cdc0ca819d1d85470e1ba82c7112d22660998eb6807700ec44c4599824e16628e0c5db096936f607f8dbca37f0b1c30991bd848609b28dcc4e70b4105861108160a1771cc485d876ca36b1dec37d4d899b0e36247ba87690ef61b4a21ec39d08c610f28d9c375071546be34490d88fe309243f851ad85d20d2c11951ab833e03cc92751a78c6e0a221dbc0490c1a0eda8d2c49f0b3617328d1c60508961a32367c6490e920602366c6cd01ce1b3a8d0c7130e161c6438f90af23330bc4142511da23a073a8b8c057015d271e044811304220a424d9c08900d2145410a91711a4926be4e389b30aaa26ba4e3c55b0aa2271a8abc62b22ad465e38687070a95465626e84fca32717842c585c8a31f166c0f2518d8432462e28e816ca30f1c5428551838c2a45fe38f850ea2f70d4444650db8bee1852845c23b04f1420e038806d0e3e1c4c2a54ffd8e461c5c2a54ff7847e22f27cec2e323053e560c7820b04693e4e01280190e5a1cac0ae478f808a1e3a7c8c83322ca417c8b6800b02d93c862fb86169ddf1c7c38985469dd31b743f54ee385d243a2328c77b2241193632887130c993b361058ef09bd337a47ce81f31e4137a60fa81ef1e31378e398876c9b5311343464a8d815a11f24e5c21121b526de00a80071bc5263e23083da91bf010492783b710521e5a1a4cff70b0e0d24469472f80da01ac7c943499fee15ec39788df0ce63fdc2b8866d123a246449284db123a2444494892d0e86420c2f883491519237e7fb857111bd02766f4809c91bf060c037806d00d6237c8bd8ecc91bf01bc0368191033e3de2397c7771fee237c255807100d615c42bd842907663fdc2a6806d0eae1cbc3a28ffd1dd23b8c6d4898f0c4e06447ca498f931e26dc4e584db02ce422a6d4c06d00d63b4c777834f1b513ba6038806d00d63ba40c88f90a02f1d1c7d2500d89b613f27fbc8df095601c40358ff70859370e1cd8dc29fb3038406e807100da173c7ec85cc9ffb038406e87470b9d237e46f87d91fef19d4339893b0d3e24a27ecc4ed0a8d3b2e0ca8eca9f273cdc7c981991fa306347614f9380da3cdc0358ec59d9606247624f37833e066c0c88f369ddb0a0488081729b53189c4c748df9fb21dcc46f80dd01c215c42e78ee31dda01c46d48ff71f263d0c7e84ff781ba03842e7806d00d63fda7ecc8df01ba03842b885cf1dda01b40358fd91b523fde4c78a0513953b8e037806d00d63b8c0c88f869fb3038406f807100de187c36a8fcb9fa23f647e586231fb53f467e88ffd0c4a3ffa7e8c6270c56405a7c9c07100de40347fb86271fa13bb6036806b083a3e4c0c88eec91bf161c46f4da981c2037c038806f0e8a1d5c32786510ee6)))) (q (q (ReplayFast.packedGroup 6 0x80247ec02701be0ae214fc1d903aa2af414f82ef11fa27b255ec2b901d2090c4e9c31705ad26fe056899183b6080247ec05905ad03b63bd8390807700ec2d0870d0e3e13d41c680ed13a62af44c8460f8c1e2faa076c03b071a168427a871f0e1a3a9c2248761012a03b45ea89d3137e23f2341c5f50d6a1a0a47ec43b0d3223f434b8c7106f6314233dc67b0ed92f564e98bd49867090c30d4bd5957a30324e9c77b13fd03b601d838d0b4213d438f87150e1a136475380ed17aa1d8421d877b0eee274c55ec449012a26fe47789bf13d9274e2228fb31a3631244e986530c96101c200847c93a730cc39d8abd026631cc42a8cab140233dc63b832513a52af6563854f1579312661984451f66346c224809508e211bc055815f13da0a7c624864b0caa32ac42a8c73026629da655c8b3140215444d54c49986631240998ac7181e2af2624c73b18920c944e98c7310aa22cc500855119ee1d42639d01b09fe154467949d399e233e467f901b0be2274a624cc6d18ee31cc2d786b11b1130ce665869f19892f5638689ff8ec21da24f6c2b901be00da4f3c4c30b0217924e6cd59036503b627a871f0e1a11243b087690ef603b412189f9181926fe12189f8871b168427a87230e3e1c543868ea70ec20dc43b48bd508760e324dcc6af2179240634c8d78871b0a9415084450ef63ecc3bd8449012a0e344808f7511de00dc34b89be920332bc4dc803711de27fa1c6c77b06f211142248095071a23f4477815f006e01bc03886530d2e24044f648fd8d3233a447e8eb702661a5c56548fd8d321a5c663438d86f223f41c6803692cf017423e438d81560e241c68967217d23f64f389b911fa22644e64bd58ec2168438687690e460dc415282a109ea3a9c5ea40ed812a03b401b88ef18192f562248445012a0e241c68181186600645ea48c391861dba619c15f006e01ac3978f6e97ab03a4055896785ae013c263810a91df0f5c475c2650c35027e2628671079210a201dc03b0efa027a076c96b0d2e25c204fc0ed11d630cc4778761088a2f5404a8967234e3ecc04f843a988f130c2f5409f8e52311c04f8c4902663dd2623c72914ee311c624813313fd31266c38d750ed6362a623cc7718ae32bc1bd81331ae923ae3b08769088a02545598f5111d61ca44fa48eb89920c644754bed8d62433a5eac4c90bd503b604a844501da348255fc319236903b62228761012a1da48d78ab31ea100ee01d80ed157e1dec3bb83690d2e33d41aa8c48957f301c3bd8ab18d2e3022470c445089202544708ab113ce1dec34b89ec95630a940f08dd7006e0f5c23e49e588fa017416b48e18ef62382076c03b0ec203b471189e493f30f2430d49e5812a11144b391a71a8e23866748ce70d3e33c2448c35518890da667982c986aa311a076c7610ed200ec2228095059203b46aa42c9854a078401d82c90892025423e80ed079600da076c72913c900ee164859d088a112401d88e108da34e46d78d1b06d203b42628ee717aa475c14a877711221a5c6568c97196616bc35a8cc11ffe3f6c31390ba912332bc6588cab192a196c2aa89f88c1f1a5c5f640ed86d234e461988ef012a11144b391a71b5e2384236859d0892183c2628ee723ae1ddc5ea82951122333c7738d1b01da1a5c55f8acf1562136c39d85f5064a1ad42d7887f11821db2076c13301d9333e2ad854f0d2e333a448cee71122342c55ecad115a62b3455e85af1b03196c35890ba9a1722440998d1b01db03b46c0861c81db108420e8ec91ee63c247ad8f631e7a3dc47a98f6900c603b4174820d0316124c28e8e1c97ab342c3898615080e10742a148918a9a156c2a78ccd0a86413420386148c1f0da469c88e108da06ec1468431098a3b9c307869717be305435a85f50d06224440e91d317ad183e0dd8bdd182e304c3bb8c190ab61ccc32d8751115620545ea43699a7223842628991051a30341b486990eee1a5c67e835518a10da60dd8a7702661ddc500855b0c1e1a7c1b4460f86aa313a1b4ccf918ee0c941b48817101a214c19e860f0a052f561b4832717a93dbe0d788d49baf0a940f08f51006e042413282d69b030b1c1c74d798d2e33f269cc8e1088a02542638f51003223bc036806b1a7135562638f5091c311f447083c90ef626467ba8ca491c3238423e83c9132129de564869f15a129d617d86f8932335543bb877b186623bc6d783b3037629dc6ad8d790d32027c34b8991045a29d26bcca011adf0d546afc3591431356e0d98419035d29de2a6855b0aba06cc53b869914f935563bd8c0c91c311f41e488e09a7306bc8bb49918266140c84981f691c7281c1aa899091c30a940f0847d089202541e588ef006e01b4035872f035e238c34c88e0807700ec69c4d4f85f61bda6a3c319072134e604a84451a43259c8d383929a0f10746834d1b84920bdc15c4d0b9bae152a683c4050c9930ce00f801d0572038c0f1496781a6034415c803103c524161aa8c3291df04640af48eb9ede2ab201dc2c9088a11243b08095057607841b682a50ed200ec7a88037098e061e1e5847c813f1a5c030c6991595011e6fb8eb50bb23aa201dc7290e4e118400c815f007611b44b38d1b00e201bc03580610e4e061c0238133120a0d5447740479b0e35d46bc8d6f1af6342c10d804705d2123c076809e830f) (q (ReplayFast.packedGroup 6 0x29de63a849508f9281e2da8cbe93db177c839875093b3186c165847c93a316d485d496f8b5e32d2447c01d004207940728c7486cf0f5471b41ad8266331201dc03b035a02b41b3888e920b02b4447c4e1111e42d4100488f806200cc15c80e718e9138607180e509c122264308e4a90d323146c54817806600840ae480b804209ba280c0ad012a0c643bd8abd13da0e521b3c1ad00763484164c36710160a841648697168d0b26056862f102e10c41648697015a137c5b5436790160d9c3b189270d2e32ca1b3c80b05421d8c056862f051a10c4493881710d22d8c34b8cf506ce1402434c763124e2402405c80b05422d14056862f102e10c45af84df16d118be014862e90171d8c4058869124e32c2434c2a1054a41a4434486d8e4e1dd43b4486989ba1d8c05680950862249c6828a07102e33cc2d68d1d10c6219c42988c51b16340440d8a070a9a15742a78a7d199a47c43a48e6102ea15040a1881d89de00da405c92719c5079e150880b0632079c55e802918e9206e1b384fe90331a5c60d4817812a1df455982010bd6074c89c480b815a02542508c7500520e8c54684cd01d21ebe0e982008f171d8c341c7291c7118be0708c7489bf137468e886310a638c21b3c12b1cc1079e056809506322afc55e846d099a31240e980e8835b00ec26f9069051a10c40f38701035a0b241b3878b0c5e1a5c54a462f8d2e19543398b2b0386383440b88191036203c43688671c0e165465984d909c626ac3418c970a9a32b42c9c7490a810d9e34c8697194e2b2c1b38c7085931a5c5b041ad8076137c0f387010862202c0d68ab715a229dc3c5867315a60b24115c77d188d06b6380822b1a3641a41468431103a1e2c0d681c31c1a206c4338e070b2a164c65784d909c616b464a8ca10f5e241431747af8ada1e963a38540835b1ca463b8c5f026619cc63c8ec918da1df421d87110e32194c3d28d8d0f5e056c0d685e8903b20740e18e0d1036219c7038ca4903b31dc34f8c6e901700ec5af47018456131455f43678386381c8488e0c8457128417d84e083cf137c01d83671016183c01d84df06ce202c3948d1b20d20a3421884610e02336c55381e7103a08ac43483c90bee186c12182b905f6194c388843a83cf2a9c3948bdd17fa2fac0e181e70875202e338878b8f160ae40738c75075e0e8c30a47019a3641a414684310e02202c553881d10d21d14333917490d31a5c60a8bdf0d06070c44788671c0d207634b8bfe90171dcc337878b05720bbc6a7478b84a2090c30b470197ba2ff45528701038621a440e8fee86cf0a3421889d106ce1a645ed8bfb1542070c7038869103a474c5e94367981a2f745fe8aa50e02070c434881d06ce0de4639470197ba2ff455281c31c0d138615c803518e9137e690803b15921d8c26f84e10d2e2d12317c69719611386394843109c210ec65144e1995e0a342db888889bf25bc690803b1d4e2b2414688c3158a1a5c3948763086210ec164c5b709be137416484e109fe04cc5638acd0b5a3602270c84f10aa217c4598d1d159e33b2164c55b0591137e39889d91586335466e81330ab61ac432d8ce9159e22ac458880b10a2213427f85030e021c0c26f84e10c5e0cf4174834b0476422c024878a959f196c88c4ac58e521d8c2188ad5087633940998ac5111616dc5674ce58b6e2d8426e888b19de156c71e8d1c95ab1d8c79e843b19e1230e3b1828d0862230c34b8ce30e522b5421d8cf298131c7c389854095ab16b468e88670b6e23146c58d0091871ca43b184311a0a339456a81330a0210ec67a488b8e721ad4341886510da0de4461486589ba17d439c86831116223c43f886706423a04703450189ba3474431886510a621b4280868307663b9c681496f9a422a9c4b7860e954f2a9c34b8aa492df10c46908ea700762b2466d87290ec6118471f843b045516de1e48ee684571a5c6048bff12de1cc42ad85ad1a3a219c43088c510ea378c2db85df0bba1ae4115822f230138fe21887290ec610ec5f54ce98d62196c85e4ccf843a047c0f24beb97d6333c1d98ee699b7306c34b8c18998b4064847901a95933a9c690803b086201843be8c4700c10da625086d280c330341b48f7519d21a5c030813312021a642ad8e3f19b50da61b4890519610da61b48f3d1ea62b0c5698cc515913d4e099869f14023b2466c4f3d99c235d46828ec99a3a13742ad8e3c998b1cc42ad865d19893a9e3bb8dae9d0306ec1b84d798cce17dc6bc4e3f9c7e34726ebc66721b536be3b18d558e4e1da264dc697111335546568c9b0e721a0c2d6888897d7301c60b8beb17fa304c2d68d1d115a362e39c86b10ed9362643090189b0f1d1c2b885409af31d143244d7595a204cc6574d558d5e1ad46564d478d5e4692690c03b17a933163a884dd1989347626e8f8a9a1713747c5855b211a26aa67bc037066a13c43924ccf97fa301c60c84dd0ab63e2c84784fc998f1bbc23e4cc5a11a3e2a406c80d10c533063938e80940b16d45024cab8ef217aa5eac2a1012a1dec18c8abd18ea00a41d191fd17aa3122639c77b1a8d31263b18e3908fa1c3c2668d3b06e12f5618c8abd0ec6025405380e91c720e243878370957b12f425091b480770a7c01d49bf9a3a06da14fc9bf088a112404a88fd015a398414f820093db23f417c8abd043e) (ReplayFast.packedGroup 6 0x464072849506ce07925fdc053015d25be2d6896e97d7139c7f647a58ace1e925f3c5b50b5a330a1b3c09506ce00dc1d1847d17c707ec2874be186ea0dc417c82b297bf0d6451f4bdd86aa2c5a5edc35516292f562da8cbc974b1c841b74b8980762e1e39586508ccb17dc33286149173139c02e80590a1d00ee01d8b451d4e22e247ac6751d5522e63c588b889bf137c15948b9807623d445c88e295930acc518c38906dd22e601d8355117123d601d869917cd22e634c8c3083cf2b243a8406186ae28c201dc8f50076079c2708caa807701840f3803b0f1622e226fc5fd18650ce639884dd086234746858ec909be218c32a833908e221fc2f78614917310c43bd88b9170e2f343538cfa970f2e1c67386a7177d2e1e3988d1d0b5a156c685886710c21954462887511a31db446885dc91732eec3538cd880c323d4030467b8ef24482270c495170d0186030886500c2079c45c8495195501863c581e700762704030869915a50186218869916b6224426e87311a3a16b476488670672231433d87048077079c3bd831909c222e4030803b1e352e1e26488b895ab2eec7648bbe95a71a745e34acd8e0e1c2c32440b993d202e255ec51d1e15282608291669407133c6d149fb906220d24fbc5af0ed927d62ad8c049317187430b83d71c85238e34c8ca883cf371c0f388e3012a0e544c549e9a4121bf24f2d21f0df927860ed85a10e3e1c8c44b861b08e208024c5c763079219c44c586150c3a076c4efc721112d25563a3877312a9262e1e484c50ce211f430a91c70e42027c0388729079219c423e86150c3a1c7c38980551b41238e0f384451b8e02544e7898b11c6277c353876319822f324efc763198233ea471c77b0ca21c342d081df0e9a238c4ed498b93161a643bd8daf16e9262e6e381e7139e111404a877b0d32194438685a103be0d544c589dba10e0e5a4ecc355172d273e58189c18d321a745c349bb89921bd24dac74907ee15024b9c4c50cd61bd2468c4ab0d561bd2466c77b0de9230e38b8fa483cf371c0f388c308b2128424a877b1199079e6e381e711a1233e1d6913283cf371c0f388cf1186116424a84a1133e25cc4d1c69b0d3a2eaa4cfc7730cde1bd24b9c69d12e5264633285010c9a47d437c49738d360d545c648cf9b8e233a4b6c5510ab632f20f3c78b03cd230e01a80211185242e34e869b1705241632a890b0de9240e26786f491ff480c4c848f58e4e1dcc89048e1919e234246fc5d919cd234646886a70d4a2e9a468cbc30d523212467c6990d3a1a6c5d248cb979a1aa464748c797121aa45f148c3875e0e8c447c2690c35222e338861690cb1324655470180aa02c237dc69b0d32321a2f2cf4b1eb207c478745018bee199430b44e1892a128437d44259d0a18521cac4f503c216821c6c779099e17921b4c3b520190b263a48648853f0dac392422b8752127422c41e78d361a645f041ad884a014421640b989421b5a030c03b00c21d8c3bd8319157a1da463a870f00660dd4043c36f043e0792030c03b00c202542248445242207840ef808700d601c404f40878626021c12e82d080c300ec0304087862600dc05582d280c311143b180951c720c64825870d0e1e0b4416985a106de02ac0ef838701d2009c137403b80c200ec482808700c20b2401d40878076140403081e70075018614f803b8076018405c84e1221636e40438061007606b411580b900c21c0205cc0b90ec2021e01d8061035a1a0c4678369010e1a5c4e043698d2e240a043c089010e38ac3e886971026483c4d140b9807601840d6822b098a02e20d6c089010e25b447f89bb133e38ac712920e817300ec05c81ad04571a6434b89fa835b280c34f89f6817311143bd83191f6101861158763007610c4230838d00c2182439481ad08da1254237876918ea00cc01083af02be18542108cc711a202e41b48777072902e605c800f0112021c78b8ef31d82237c098812d11e90da6394846d08de1d8c24a8c75075e1854663828d08620db42db8865125d06b60d68061071a41a4150803b0112021c5ea836911163c6478e85b70112021c447892e911710c401d838d17aa234483480611d4e0e5414682cb08e225cc30e871f0e421c4c2fb865506e224bc4708379111615342a088c30ab615444e4488b91161ad485e89e0911f1ee43158f10824f0eb4093905918e906b61c6888f054a01844638c7520b2047c09388cb06da41a401d828d086206b471d8973859611c430d41ad8e2617dc2a5892f11a206b4432c8e10d2e2192470cc9b1369219643289de835b27a44ed88ff137606b44e748d192da233e34b8972919b19c437a48cb871a2f52463c3af074627621cac9e913b623fc4dd8a0902663b22030c38d0ec610c45ea892700c10e36152876300760224043809508920e340f083950e521da447082cb08e202ac30d80372106232c46888cd118e233c09981f92126406a1cac38d13ca11bc470836d088a025456689f51ea204241ca48e1871a34e447049e5871a07842228449054a025456989f5006e3d44055831713c92b4e1c68acd86da31ca565c46d092a142427484e718e92b266c488aa958f035463a4ac58e92194a561d01914c92afe09f8036956f351c85e4ab3982e30646748c12954f15f42844aa586aa2c6a550c9ab0b5a432253ec3551631))) (q (ReplayFast.packedGroup 6 0x225c30b460f89ba23e21fcc3f90d361a745d143f999061aa45df42038bfa17ec60241f7a3921a5c34e8bae814b41a42a0403b807625ac1e4861b18b602a402c8202807700ec0ed83f903ee029475043f9804202a41eb8a76814b00ec0fb80a50792186c906826906660dba052c3c901490ce61aa8b0c814b00ec05281f783ae074c0ed80910bfa17ec82c86ef180902961c381d303b6024439486510076186c13490c3004e00d453b80a503f603a460681f707f22b120fbc3790caa076c394865106ce12e423a8e291032183c0fb8339181e2f0240cc8190faa0d5458d8ce9162d183e3078c0f1782301a4b5c7210bfa2f820cac1951d8500ee01d81db12d6261c2e783c912e1261e06b8a9c92e31264222847492d7278490a4965893e173a01dc3c900750aae5e5836e84a7009c12982ab01d125161aa88d691b716bc8b7488f80da01ac0da44f7812200b45f0403b911e16dc27b83670b8e00ec3a5896b128a1a8c4b844f786ce16dc4478a7709ee02a455885890e9625ac4d1802500d601c44c3815d084e12ac134861b0e422f840dd872f11b6237446c854f12c92ac64478a7709ee16dc3a5896b134601ac036862f08ea06dc0d7841d03f618543908be0930f27c41aa8986911f00d401085fb111d25ae53b84f7011e02a44d18c04807700ec04d44f78e3e1c8c27b861b03ae225a1b3c3cd06cd25968fb85ab11110d9e1b384e712b646e40ed85090b4a2a7424f85650b9d0d9e1b3832d09bf054c1a1436786ce137c2a685090e3e19cc30a44df86ce137c32a85678af63a5428444df89be0d9c56a8763198225944b585670af619cc808496b8b5e16b45f8436791da0d9a377c5cd21050d9e1b384df0dde054c58289698d2e2c0a1b3c50f0e460d0c26f86ef0a220d9c4b2854d160a2c0c57d8af5177a2be24b2cab1180d2586181838e86cf1bbc4b083670c2a187439085fb12c90d9e3778acb12c225a428485b702a6054420e847508fa0d9c0fd874b1cb243e413449698e3e1c8c2748e5912cb225c0fd8a7692c3137c288850f221a153438f872309d213ac2db8e590c2a225c53b8655083a02a423a862f024e40d4121836f06f220665598ab71031255e82181ae8ddf171c26f86650dde19c430a861d0e3e1c842fe85fb0a1e225c22e813f02a2054c048803720b2037c4b0895712d625944b486d70b5a1ad421b90048ddf1bbc1b38b891cb20cb412f826702a6225c093850e86e70dc41b9809317953056048809306e530165e5803703ae2f825e5c333066a00da5e4c20501fe06c25dec4ad086e219a53bca7708f52e7e17782b289bf137c273895b2372076c2d2849f153a173c5cf91f297530d4c4724b9f87a62afe1d1845894830d5452045678b8e2b541ec83c50b8e13942d490530692159c285813f134600dc82c80d70b99268e3948763066617f439248ed89ca47ca433c5ab111240623a9cbcb0d361a7434b8ba889bf0f345e484df066e30544d187d50ea6216e42d8ce10d3a2ef242dc69710b51d4e39487630ed230140a88ad511da16b41a48abf0c2a186c3a982690a120ccc838824309b206ec0fd836f0b2211ec1bc88671796231434d869d23ba2e7a3eac7d50d3a1a5c5e749a38ec6330437788cb9346232a333c6670eb530563c58355182a1a7434b8b9a982b315c3518b98982716bc2aa917d1bc52f8e0a3857d0a211bbe394876320f211ec37786150c3a1c7c3908be3112d2afe38f85fd0bf62afc2874bc997921e2c5e049df8c2a277c30e4c0d8b6e1b32602c5110a1e1d4c74a4bc18d2e1a745e04bfd86aa2c4a5e4c78b17f92b5627285670a112b461e6866489bf025426f849f1c52173454ec0e3044e422226fc33709bd0ce619c8b8909be2a7434b8bae95971ca489044df86722e248dc8a9d1596137c34b869b17512b2e54e833917121a5c5e783551735137e394876307a60d9c3b486150ea62b2c284851108fa07ec26f4aa78b5e155485d4a9d8d3a0ce253dd05704d129061ac8a3c86cf1c7c1b348ff8cda3eba3f4c5870fd121a62d785dc86732e245be86a315d507de5c4833903ee41a42188bfd239223fc52086a317762f342d68d1d1bae219c4348bc8948335d46828ce1198a332c3398e951b0d23fe8e488ff0d462a740998ad491ff35d47648ce086730ce443ed21313c223fa19ccb8906721ca43b187690eee1f5668286a317990ce65c481f717fa1f545e591c90d460ce45dd47d5995e338419c8bca89bf1c7c39188970c3507de5c48bc3079a2e245e584df09ce143c0958509171246e42d08a41154e06ec0fb86a31fda2f320fbc54d1a0a2b440fb85670afe1f546658a7b10fa2e9e2d790ac83ef3414568857f03ee08b453d4aa789ce33cc7f68ba694832e245e183cd09be139c1aa8359154e29025d3cba719e1137e5c48a7d1786137c1e98bff8746117226fc4df17972f2c5d3c6a10d462e9a5e5cc8d0d522f2a26fc4df19c2216e3518bba8f4b13943d244df89be142442d86a30af62f3242dc57b1a09165642d886289bf18bc834872b012a10c426c87150e3e1c8c274861b0c2a31d407380d5092a128426f847d00aa02bc8119121048241c41b78653037607ec1bc85950a22219c3a988c51a0a2fb46804bfd99e21a8c5df4bc397fa1a8c34f8bc297fb33e43538bca86cf0f4c287862f0e4217f41d78be118ea) (q (ReplayFast.packedGroup 6 0xd6457b4ced8b5a42824e9c0a313a533ae047809508f5339e38a8717025102ce07f80b299cb17ec1e2861492af255c0fe4ce38b5217a2670c177036d33762fe825d0c2d336e1028201023241ba66bc05b02b931c65f38c7119ad33662fe888a83af00dc0eb8372991b099c6464ab7956e347266ac05904d133361e284e90a1d332e35f868e998f02440498374998b451c37c4caf812a32ba601c22706e107660ec8c0283d307a42d14cc385de0bd43474cbf843a05ea65ec243056d0d9e390824506cd32ee10e811f02f132d60188df89967080410291c523c932be1d18036995b05b4005887099530c6416b4ca7894a152a652c68105310eb61d68456903b01b41118123103a0602651c72306851dbe068876e99430c0436b4c9d8a3a272a64dc44908e932660ea85a0991b40d463d8c8c992f0e8463d4c85856e32147294c9582461c92646c13d068526a64d48616990b1a4c36182b09907185c39085fb0bfa0d1463ec13d006d31ee1978331006d11ce39889ab06f2409a02bc05708e531e611281b698ef0bfc142430585d60c12638c5af197531be7c78345065e00da0e8c1d103f931b658885ad1625317e8118037027e142a623c0ad08f12b2e0a2834694bb2b2c53185b514b931162d785ad169530fe0348e1c8237046c08e872493831cc44e04c07847e1e22601c4f50b410e1e1c38d3a97bf1d7c21d4ad39d222b4a5d7c353145d094e3b1803b04a61cac21d4b838a8e35342a04ad3878e130c85984e908ea41542f34a6b83b61692502cbf917b228d45028c0084af095c5774a558e2e4252129ca550d32094c532ca7d1605295634c8253065a3acc4eccb1906ae28aa42fc5b510bd24161aa8b8291232c341aa8af690db136c5a548638e6222ac45f89050ea1217e27190808b2b160c03b425384a61c3c01d84fd8ec610ea22ac56b1d11094e47082530076130c1dac77d08a9094e448886d04a6165434c8ccd191e338c26d83b50b6a13f4427885f0b2206ec52a4595807622443be81db13b1094e448886d193232c463e85f314aa06ec0ed8c9d04a616d48168863186a16545d78a591d662fba52ac03b0efa27665f083750402007c86a839690db00ec3b1886c912322445e6476d8e7624cc3b649c18e761cf461e489180761dd42c08e888edf03542e844cb8eea161484a44bb917e1dba114c4c30451094e26e84e31931094626584bb01d100ee129803b04a23a9c67589c1065a22424e0c25304a200ec7538ceb1122094c128803b1d4e33ac7598c4506ae29aa448c8911805094601d825316e200ec128870f180d094601d8c4704a126c612190a284a326c4129803b04a2225e58a835515fd01860308bdf17a501861aa806084a3225c1288a54912f00ec12989b1112e1a744ec89c0912f225c52ac03b04a626c47598ad314ca0d5c5ce8a5495a730c45ce8c3e94cb30fc1ab8a64936300ec1298ea715a5137e0a389b084a71a641298a7d09be0cb460749db8ef6276a62dc55b15ed311e3958c0681370f1c04d44df84a6137c5fe8c4709be2bf2624c1db06e1311e12984df1d6630ce512835716252ece2da8bb2982f0f0428749339266148a26fc4df04a61a6453e44df89be303e34c8b02981b03ec8c04c0586ae285a511ca9d15f5261e1aa8ad8912f00ec4c3870d180d13de79788a884a313dc0ed889717c20dd43f8825089bf137c1298a231809301e3288ad4955f159472e4a23955e2e747598b1106ae288a602c2531d662c341ab8a1e84a73a9c01d825317e32f1c34e8cfa84a73a9c5e6425183b60dd4128803506e20e2486084ed0b861694129908508b12f363538699179922b62d6860f115a42825e2c65916cd16563a181670b292f0e12b8afc8b2b16542c84bc1851620b42dd4bbf8e76138c2da90a70ee12ef605482048feb1ddc3fa4baf86461d0c43f4bad9d7a1dc256acbc30d2e1a7434c8bc48f7b16b43de4acb8b5a16bc52d498783b639142d2898712c92abe0ed8bac93bf0f1c5f145958b2a148a4b5c4b9229923460388aae90fb1bf43cc842890b707fc100805302b918be17f914086cf185402e8268866b136c7a341f781aa173a01dc1f703b618bc01d89df0c5e07dc1b3887d0076076c4b587290ec6216c3a3857509da170c39285a5066a2b5242dc77703b6261c2e7849f0b4a1c5433987568c5f07dc0ed8bae87f3048c0be4203a2e617720fbc62f0e9a00ec1fc83c9040607dc5e08b6887f30fe40fbc62f0e9a00ec46883c9040618bc3a6803b06ce07dc42d44ef89de0fbc1d841f7973a07da468c7290ca21d4a0c2c1850bbd1bbe43a88bf11a118be56587770ef61f52101c4c50ce211d4317832d09ee2e8c10186ef1cca185c0eb9204973b16b426e832d0ab6214c43188c10c1e42a40dd837923bd214e4298b9d09fd2ebe1968bad912e1efa5d1c14f04ce0d125cec12b06852b5622c802102ba07fa55bc86310a64652468c73b0b5e2342559c5af1b15277e33983c913bd2ac63b9866f0871242e1e484749197127c22c487d83b621f42d1403b8076232c40c46ef8ce21bbc4ef8333066a3a12465c03b1216232a54ec355162127861218b9e921700ec48549a38bee1862164c3f7059122264448f8a92170d5447cc8f90d521a6c5cc48f9984e1a745c648c7918e1aa434d8bac918f31ec34e8b9c9033242c46346ef92d6) (ReplayFast.packedGroup 6 0x2aee2a687670bda0674040807f025606cc03580ff1d52358c6e785db011e02bc6de8ccf043a2aec89381cd9a8e0e5a0cec19d0399293e10283df1a2507363938a2f0e561cb467781cd0ab628942a68cb10ece1a7c03b84550d4a293a658c729144d238e393872b11c632c2860c9a700f503c629d8f70813b03c4721846701393a4e721839907460f8c2418e9291c71ca4393872b11c542fe3b386f513d24284383870d20a203a42528540a15303943b3849920a1327e64f856114ad29b62ad855f14d92ae655c813115513ab609587270e561cb48868ead1389246e387891aa1431c1c386806d00e2151a48dccc700e91b1e3b384c10dea129421640ff8a9a1ca439380ff19262d5c5a7855b0cba2d3403b8b54839b1c9c3958a211676157c5ab40ff8caa1534394891b039a156c2af90a101fe289c32e8659145a1b1c51450a19236195439487270e5a4284099903315fe1b1c32c8b00a14319543948a8f0cba196454a86c7152103fe3b390a10bda19543948b6501fe2f12850c6550e521c9c07f8657099e2f265e28b64839b153448d865502561ca4393872d160e250c4a08131026628bc54b90a10cae2f240e687070ece1c3406a83f3098241442a041cd8e4e25043948b7512861d9c0e689e9098a1a9459c41cd8ece073407490a389a61bf2850c7270a9a246c3968b0702662a5c0988a2f0caa03fe095870b0e0e1c341fb85470a821924327817701fd1b1e383870b07ee19243868541094e151c112864f0ece1b1c85090a297931c1c38681770a8a2f242a350a78d8e1bda07fc4a705fe428c102810301fe10b25e4cbc90ece06c40ff840904424142851c06d13dd246e32a87290e161c1c3b387270e561c3448c8b4112362d2432e8659168e2d0c1fb85470c92150411284a70d8e03a4850c4d30dfa04142164c938e562cea5f9c4d10bd92aee395872d15762fcc0998c929f6303f47d850938bfe1a3a848c2a9055e09b2847cf5323de1bda846c72b0ed1422e08d8036a11316940b0859ea10b194c8578f4ca1070cbc833508184c63c8283ac3d30a1141ce2269214a0a7129c24f8dcc98070884601500781ea1b9c7c84307860e496a7fac72b13fd24ce2d68de28b571cd42d5907481671cec49987708097012c0594e7f80aa39fa7f9c05b0a11332e2ff8cca9f9f1bac8eb4fcd823204742d04fc98d7e37327a7c34b1e9d3c460fa81ef1e213d3e174827e9e9b0bf41414f45892248626d8c2fb057135066a08fcd1fe618ac8034d419a823f243118fce9a83189c3128ff49a7b35046d881f51a7935060f981ef1a8107c60f88f029e833d0477c41f19e9e07c47a24f419e8207c47a6502d9e023be4781849104760e6c4cb4657a04e2dd45c0865716f5095e5ba8257160d409e8138b730cb62dba813c6590cba2de24f7c9ef01d13b460c6819f03463b4280cc03102ad364e10f836d1b25404624f9142a00b18dc1424307a4c60c1a7ffc39f09120f927f7c5770a152afe24a8abe9fb70c9c1b241e38442078a7e8c22502fd3ece0cc8f371fa13ec617090d708653e861058c6b02d53e4616d830c9f0f013c30a826e9eeb1dd42f64f7384920bdc1414d6b822e35ac0bc4cbf823e32fa7b8c49d07520a527b7cdff07ca3da6007801511793d8e1d188ca9eb711342d24f59822e05f27a9c2ff05113d4624084b08a9715042a5857302f232ec07290d90b4d15b63ba856c9e9731ec01b813906853d1e0a6857d0a193cf688387709e5f1d846604f1d8ebe249a78cc71720cd3c5e2ff864a9dcf13c42a34ec997ba2c02761c7611ca9029682a80a4907f42442c8400181120004002883e966b1a8459a4ec18d2e1a6c59b4cfb99f61a9464742ad855a0a8401d40b581fa02d275ec06324e93aae1348e5f0fd93a9e1208282876f118c1db4e89869e06fa740c4830a3234920e0c10700d6089c0e04e4b81260bdc0744e4389120e7c1f14e3f823e374a71dc21102d9319610c8c649c731a247d94e378bf21a3a4cac79b249d254e4a98995121938c62ff8e2086930d244924e2b892208ec4cb4e2588621a3246ac90d132a235270ec57d036137e680d812b035d26561aa89108a43136c29043498b5e0d2246ac8d512a724944a98349128125661e68e6492a716bc48e4945930a1da2472c34d06963e1a46ac06d00d61d1c46a895312ee26541a9894511c9254e46a890d00da01ac1aa835911ae25162b481b691ab1d1c492806d00d6009400c8953128a25dc4ac855b175223540ae8ec2975301b403581b6928b254c5d48df900da01ac0db89449bf30d645d4c9530e8e26546fc888f175137e6036806b004a00640db815c92a71d1c4a98977132a0d4c2b988e492a737e44a983570ae623526fcc35506b215cc46b4df18b5233ca6ebc77b06321bda4f8c8512019270e8bf861a935f144c4d789c30a9e27c2270c4e11be136fe1138651071510ce1708432837b0d3c0de456d8e8e15b26dcc0ad08f536be3be85ea9b4301948984d8d80ca3e424cbc62b132e455a6c4c18b22c6417c4498013000a36fa6c3c0891395360602790a49aeb0fdc2b9842c9a8f0c5c18880e88adb15b43aa4d3b8aee17a269cc7350ab21d42690c109072d3476198834299f315e42f449e593ca1bd267accf51a0a1a846474cf58d2e1a6c6484cf3a19226aa678c2d705aa0c4415c4cef943e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c04004800f0732369c78682e10dc603f424180690f6a1d648c0883b104a1ff4230869b0d7a187c3158ef91be63c2c80885971b3a3bdc8248df78f723bea6f9c0fd0dc612d417085d51e12106475e8ebe9b4f10cc31182e10dc603f424188030ffe20248b288271076411c1f48da7016a12d41cc839f0b5e19e42308f0511963c2a160c8350f3a0b048234defa19a01e26f6c5db046936b624184911e0e3c3c6848a0f099a36b26f4c23f081e455c7814d91915a1b7c3708f071dfa0bcc0f54d138c560e6c24883ea8147028c1024d0d80b205625e1cbc31a2606446c84bc3833e0634686452f97862d92294c52f0a521c92299c5330a7242ba555c0fd155537866f08ed903223df26f0c1a51d9511ae29f872488d342dc7b3446388c63dac2348f0688c711ac2318f049b970d8414e493581ee24d46054dc1831605c26dac035049a222c1ed4d958a3a2d3a6b7c4a51b76191c01a82949aa7082c28c81709a7b120c8e04cef890e2ad265fc05302bd32c62318c0b0d02329e42286dd087d306602d815e9823189c6fe4c0b88c63d42600c2eb1c5d2fe63cd807a956b03dc25a927b249d2a8e24988b69543077c8ef4a9f8d7e3c5a534ce491b1a004c1f14a4fa3de3dcc66548e591ca37b2508ca11156a04c455149138e421a1c8d9458f89ba38f42c7490f9e6e3ecc76248e987fa1852456c8ad11d20d5448948e991d2243a506c153221927f61e4861c934f025404986929343136c2a884fe8bcb04cc2f2498f812a023c049809101323ca47898437038626824bcc3cd1d2a396a4bbc3d319d525d61e688ec9293006c016826e91ef23dc4a48adc91d323c44c98f9f125623a445641e98ec2036c06b8095012207a24afc08f01260b524aec0950126454247ec7170e421922475c69f0d2e27f40b78a0a918734b434848ad928619544568faf122922b606b80d90caa024c0488c15118646ca3b8c6271dd507ce0f98f1e8d731dec37e41f19bd207c2306c7731ced17ce7e186271fc5170e38b91ea8a97023c0498efb1dee0af477e444f9dee18347804395a2ca0f921b9c093012239aa19dc13b02ea15a40da432987a645fc72c429185aa0b5c47e8c7e83c700cc27985a503c6167a11bcfed078e13a453b419983320a941554199806e07841b941978782112423d416f8126025466f411187b223aa07fc2d500ff040405840478bfa097472c403d8f7e397c02c909080030ce403f803d00020cec07f835517ee04cc587812b008e2a0a087ca69046d03fe3b3839706720004099833b007a01fc095872716ae1c9c54b8047840a011c2b98e10808f1ca439680fe800300f403f87270e5a011c5fc85730e5a1c9c0708c0b02562fdc4ba89790e562fbc3948c1112ee3ab438587671d4637bc0dc81b31be603ec2ec810502ee14ec5ec8e8709060e4c1bc82f31ab23424873849f0b863ac439e877106be3a5c3468c01117e0e7c60c84dd115a17cc35c88a1022207bc104800106520a42070c7670ade17b2023c767072e00f403f810f02de269c383870d008e05dc7264047820a1d9c1c9806b0bd6065c3b38393020a01ac2f587290e4e1cb487388e315fa0e1c02390330dea42fc0d580e0832f1cb41bc865521ce238c1c3819715f62a8457e41978e0e1c341ca859f08a2113c24e854a82df00f409581b90ae6269a087c03d00fe04ac087816f037214b40d7416f8ece0e4c179810500d61c2c396816f0356246c6ac8d09093e3ac43468e97032e381472086811605065e6f7812b0e5a07fc6e581ef150105be09585730365043e01e807f02561d9c1c9810f02de06ba087c22706f21cb42d4807f0256410c0ff8a9f1a7a33cc080810e82df089c1bc85a9020a33cc087c72d12ba257c3b3865502dd00f603f898f007a066c0cc83591bde344c0878bf682df41440b7410f8f3237542118df70e521cb420c8de10c1a2bfa01ec767072e1cb450b898f007a0cec09587290e561cb46778133141a08141ef8a4e807b263c09587290e561cb401e8cef04d604cc1668205141900f601e8073131e0d5419d807f1baa3844707819701e646ac6da810f0f3632fc29687dd1c26324e2ec820f0469293e07f8d16931f293c4c74bf78ece0e5a527c767033606646898a4f06763754554c799072d293e09587270e561cb45f7812f149e2aa25fac3010d1d294653784ad14a1043e68b810f1b292aee223868c81c30384383870d1a12329a4ebc99311e105be394872d17ea19745fb410f93ae043c87d816e934f1cb457c498f8e4e28ba4a7ca171ade28ba19cc7270e562d2439583390e561cb457b48e3805a024c00d808f129e23c23f0cd5d0c9513ee70786f31c050dbe150836e833b127c253868c80ff06742a6812b00fe06e20e6c9a707d103fe166826a80ff06742a6812b0ece01ac0d9807f0102324c1cb839305e61c2c383872b0e5a1c3448d8d5907e61504684849f0d1a2bdc395833911c501fe27d80ff00fe10542108e7c80ff03fc55d819d00fe060c394872b039a32c473e8ea90806176c07d8e8f090608dc3ed87e122ca20ec749898f095d32c63948727081e106c7378e750906176c07d82370fb61f848b2883b07d212d430f86d90ced2aee6fb841b1bc107360f6854d0ece0674040807f025606cc03581f503de2aec20d8d531b82023c0578dbd199e087423a84450399) (q (ReplayFast.packedGroup 6 0x11b6787849107ee3c0a182c48d0609031604586471e0601a431b8f0d01d6035406880d3019a031475f81071fee3c1c77a8efd09061b9c16d82bd06160c2410788091e1620ec4248d3d1e11031611e82550c8e3c0c31b8f0d0c3e03ac06a803f00f223ec3ca87970f3a3c148dd80c50fc644ac77e82db057a412412c83090cf2113c37383a31e0e11b422c40c582123c1c0628483090e3c0c3238f0e818b3bd40848f0701d60354068803f0c3e022c69b8d3522723c0c6ef8eeb0a261e6c3ee88b7018a0b9c78786410c8a3254778818b0a3a3c2c6b385ce992b06040908c94916f018c45b8fb310e144e677a81091e0e00fc775861f04aa1e543ce879f222620c441d91331df2191c31e8f0f1e1a1b7c32f91a1089e0ffc7845133847a0b8c13d4e3d82123c1c0688d371a6a12042418485090e3c147818f0b1e1e14ec71e8f70a263041475f8ef502123c1c07580d322623be489c9133050944e607581051d7e3bd48988ef901a644f47819139050944f677a81051d7e062c105808b00c6042478380eb01aa03446c4851d24b6144c78587950f3e46a4438883b1fc60b9c77f8f0f1a221b6489e85cea27303ac0828ebf02123c1c77a91311df2092c12680350316035469b8d35052a14a4784925b0bb61e6c3ee8f94a26734dc69a8481090612147828f031e1614cc7b8513184160b8c06551278306062c885c1791de1441e16d82bd060d3716289851d1b8901de78686e7060612ac0858081081a3c242ed81a300ed43e629d8f0a98c7121463150e981d63c1c083840521b73bd475f8f0903421e9a749d0291d26435e2438f069d270b842e990291e0e1b8c25a8e930d7943561138689219f16942e850cd81963be2864cef5020e3c1c0828efd0102103c2068f0d1e121b9c0c785db00ef28b403b8a24a12319e415c5051802600540b6910104f5413e419883520be43c40b6801104f532b64238843226e32b2808c095115a3c1478684211e0e4016207883d1e053fde035810501d13fb610682df10e13f8e04582e522d93f0e0df8efa852f0b741718efd052e3bea7b5c49b0bc2173a667c183034a486c7844849840e082c1048ef11de606ac296811f02f520f607d839f00d21204046806b10923bf47be8f6b107a211c8b6820d041e082c1048eff1e163bc4779811f199e34f478bcf090356486a667c09109021b643718f0f1a12413c33c84430b160814667484981f6120420d90b71e2e212410582091de23bcc0d58f091a4e211c8b28e430a26410a424cf170306106c85b8f1301f612042ed8d2710921f7411a4f179e2e3c2c20d90b71e02041407d848108464384784801d1a4e211c8b28e431d02144c778822502f53c5e20d90b701f612042ec84af108e459478b8e429ed7459472185131ed6082c7d9c2091de2410c7794f6b9efa01a4046848101f621c4421842301f612047848f6b1a4d3df616c82db05ba0b8477d8ef91e1e09248024f6b883642da7b3c3e50c4e3c327a8cefd01fa0b8437187b906120af477d40b5816a12d26f6c03f11f537160c08ef08fcb121c787452f805a090477b8f290492007c2078f0d049a100c30c844f1e6e3574780804921c2060c204840d047214bc15d82590fca1f741038f071e123bd407d8dec8a5f09041248ef7081e3c3412684030c32113c79b84091e0e092c2068f091b8a2b9c3bd8ef5068a176c2f6852e9e6f3bec77b8efd059e0af45734f29849a092477d8255020a3bf416782bd081e100c7868619089e2b9a55ecd091579070624781c11e153c7e3b58f0a9e2f1454789c4231e113bae07b807893f727ec1f24d979062365a76cc0fd0dce12d23fec4231e1916c634486d6816b1244443915b07d21ff478285b1016a3c2a765c623089e411c4fdc9fb0cbd3b162d78b509d530e7c1ce8f0308063c0245ec0670f6a22f43db80150885220e0458ff68cc7108478686e10c56124420f8f090e9e198c441911722263aa2758c4211e0d10ce756880308653ab6315849122ca46c4754c3e51d4700548ab4e9781fa0bac7a24e959e022afe2368abe9cfb03e410782b4838312242418f051e0e02540e04def9dea082c778853b2085343e05d86251f3a1fcc412836b0cf21a047828e7d20d1319e2048f0286d71b8445682dd1a1e121c2498f071e160dac003823f1df60be40e08def1d7d0dae370862505ba467413d42b58dc2189416e836b011602240068efb1de6319c13d836d05f20aec3f982b5104a19e435e436b85ba019c45e8759061608e411f883905763bec35e90410fda19e41b58be0980318946b98c009d2720e44254e7d9b3a166c73bcf0b1ceb083c77a45b38b6612d2737cef5021608346848efe9c833c1c30f82dd1ae622b403983031a6e34d47178483090e12147818f0f1e1601c477a810b1a123bfc8bd8ef1044a39026b9c003001a35ca735c08d090238ba720c3f71c7938fe0de8ef09c7b060489481210c7d380e77890b121d1347e10582091de2225677982051c7d02d62418e03112a209c8b2884307ca02d41cc80150736118468f8f009c070b8437180fd09061af433c8e0307ca459442384b50ba638a46ce4e03873241542cd8d9d9de6363e1048ef49a3f369c78682e10dc6120c80888cb0b2e19e46ce8ef71b1e3be431586bd1a3e09ea6c7c6e301fa363c6f9cf731df51ff61cf8f050736) (ReplayFast.packedGroup 6 0x8e41208efb1dee0fec7f188b51dfa124c24282bb063e3c3c3768f068327038c01f81699d4e3bda062cef110fe3c3c08a81691de2081c75f89cb1dea03cc0628f09163e064c55ed05f0f361e9a43fc87f15792c860c88ebe9547063477a487f822a3bd475f8ef10316031443f8f08903b121475e40c59d7e03cc0c58b211e1e2af412082491dee3bec01f924f0f2a1e74884912b018a3bfc40e83fb15450316103821f018a416c0b64b219d7e062c0798207133605a45908003000a00fc6d08ef705c247d477e4b21831605a407982071642493c00591049643272c031820701e605a44ce90d31de60bb410f8efe963f3afc28980e31e1227ec28b85191e163c0c1108b211ade3bcc77a8f0d1e1e03cc8a78169133a00fc77b411581ca0344071828905063dcc753801f049614bc8708f03163e3bc477b8d5b036604542b984231dfe3c344d18227089e36547854b1f9df6088c10e822502ee06ac77f8ef306ee3c2c78483610a2a2c7a590c225044e3bc440e8ef4957b038c141487f9d7e081c1208ef7007e21fc77f8223043e089c77a8ef120b63c2c0798517249e43ec0b6487f9dea092477d83791d7e090477b803f01e6493c3cd879d0fba44ac1fd8efd157a21fc7858f0d044a20747784abd840e175c11a4aa39e1a21fc77e4a9b83463bd24fdcf0903423bd24e6c1911de1272e0cf8ef493371244243914d1e0508c628e83e882d31aac06880e305063dcc14482411df63bdc04582e7116e08c40b48ebe916f0d3477f487f81a218dc6a487b905a9207677f834d103a3c3c75f80f3040e21fc77b803f133a493c77987950f2e088488488291e1637040b585130a3a145c0098f031e12191c1ff8f71080a3c0478283b71e0d21fe40e8f0f1d7e03cc77f88b71e0621fc3d38f0b0f2a0884884877f93363bca183cebf1dfe0b7c079877f1dee00fc18382bb057a3bec12487c70f720acc781861f0d1223ec782481d9d7e03cc40e8ef304423c7c77f48b78c8e440c1c7487f81e6081c06880e30a3a123c61f8d8905da0b7c1728f071e1e3bf477d86ed103f0b1c18f481d9dfe3afc3bf8ef7007e0d344ce48138dc20c323c1c3fd1e011dfe8fa838e8c070ffc78040f580e222b4074906505fa0bcc77d8ef91dfa022c11f8b2101ea343c8af45b385d611fc2518497093a3c2c7838f0501ee16cc7354527806222b41118d371a6a0bf4126824b0482356477b877f02f211fc01f85130306149c781912908d5149e31190c107d108c61138ef515463c2a0b4c2fd005a007c87081691e0610341fa89cc82d3007c77a90e104923bec78782e70116090417e86030062187c69b8d3507ba12440b483e904623bc411186cf0efe18ec21090af1e0e149c07d8f0b041e22da118c1831dea058c1058d8d01f635c478341698062144c3bf8ef102d214741138f0a82d33bdc77885191e1214747858239005a009c0748499093e3c1c78281691d7e108c1188f0c82d30e7c034803f22b6025c41781690f0503161248efb04823bdc01680271026191c0628abd1e05204e1248efb04823bdc2898035005a009c4088f030a3a14647858f091a12089c8988f6b0215204625282948fa70b9c78782db1dfa0314898429f853e187c7a9477f8446060214fc0bd053e3bf48fa8ded1ded0a7e1cf80c907ca20dc3cf80bd115a34dc69a82db11f61e9c77d803904921ee4322864103223bc43bf881d053d1f4624f8f0a8f5b120c01f8eeb0f3e20ec3ca911701ee1eb478786df0c4612d46ef915b1e0a127c2d78f0a8f5b129c7858621807e3bac3cd87dd1dea182e07b819f19250d762078f0c86b73bd441e8f050d5603ec24183dd0846106c7848f01205a0e6c0248d3d1a4e1b8c2308efd05e23bd42ed80fb090647bc30f83e510661f747b982831412424c01a8183119608d41078f0a809301241cd848300d2211c8b28e811a4a0f9477885130a2a187c78587b9044a3bec045823d002e04340c042319b4e1b7c77e8105046201446ad90e084633c041cd8eca83f33c342ec8ed882e3128404a83011a1203a4785821f0a3a3bcc0448a9b13963bec16e8fcf1df9045620f8f0700d23bd4105818d090603ec8c08ef9069a04540b887c1226e072c40887db1fc60d741ad823504623bec2ec824903f2022414582df0a3f201c77e451b873e0f920fcc1f90fa240944098e0d070a0bb46f141719dea082c034817102d61474005905b1e160a2c048822105be0bb477e8f0f020a1eb208acef501f6120c0c6820b20be1f740b8816b103e08c428e851f0a360434009811520b607b47858dd303f23c143e9883d10fe3c34310860b0dca27ea8c0c34d04760ba413c87ef2362417c8b6800b02d545fe1a68ef0a2e71dac787516f881a3c0a8b3c351037e1fcc41b851923b5458e2048f06a2a3106c780514d880a3c1a89ec39d076d44e62068f08964322b431386251e062c84787482581ce038c3b58f0b0b9e174c2f08ef51e12063c11a40fd85ee3bec04582f11dfa0bfc787806505b2039c07180fd090e1b8c3da920b104a1e1435e86810ed63c1478585d10b16166c779905b226b0d840e74fb3842e01941a88eed22da467c8d8801105013bb6005800d1dd9359e17e84331df111b623680fd01160b6445bc5130c3e0fdc7818069245d212616c82f105e63be477f823f06a21f8e14091012269))) (q (ReplayFast.packedGroup 6 0x89477883511dea088482d80fb0bb6063c7d0401181f23c1c07d82071dea004477f8223043e089c778905b1e1617640c681151e12145c0b687c31076229c35084ae822b09dc75f811322dd004607c8f0701f6045413b8ebf04fa3bd40898f03018a3be4033820705d20a2c3ee80111de2089478585d9046a103454d8f088023031477c806701f23c1c07d827d040e0ba48b691b102263c0c1a88281002210346d083b7831e3c2213ec0f91e0e03ec0898f03018a3be404480c11de6087410f82211de23bfc7858fb30a2e44e213bcef501f23c1c07d80c51df209dc044800300163bcc10e821f1de23bfc0c591e11b3d09de07c8f0701f604540628ef9040e38bc1748eff0446087c3018ef11de606ce3d38795221232da0b8c4011e0103ee07d8ef4822b187c0898f0301f23c1c0628ef901ca038c08a8ebf1dea103c201840d1e1a3c0478486250bb63c3c0b881131e0603e478380c51df2019c10381b31ee2144c13b828b10e220b442184af08c215242c585c50b763c2a13bc1131e060ea40628ef905d20b8c77f8efb043e089c8c741b381f23c1c0628ef900ce081c0718f0508c60e742578847108a210c41586dd10e20edc21f82e305ba3bdc33c8efb1dfa090c16382b2822b06cc0628ef905d209dc77f8603157a04520d9c61f03663c244fd866100060ee20d9c1131e06031477c820701ca038c20583ff1e1a3c040ef80411e1e3af40b8c08b011a3bec2d88f04822703e478380c51df2019c10380e501c6120c0898ef1044608741128eff1de63c2c77a82e9011203ec0b88ebf18c61b640d98f0f22ba187c36a41b381f23c1c0b88ebf018a3be403381131de23bd407d8483043a3bcc044820704463bfc174916d235245944e5862b249e00241f2417181f23c1c24181131de208747798089040e031477c80671dea03ec1118eff05d245b48b282251e1603940718c630db206cc784851507d2437430f86d51e1d044e07c8f070906031477c8067040e044c7848ef501f605c428e8f0b044e088477f8ef320b60ba41a8808922da36848b2818b1d7e06ce21184191e1a3104780417181f23c1c77a80fb090606cc77f821f1de605c40c68d8682e305c407c8f071dea06cc77f82271e16176424180fb1b123afc0898f09018a3be407282eb05c63c3c77d841907d23c048b28847095e12d423186d91c7105c60d98eff043e3bcc04482271e1603e47838ef5090603ec6c48ebf018a3be406880dd0c3e189c3158f0d1e1e20f4782818d193a09dc0b841b381f23c1c77a848301f6362475f81131e12031477c82e91f66189c3fe41139dea03e4783820701f6176c0c78c6b031e031477c8d5307f62c7a07cc831116a3c340898ebf018a3be407c8ef104463bfc6008f4e81f3319c0898ebf106203e477e88b51e1a031477c8163069e06cc3cc8ef70476300413e4c678226107c75f48318fe620dc45a8f0d02263afc0628ef9083e102420a8f091e063c0431391db0a2a14644188f0a81f322d478681131d7e3bd40628ef9040e0b7407c841f081210547848f031e02189c1cd8f6f1a1e123c3f98f0b106e08941f385191de130063138c66916b044c2108ebe90630894778411382263c344188eff044e3c2c30182231de2087c82d8ef501e6104c2038f011e0601048f0918c9063044c78680c51df2081c17488311de208741128ef31e163bd404480f3139630043eb88b49803031477c8067040e21c4247896d880e3c0a45ac2350bae10747844831818a3be417482071dea03cc06547b1858e3692089c1130f2f03cc77a4113916a031477c820702263c0c3138f6f05d23bfc3018abd07f5044e4e581128c07088c4e6411382263c140468c931e1622d43308f090f2e490c3014797811a031477c8795235244247f88eff0446087c7788cb71de519860628ef919263c2c3d38795235244247f88eff0446087c7788ef30a2e416c71d4113818a3be464988b5040e10141fe89fb1e021e9c02087950f2e1e743d888291062077c78783b905c60b7477d8efd0d12044c6db43b993f6031477c8067040e434c0448ef3043a087c69341df85d63002089c3f70c3e0ff478084051e1208ac8348461098616dc0898243089e19844b683b88227162c10380e305720d7c0ef8ef30b42073c391811306e2088c77848b59a7e3c3c05f8c931e16123c78188b50f2a1e9c20289fa9927031477c8207044a089c7788c931dfd34fe05f80c9018a3be4103849313363c2c11282271a4f380c77f4d0f8192031477c8627091e09fc7858225044e3bc458fc3511dfd22d688987b1221203240628ef9116a187c7ce827b04fe3bec11c8011163e3bc41a88eff044e3bd478588930a2e10147844b1f840e0394071821d044a3bcc785848b1e0a0ea434482b918ea0d7c69f48b5a21246ec05f80c51df2081c58f8eff116a3c2c1128ef11927478c77a4b1f8446087c1138ef51de2416c78588930916144c7b88f04916b02fc06480c51df2081c07285a909163c141d48f71080a380c10e8ef321b2463c33c8efb047e372a43fc0f91de9204e786877f83263c3a1fdc2070446087c1138ef120b6462c785419385c2204a08ac223043e3bd43bf8ef0818b031408a8ebe818b3bd40cf8193018a3bd40798063044a3c2c10e8ef304463bfc10380d101c6493c3ca879d235246ec89582831ee6) (q (ReplayFast.packedGroup 6 0x435427a85d081873be41718efb05d63c3c3448f050cf20ba477f80c106da3bcc1af82dd1dfa004401582d9002e3fdc75f80251dea0a5c78380c9021a163489f87c90f9e46a43db8443088200241cf90b71e060ffc1dc8f0881833be416e8efd002200ac16c801705d23bfc01280e905c63bec01883170fd9005e77c82e91dfe0b64008838b05d63c3c2508f05094a3c0c1cf84a71e16009414b8f0705c63bec16e8efd05d23bfc06480c301820434019801d00560d7c5e5836d1de6163489f87c90f9e45943db8443087a19e478091c31dee08ec00b803f1d7e106c7b3429785d63c3c008849b052d180e250868521b116ee2ea848501f620ec42084af08c215242c58e750b7513b675f85d5090a03ec2768efd0c063c342008f01248639d43ca879f10d620ec2dd88af0b1611842a4460381f61e9c24e848501f61e7c41d84b50db21b7c81d8f0e89db3afc2ea848501f613b478084011e1a1e9c93d8ed889db3afc03185d5090a03ec020924309da2ad48d48eff1cea1b643718fe31e1e14a68eb8efa89db127402085d5090a2ad436c86e318c23c3a126c0630baa153424280fb002245b443891a91086490c45780f1030642c423085490b162f04289817e8497149c69b8d350a663c2c125824d0a523c242ea8f0f04923bec173808b090e03ec200840f1e023afc03185b120c213b4857853f1de242c410c87cb248516c624384ab1e0a118c0788681073a329a293c035052a3dc440880d508fe128c7828f0f1e1602342d88ef90492093477d86950d02149c205840f08023c2475f8f01216e17541ce8ca7115d149e1248efb05ce090477b824d1e1603ec78686031d7e00fc40e821904363bc42938efe8c073c3478584ab0806103477a85e70c32113c46f45b1811a128c785847f01f6019c17585b11e1a1b7c77a820f18c516ce31282eb04f61fcc41d85b28b63102c20784011e123afc78090b70baa01048a945978cee195c786454b85d6147431587e285db121c248848d1e0e3c0c782809503d5004e10b806501f6062c2a585970f2a46a488b91091b8205ac289800b00260bb47878d6f1e06120c4438fe30c3e37da2cbc0fb249d152e10b806501f6000c0048005007e05ac77b87c3226e440c41b861f110e3c0c3238f0f05db121c176916c8a73019c11f808b01f60d2c6c181bf1de646c47f88fe31e16085c778811f199e1e9a23bcefb1aae3bfa14dc2ef0f610126781829b0c3e188c3158f0d1df2108c8818f091dee012435888a68537176410785a91e060e6c24180fb095600441f2883322ca20b442388a70dbe3c342118f090bce14542dd86b30ed6162c14d89b31dfe022c4e48ef31df6150c1b690de88cb3c04781839b090601a404a80fb0022127c2328f0f1dea11dc03581051fee357463f82f31df23bec77f862b041a0e547f14477812a11947878ef51e063c0475f84770c3e18ac25bd1ef1df111de24180fb033e370a232c49f1e063c04255801105ea3fdc21484271dea1bac008849f05ea3fdc75f848301f6119430f8dc30306062c778852d1fa11196020848301f6475c6888efb1dfe022c10682e51d7909c642088371e02176c07d807d1e0601a42418d3d0736349436c86e307ca1454787861f1e16475c6888efb1dfe022c1068fed0fae119203ec5db01f601f47858485041e229c76c84af0dc63c342308f0f0a9218d42c58f710a2616ea03ecf010bb601f420784771d7e3c3c02081a10dc633ba03ec3a900e2176c2a680fb095634dc69a8f0d085e1b9c76c84b7090e1184787822b141e152403e86790d12352c2cb8ef71df6013c13888110c8618fc82b8c7b1f0d09c602786e700e234dc69a85391b02415c3928dbb066209c477c82bb047e2aaa23bc5db01f612ac0388303081e100475f8f010342490c3cd879f0fba20ec07880951cde08d2078c0fb09563c142318481095d01f6255807106060954078840f08023c0403e8093012a152c167847708c6251a03ec4ab060601f2078c4ab00e20c0c78688ad01e201f6737807c81e33c34456825500e2100c780844f01e23bfc03b8d0881e31b9c2ed80fb095622944018805101221e43ee883b0cbe3e5425b861f1de203c4231407d9d7e068403e443f894a004417a8ff7115a0d721fdc2f523990ee607981a1249d0e9e3f99113106e1e541f2800900f50dfe248806905ce022c0e2429b81f601a420d8ef51e02083c8b441c581f63bd4107910f0c15025e178831f05761aac31983dd1a6e34d424f82251e0a456c41791850dba0e9c31d83b91df60b9c340889f012e0a6c1af837f038a3bfc779859921090ee624f8f0522b620dc3cf80fb058e35fc77b43a78f720a1413ecefb047209de1738ca4844b03ec008861f044a3afc13b8ef905e2440c3dc9123050a0c7c77b8efb094e127c11c82bb007e3c3c78282e70d020e9c14c4277844a3afc30f848301f601a4008862b1e1e129c17a86d11a2219e477f827718fe03a477d8091047e1e24779427785d201b47788217019508960088ef5202220f4782849f1aba3fdc77c82f50c563c3a103cd8d07c50456243811481f3004416c82e101f10456105806501f6176c36f8cad096903e67fb8efc818b43c4896401181f23c1c07d8011090a3c2c0628c931d7d044e9218f00818b044c7819139018a3be407c8f070022121478582271dfe) (ReplayFast.packedGroup 6 0x1c946c8853f1e1a18e414a443d852e3c3c0158025002208bc07480eb01823be408f8ef3002e18ac248843c86fb0a5c787848d00560094008822f01d203ac1098eff01823be4033811f1de602240908017021a1354781837d20da0e2c785835f042a43ac89f437d852e3c3c246843100560094008822f01d203ac1098eff01823be408f8ef30246005c086837d219e3c2a26ac2971e1e030477c862b09a90a5e00882131dfe047c09181211a6e34d42c6829712261c9214bc22f0c861b5436c8011023e04841098eff0b1a180c782802b004a03a40758ef3002e04348d9838b06be421c77e830d10021e1489f8f0b0a7a0a5a321cd351a6e004408f81210246084c77f858d0c063c1430f863f09aa3c0a301c6892365163611782131dfe048c090811f006634dc69a8ca10da6187c31f8f0309aa3c146df868489ab00ac0128011045e03a407580c11df2047c7798017091210f66c78f6e86fb019c044821505160d041c5835f227d08be0608ef9045e10f477d847f00ce047c7798089002e135478184a3093a12947858f051e1e08542c68dfb0d021ed43ca87b706f913560608ef9045e10f477d847f00ce047c7798089002e135478784a709423c2c78282150b1a0e7c3da87b70cfe110a26ac23f08fe047c779801722ae18ac3f98883106e085426a8f0b073e127c782422f8182047c09180fb0c663c1c24c84950b4e08bc25fc7971d7d08be77980fb1e0e125478284991e16163424b8f0f03fa08bc210864c845f3bd477c80fb1e0e125c781862b158208bc25f8cd2887b047c7798d8f08fe030477c8067023e3bcc044801705161d648b687b5068243c48b287b7051a3c3c21e849d1e0618ac75184d588fe0f9221ec11f1de6022400b847f01823be4033828b06821ed43db828d1e1e45b48b2810d00623c1426a82b906be44fc21e44d59e0a3c3c23f8089002e019c3da87b722da46a48b2867906fa163421ecf0b09463c0c315851a86fb11fc221839f073a3c0c780840307fe436a1bbc9fb0f4d0a3623f810d0062129425384a11e063c2c782858d227e0e7c21e421381823be4033811f1de602240908017021a00c41bc8213051a18cc321834106ee11fc25284a709421ed47818f0b1e0a1edc2c6913f073e0d841be844286ef190c1a0828d0c66047c779821306f2030477c80890246048400b8031002234dc69a84d50c3e18fc78186611df60ddc30186790d123c2c782848f0b1a22f2330c213002e0434019823f06c2220c7ce81cf09121fac2c58f05230a31d433c829c8c070ddc34386890e4a169435b44d58056009400880e90c860d041468633023e3bcc109837901823be40918121021a00cc01884d50d66180c782866106ee415477d858b2269180e019828d0d66197c7818633023e3bcc04480170426030477c80670242048c0158025002203a426a87b50f6e0e7c36b8067002234dc69a86790886162c35b87250d0e180a35bc53d0ba11ace1468633023e3bcc04480170426030477c806700660484091802b004a004407484d50f6a1edc321834106f204340188d371a6a3c2c3598f050b1a44fc1b08efb06ee1a1c33c872508860e7c781853f10211ace77986610d0b168463a466180ce19e43448603980e3bea26acd371a6a1354785848f09163c0c782846b9022180c23544d5802234dc69a865f1e06120c78384d509123c1226ac6d5099a135450787250a7a173a32fc53b1021190e1468633023e3bcc10980c11df2019c04481230242005c012802b002234dc69a879b051611fc07486431e16197c24184811e063c1429d863f1ee1197e090828d0f36047c77982130112005c0608ef900ce18cc145802b004a004423f80e90c863c2c40287ef06f200c478381c91dfa0c3436c90e91e06122478286d50c3e3e7477d868906ed190e242848f21d23c0a319c0250056004407580fb01d2126c783428d804a00ac0088f0f051a03ac07d80e91e0e126478f437d8cf20ddc77d428d9e1e047c779821301823be40338089002e0a34305875922da43c48b286330a2618ec781862b07d600541be463b8a763c7a319cf1f01823be4033811f1de6022400b82130c1645b48b2875921e200cc6b08f030c560d2c140cd150501182e090811f092612442468f0b1e063c148368f70851b3c3c0608ef900ce047c012802b0022187c305874902fe0a34319847f0926121c7858f072052173a319cf0f1de6084c044801705161f743b58f0b20a6060c10980110b9e174c11a8ef4851b047c779837901823be4090801700620ddc77d834b0519182e787811f1de6084c1bc80c11df2019c04481230242005c0868033006234dc69a87250bfe0ddc77d823f06c2182c14e86811e0a18641458341039e162c82a8f1e8c3300cc012802b002211fc243845912d63c1a305c089002e04343fd91850682482c0e78491091a162c78190691e090dde1b882b8851b084c1bc806701120a341b0912d06ee30748d886b722d911063ac81cb104510f6221835f21210ee68958192802f0b640188283002d0c4e551816a818700c414240c180620a0a00bc2d9004a00ac01880111df20bac16e82e31e1e3bf477d801701820acc18986d281833be41718efb05d23bfc060836d006600ac012801d1796005c1758f0f0062004469b8d350d0e030c785829709e233dc29e8128852f)))) (q (q (ReplayFast.packedGroup 6 0xc4a0b5cce711fa192438f8128826b04841a78ef080fb04d40908ef100fa05aa0b6c2f305f23bf477d887f110501f60b6807d02423bc403280310c8e18f44038f7305063c3c7868efd1df60bf4370887f1dfe085c87a81cba2563e420b6c13502423bc445b816d1d7e11fc0908ef1004a00ac00890c901d20c04787840921ad05b60908ef1032205b405f87a682db04d40908ef102da3c1c0e5816a82db11fc08680c702423bc43ca910902da144c09a8011080a101c7848f0d0a2e3c2c0898efd03be13442e741df8f3a44ac3ca9113017e11fc03e81df1df2191c3bf41df80fa187c09a81211de2009400883511f3a3bfc8328efa82270484778802500560044109407d82423bc4086803304e20a54289807d1e0e10142048ebf2162077c06380bf02da43ec08941df806609c403e8f0708123afc1fe8f010082101409090b1052a144c778810d03be3c2c10c816d20be2fe20efc07d1e0e09c409a81211de20094015801103be3bf4109cd3302123bfc6ae83511df1077e03e8f0708123afc0908ef110fe0a5c0ef407d82423bc414b807c822b1b643718d111e1d03c602080fb126a12c47828461225d01f60198271052a0a74785852b024201f475f90b101f6144c778810d157a05b203ec03304e20a5414e8f0b0a563c2428981211de2005c086802b081e100c1098ef51e1a3c0410585db022a05b478787c3087e20ec4208efd00fa03c214ec0fb095600cc138829509e2144c0908ef100ca005c08685a9043212140ef8ebf081e10341098ef51e1a3c242a285e71c9232b445385d70e8e24bc32d89f283bf00cc13882950a2604847788017021a0a740b681df1c910a7609089cc84e304d40908ef10062039c142816b869e3be209ac1211de2019400b810d026a11fc251849d092e12947858f051e0e3c3c10c808d01f61ed48cf883b0a2e3c241ff840b1e023c3436f8c0a826b04840b5905f0f3609c475f829d1df204d477e82ed21620ffc6ec8f0085db21fc3d342b588023c32089c40507fa044a0e5c031090e36ec78741358062004409a82f105da072a14ec2711d7e05ac82f879b0f8243c400b82b5053a3bf405f813484e305ac3e1883b00561024201840d1dea3c1c7808f090bb603c41388efd026a10fc3f2429d802e0a72089d0b102250a7614e8078856b374414ec00704f105ae0908ef102d60a5e1058ef482d70484778810d02d6084c59042339ae608ca109c40d076e3bd209ac1211de2019400b810d0066084c17a82f105e60bbc7878ef91dfe3bec10b808b026a45b407d8f07080a101c7868625225a43c420487c11d7e42c46cf422fa20244b2109c1211de2005c0868025005600440748ff701d63afc77a818b041605ac6d081dfa0be000c4ca41cba0d63c3a0b8c12122fd04d689b91b102e6314c89641238f9a072c6be4121802e04340198d371a6a047c09081231de60224109829702e23c3c17a830105f60bfc77e8eff1df63be443f836100ce04d40ef8f030cbe3c2c2358f05227e122c87541df842605c478782ff1df20c0477f82fb1df6350c10981711e1e0bfc77c8067023e3bcc1808eff05f63bec1b0823f05ea3bf443f829701ce022400b810d00661fac8d891850f0a45b414e81cf091219e40ef4135842605c478782ff1df20bec77d823f05ea3bf443f83011dfe039c08f8ef30246048400b8d371a6a187c31f8f030cc204d413d4171842605c477e82f305de0bc477f8efb1df208bc3f582b50c3e0d2c89642b5845e1fac10981711dfa0bc477c82f31dfe0bbc77d82b51e060d2c44e42b5842605c477e811f05e63bfc09080e700660a548368f1e845f047c779821302e23bf41798eff05de3bec1b082f11df208fc14b80e7002e043401991850f0a0a740e786790d02077e2c58c751e0905c610981711df20bf44b0417190fe0a5c109811f1de6022400b822f1e16124c0b88ebf03be3c0c15a862506b90ad643f88831df60be48d68efe83bf10cc3318f0682e30a5c033811f1de6022400b916d22ca1d64878801102e23c0c3159157002a001c1f590d30a26060c0bf4171852e047c7798089002e3af40ef804102e23c32117c22f090e266c248860b1e0e3c24781861f07fa10242038f011d7e3c343708dd91b2e1e72117c06710fe0a5c109811f1de602240918121002e00cc3ac912b21e208bc77f82b51d7e3bd445286e10dc63ac478642b5852e047c7798089002e084c0738033056a3c0c31591ac856b14ec14a861f1c5d08be43f80e701a60be415a8efb1e1a08fc6f491571d7e08bc7814297823e3672117c0111a6e34d407a853b1e1a417414a42139dea10f4781837d1e0a0a5c787802b004a004411780e901d6047c77982090682084c249848705da18647858f071dfa19e429d8e9312d6134c8724341887a3c0c1be8f05052e3c3c0608ef9023e3bcc0448121002e187c3128f711e1a14c48368401080e103c7848f0b1e023c1c1268ebe8427047c77982090112005c0158025002208bc07480eb01823be403387b5107610f4781837d1e0a0a5c78781210426187c31286b11ee23c3483684071e16229c783421381823be4033811f1de6022400b802b004a004411780e901d61d6441c828b068210f4781837d1e0a0a5c78782131dfe048c090810d006634dc69a88831df60e2c1af81cf0b1631d433c868b0d7a) (q (ReplayFast.packedGroup 6 0x73a060c07d1e06030477c862b026a3c2c062816b00ca04847788017052e048a062c06501823be403e8f0302423bc400b816d018a05c4787862b1f663bfc17982f91dfa3bec6b38f9d1e0e1fcc41b90e31a263c142e58f00818b039c03280c11df204d4785807d1e060484778810d017603ec43f8f071dfa044c17a82ef02e63c3c77d87c10c5603120b8c06501823be40908ef1002e043418082fb1dfe3bec10b83510cf905b603280c11df204d478580c31de604847788017021a166c782808d02da05c478783011dfe085c0e3417182da030c77981351e16166c782858b00ca030477c807d1e06048477880170c563ecc3d98eff0d020be477d416d81ce019409a8f0b02423bc408680bb01f621fc7838efd02260bd417781731e1e3bec3dd86dd02d901960608ef9026a3c2c03e8f0302423bc400885130a323c2403280fb10fe05ac7838efd01ce178408982f505de17247878efb0c5644b4774816c80cb0484778829702423bc40608ef9069e04847788513002e04340b880651e1e04a40ef406582e2030477c807d1e0604847788065002e18ac0e0916d22ca46c414041c1826a3c2c0618ef3004a00ac008808d1e0a127c2cd876f01d105c609a8f0b01863bcc00880e702e20234782859b0ba105c60608ef902423bc4032801722da46c40b88f0f05f63f0a0b8c07d1e06005c315827e818304d478580c105ee3bec17f8f0f0116005c1788efd10fe0484778806505fa3bfc10b87b50f6e05b4073810d00223bd40e785130ba105b60618ef300fa3c0c2c5859b113e3c120b5c0250056004407580fb01d212647834135806204d477c8f4d026a3be40188eff02e205b443f8efd05e205ac30f828482db3bfc03e8f03021a0484778817118ca44dc09a8ef9043214740328017233e3f8c77d82f7025245ca09ac13502da3bf403e8f0303823c3c315822f02423bc410c851d002e04340b58eed233d08be03e8f0302423bc408682ef05e63bec77f8351045e31920e0c16d1dfa0bd409481c11de904a60618ef3006600c4045808d1df604a478241c182da3bf417a863302423bc410c807d1e06147400b810d039d05b60908ef1043201f4781851d002e043443f8ef503823c3c0b681cf831a39220b6c0310116023477d8f0502da1a246d841c190fe0484778821900fa3c0c28e8017037718ac091416d81863bcc03e8f0302423bc4086835f06da3bfc1a88c6504e63772094c4a10d120ae40f08c74824737fc7b483ea818701f478181211de2019400b808904220c1c77e81c110fe187c06192511e15030e1388eff00560c1c77e8123004a004443f828d038205b478780c3024206ec673807d1e0600cc00e81290912120c7828f071b5a193c3748e39051504a61388eff00560c1c77e8123004a004443f828d01d204847788211011206ec0328017021a00cc00e920b0f0a0e2c1af8bcb039e04a42c5829c84e30c1c77e80c31df20484778835104e10c1e0b68f0f01863be40908ef10422005c015801105ea18cc1468ff701963afa146c16d1e1e04847788211011201f47818065002e11fc25084a70f6a3c147858837073e14741f141c182423bc40618ef9069e0702145c38b179646ca0e0cefd0246030c77c807d1e06048477882711dfe0a2c0e08ebf111a3bd2145cefd04e23bfc43f816d1e1e04847788211011201f47818017021a00940158011233e144c28e85191e163c242538d091a223dac2e7810b0bc6108c37e4271824621fc0b68f0f01863be40908ef10422022403e8f0300ca005c012802b00620044183920b096609c414587850dba144c28e8efb06be3c2c14682b901d219e43448f05073e110c2c5876e860f01f478181211de20094015801108fe120c0748f07020e3afc8bd8ef4824721fc0b68f0f01863be409081bb19ce3bc4108807d1e06043400880e706020bec77f8efb06a20d840918271039e123c241858b1e163c1c2e891cb09e246da0b6c0c31df20484778821100fa3c0c00b862b09220c2c1898efd10fe0c1c1a8816d1dfd0c4e18580e700fa3c0c0618ef90c5604847788211021a004417782f31df63bfc11f884906c20d442a585130a3222741838f0b1e121fac07d87851e0e464c0e7430b80fa3c0c0618ef90c560484778830b069e05aa185c1211de2030c77c834f060f01f4781849102423bc41088017011201943da88370eb243c40618ef90c560a020b5c07d1e060484778810d004a00ac00880eb01f603a47838499092a3c2c44d8f04818700c40b580c310fe466477e40c382d60c1c0908ef101860bdc17e8efb1dfe0d3413840c382d6030a183c07d1e0600c42488c771e1d0a76278876e82d700c47a6816a83bf2a8c6d0416b806205ac43f851e82d700c428f81211de2187c77f816b1e1a18dc787817100ca01f478184910422005c04488710fae04348cf851303be1464784851d1e1600c41388efb05160d7c1588d1b0576414c03e8f030922048477882110112019400b801106161b8c2e785e11e0d0a2e0908ef10112084400b80651b9109c60908ef10112084400b80650881077e10880fd104a3c1a0b5ceff037601f478181211de2009401580110caa05ac17f81df08fe120c0748f070212041c77a8efd1d7e084e0c5830683bf048403e81bb0caa05ac17f86331de208440448065002e0434145905f02e2) (ReplayFast.packedGroup 6 0x3bd4125804922ca3c2c423849f04e3302c7824085810a063c78684971e0e1b7c77a84a31e16125c78385d907ea2de46558b66810b063c78688ad0022021477c82711dfa04146ae4271810a3be42978ef51e9a3bfc10684091e0e121c0c78f0d0dc20c0c3558f070df224f449c8fb0810b063c78688ad01f23bd40428f0b041e09c477f829d1dfa21fc370827f11490a760428f0b1dea083c249818f1e1a22b407c806b0022041463f8efb110603ec8b142718926063c78688ad1dea004473e8efd05e63fda042cef5010a08246f78ef2810b063c78688ad01f2021477e887f0dc209c413fc067031e3c34456806b002e200c3ff91b11bf609ec8ac8f0504723bdc1d4804f006d02160c78f0d115a03e40358011020a31fc7fb8efb05e63bfc1a58f9d0fde20843f586dd002e004404283851de60d7c85a858b0b363c142468ea9114509c643f830c840f0b7424186271db2211c8b291b11a31063e13f829d1dfa3df41388ef108423c1c77a80fb1e26120c105818f0a32081c0078a68840f063c103429d9dea404415a829d1e1d0ad62108f071dea004421f828d1e0620f4782429d88363c042108f071dea103c7818049107a3c2c2328f0484e309c4758428b90fe08d2138c28b1dea09c41078f0b0a763c0c41e8d1f1e0909c614582711dfa106c15a829d1e1614ec23242b59dea4014782429d84e23bf477a901100220a34787840f04e23bf420d8f0100923bd2146c4a105ea3fda145c017002205ec0d58f09081e10847818f0704e60a2c78585e70a2a2d32145c4211e0e103c7818ef5107a3c1414082711dfa106c23242819dea083c10488951e1509c6138827f881e3c0a139cef5002e17642ed8f171e1509c68a884231dea20f4782848300d23df407d8f090bb6068c13882351df21f6c3ef87d71d5a44ac4388f6f061a3c3c045861f0db214a2138cf7d1dea3c241cd848301f6068c1038ef104e23bdc1ad8f0f0c6e3d4a103c20b0a32081a138c0171dea00448618eff23da3a9c7b98181041a18dc2368efa8497120c61b41f99dea120c25084a71e0a3c2c41e81f884273c0c77c82dd00d203ec23f8017002210cc78784a1094e3c14785808d073e084a117cf0f09423c142538f0b073e023403480fb08fe005c00882491df60b6c109ce7522da45946e283e283bf3bf4373887f094a12747878f05050a09041248ef720f63bea0e7d1ef094634dc69a8efd039e0a542998286839f03ec01a839907420ea47808f0509021ee463b8efb1e1e1b8c65841c7950a200a0e0d0f31ded06f66cd8f0a82e7441c77d417190fe005c00891a90f4e060c0bc90b082db3b6415a411589560b7443f80630c3e35cc4388e41090e3c3431a8f0e81e33c0402084ab0a9a01cc08a89351e0a10bc3cf883b0a9a0b7443f8f710802144c78085bb1e1614ec778816b1dfe04540de80c7042203c4779416b9de2085c70141218bf2186a05ec03f05c221fc7a280791df21e5403791bb00220b848248f451df6392c77c40bb9e1a1ba424d80bb1df2048405e40bb9e1a107421081b91dea02ec77e8ebf002e0044885834f1119048606986370da902fe71f8ebe817b004417f8637224502ee78680bb0c6a3c0c31b8ef908423afc30f841d08263c247808041073600440d291d500f63bc43ca806d222e01f406083e48177126c78686e920750016456887f1dfa03ec783801100e604a40f58f03017e02f477889cd000a147478581c900de3be4313834f074e09fa002c9cd1de222b443f8efd01f63c1c0088073025207ac78180bf017602f40028f0b039201bc77c862720a2413c1f24005939a3bc4456887f1dfa03ec783801100e604a40f58f03017e0014090823100de189c77c4005906620dc82f879f000a4632094cebf10fe3bf407d8f07017e005c00882f505e20bbc7878ef91df618947ce87f3106e04a4781904721ba0e9c1cd851303063c040bd8411216104a675f887f1dfa0bc477c82f51e1e18941778efb1f3a444c3ca82f31dfe03ec7838129026a060c03d80410f0504d600b80110c7605ea094cef110fe3bf41788ef905ea3c3c31282ef1df63e7488987950fde417c1798eff03222d4c002c00500f5048600880eb01f63c1c456887f1dfa0fec78781eb01d23c0c24a9047073e3c12089d1bb0d56004417e81211df61a040898f030c7a453c77b90491dfa0a14016824b03d63c1a090c48d0f72445c30f863d0a363c0a089d1bb0d02044c82490c31ded044e246839f222e3bf48f7861f07c904367f68ef4818b0ff47808041080e3c34456849700e2004407481eb12d603ac77e822b00f23bd437086790f2a1e74413912b06d6229477f40c380ca3c2c2478f03080a3bd475f818b02c63c240d885d7144901f608483fa80cb3afc05f80c7019201f4060801100ca0bd40e440c1812a22b47828f0d091225b203ec06f2199019677a8ebf1dfa030477c807d1d7e0194109407d9dea3afc0608ef908fe004403280e9018601f47148f0509123c0c32384d318c101f6008806520b63bcc03e835f0715030e0089028818302fc06380c9019501f6063847f0b9e4744289858b223a224a032c2ff06023be48bd8efe802f00cc03e8f0301863bcc00b847f091e12242418f0b1e0a3c1c2cd8457098638a200bc0c5026a3c2c0608f0f025205ac03281211de2005c0868ef50416))) (q (ReplayFast.packedGroup 6 0x3c75f84071e0e121c094402f80d23be430f80051e1a003c75f806300220c4403b8f0701f601e4781807108023c04020805f1df6022c171823f00f63c2c25180e9012200bc04a8ef3052a3c1429d8481073a271c778407b88023c042058f09001e3afc73a824c80bf0014786840100e2003c00b8011058e31fc02f83ed07e6149c82c4079800a01a477c80771e0e03ec30f8f0d001e3afc00b80110c56120c1128f0f1e1601ec2cb81351df63f3c1638f051dee00fc03c8795222e390c289851d0a2a3bc4784858702f504d6785800f1d7e018c09a407b9e0e120c15d800f1d7e018c304807b1dee0b1c77d813581160b8c0e2412988ee14e203dc23b007e3bac12c87e70f3901de78680bb1e1e18ac4b640698c3e47ba002c0050c3e12dc00288ad002218943138f0f1e060bd44684005800a01bc0078ebf1df201b47788191069e06bc46b400580d23c3c4568655001e3afc008818f000a3be432682eb00ee31fc0748efb02520bcc7ce8eff22261e543d38183026a3bc4858821706a2266c1194005831e01a478788ad001e3afc00b80111aba0fd478182151e0e1254782839f208e20dc3cf91f51dee00fc0df807b000a060c0bc421581f606fc033418f831e12da0dfc00f1d7e00fc47d8f05092a1eb4783418f80d23c3c456800f1d7e0044175807718fe03a477d812905e63e7477f91130f2a063c781849122b9063e0078ebf0f4e01e40c18041026a3c041ff90b080ef0bac456800f1d7e0044073847f00ee457478181eb094612747838f0b1e0a1b7c73585b3042a086c11f8ef31dfe3bec1b690cb04763bda03bc00f097d01a6456800f1d7e004403e82f51e0e01a407440499e0a456c41b879f009101a62508f05094a3c0c8ad88370f3e03ec0244067a3ea3bda024c00f1d7e005c00887a7224e3bd2007c0770c3e003c02481bf1df9012600780770c3e019c78180491e1e063c78688ad00d6005c00880691e0e126c20a80e91e020bfc17d830107363be477d8eff083e3e7478487f322ce20dc77883e703f3144c0c04069801e01dc30f80671e060124787818f1e1a22b4035801109061b9c11e82ff01d212840fc8f05108e0e7c1ca400f80ee012478782351df21914320818f1e1a041477e81071e0e019c78184830c3e004469b8d35001e3bc41398ed9108e45941f485131929003e03b82351df2041c78381051dfa03ac30f80671e06063c7868ef5001e0b6c6f9400f8416120c034824b222e21c400783e484971b9c8c8423580ce3c0c0c78f0d020e3c1c24181051dfa03ac03b861f1dea0b74125820680ef019c781818f1e1a3bd403b8ef90c4e08d40758105020e3bf4783820705ba120c125c2731d9a3dba11ac0671e06063c78680771df2189c0248f0f115a3bd40358011046a08f477e807d05ea0a3478380e91e0a120c253839f1e160f9481f88a6847b3be403380491e1e063c78688ad00d6004411e80e90936084c783423d831e3c340338f030c4e01247878ef505f60c0477d8eff1f3a418c452423580ce3c0c0c78f0d00ee3be431380491e1e22b40358011037e3bf43738f07093603a4180838e837f019c78180491e1e063c78688ad1dea01ac008807d05ea0a3478380e91e0a03ec24184a7073e3c2c1f2820f0bb220cc8b287dd108e08d42578183216e014602890e080ef01247a98f0e80cf063c0248f0f087e3bf403381071e0e01dc77a40f9a1f23bc2042c03707420ea41388f0080cf0124787843f1dfa12940c78f0d115a3bd4035801101d20b6417f82fb06023be477d8eff047e019c30f827b2362200c45286e722c5019e77a80491e1e0c0477f820d05f63bec045843f1dfa063c78682ff1df2019c16c887f08123c1c37388a510061ffc8d88871037e120424283511e0a3c2c77883a90cbd01260c78f0d115a01ac00b80490c3e18943118ef91e061ee477d84091e0e03ec24386df010a3bdc0278241006e0e641d083a91e0232c47824085831e3c3402486231e06189477c861f010a034c7948284810b063c78680490c3e188c78184091e0e1b7c24380fb0c4a3be43dc8efb05ce22b477a8011080610347808f090bb612d42d8884b093a44ac6ae8efd057a0c22024c08500923c1c20a80f9047a40b477b423d80923c1c0428f0309221054780839b07ca20d487880f91df2041c03580110cc63bf411e8f9d1df508f663f82ef058e130418f40f981f21ee477d91ef23da3bf41678ef7057a2ba207cc0851e0612440c78f0d00923c1c20a8f0107360f948b280690d5622b477a806b002e004432680f9009e090401b86010d9e3bc48fa8f732186082c77e8efb1dfe21fc7f140f98d56063c042864d00923c1c20a89a31ee6063c78680491e0e10542278ef7010a3c0c2488f0107360f944179185020e22b40088efb1e6e08f46ae82f1092a1304782831f057609da024c0f91e120214781818f1e1a369c77e86df01f63bd420c8f01049601248b28f0b108e119413840f984fe24bc0428f03031e3c3436f80fb092201a44568ef51a7a211c41d916507ca0fa41cf85150a323c147858ef10502127c07c87b484ff0214781818f1e1a369c77e81050dbe03ec24886ab115a3bd4008864d1aba09fc78084191e1234f4423916507ca0fa41cf85150fa23c1213fc0851e061aac0c7864d1e1a22b40088da71dfa04146ae86df01f6) (q (ReplayFast.packedGroup 6 0x122c7838f0f1e0a0c0489d4085800e3c0c0428f0b090a4532042c0071e060ffc2958f01229a003c75f8041018e001c7818005005e3be42408eeb1e0a1e5408a8f708013005c008800902f101266ec87828013001c7818071001e3afc002802f1df221fc00b80110306060429d8f0b090a124c2458f071e1e3c14060913b0f4e18a417d8476800f005c0088007018e01240fc8008800f00bc77c80071e0e017c00282dd001e3afc43f915c80f3005c008818302ca442a02fc62b00bd0026024806d00f212240048f0480f3001c7838005005e3be416e887f024606ec02fc62701763c3a004c0071e0e004489d80071e0e00140178ef905ba003c75f887f1e8a3c3c05d82fb0c4e3bec7ce87f3222620dc3ca83e700123742024c005005e3be400780be800f0f74002802f1df20b740078ebf10fe004474b821309063c3c0248efb01260bec074806d1de20a5c464806310e245b475e8c590f2a46c400387a702ce09e2024c02f1df2003c75f80051d2e3c3c1ee821300923bfc180805f052e3bc46ac80911b39017e0178ef9047e022c241800f1d7e001416e887f00c6005c008887122da31643ca91b10a261e9c13c818302ce017a024c02f1df208fc0458483001e3afc00282dd10fe018c00b8011009221c48b68c590f2a46c428987a704f2060c1a8805f82f63bc2024c483001e3afc002802f1df20b7443f80170022085c778804904f21fcc88987951ba21e9c004818302f6144c6bb4049805e0d2c77c402f805e0bfc787800500923c1c371848705ee3bec04582fd1dfe0b6406c806f10fe003c75f8017002201e477b824100be3c0c0428f0b039e187c1fb81811de2085c07e4085801e3afc03180170436207443880391086021202fc05f0c3e47b202fcda700be3c32024c02f000a0bdc77d808b05fa3bfc17f8f0f05b221fc0078ebf00921b84786840708263c0c780849100823af403dc20d1de9012617b8efb05fa3bfc43f804900f61ffc7c8407b811621fc0078ebf00c60432024c2ff1e1e0bdc77d800f1d7e21fc2488f0307fa012203cc03f057a2752024cf011bb2072c3ce402f80de00440178f0722763c1403c80491e0501e60178f0700de004424b80e9115a01e2024c02f1e0e01bc002800f1d7e00440248f0b0932392c0748efb115a02ec7878681017a3bdc879895d126d0126244808d005e3c1c037800510fe003c75f80491e1a02ec78782e100f645ac75e861f007e070203dc00f1d7e005c008821b04323bfc778811302f21e544cc4049800a21fc0078ebf002222b4074849b1e1e0ee4160402f80de00141818011005e3c3445680e90092077c7818da7045e0a12024cf0d00920fd478140498c3e003c75f80050dce21fc6d38f0f09421b24782915b106a44ac803830f1df60aec3f8402f800a00bc78180490c3e18dc78782e100bf1b8c02f887f001e3afc77580390012010401f88871e023bdc41a8613048244ac13682bb0611017e3718483001e3afc43f87950f3e445c41d80b4809300bc78180050606003c75f801121e63bdc01f8eeb0f3a44ac7a88285045e448a017c00510fe003c75f863d229e073c77b8f0b007e12140178f0f0dc6017c2058f08805f18f400884a52245001677e80051e1a01240178ef90c7a47ba017c07b1e0e3bf40248071005e003c75f801102523bdc09a8efb1f3a444c3ca818f037e3c1404a80e905ea0bcc7878eff090e14e20dfc1291dee04d477d8efd005e3e748898795031e01ec783804900e20014786800f1d7e004421884810a723bfc17980e9126218c431a86951e1e1a0449b418f85c6022c03d8f071dfa01240078ebf00c611fc25181c51e1504d603d8f071dfa012403880051e1a003c75f801118fe025c88d849d0db23c047828041126904a603d8f071dfa0124038802f002204a43ca91132266456477d8f0f094a31fa094c00f1d7e03ee01f8eea80f73bf4024800500f3101c7864049800a3c34781804901763c3c03d8ef908263c041cd8491132e38ac11f8ef705363bea024c0491e0600bc0088f0700f23c140948efb18fe003c75f915b106e1e7c07d872f0f4d04a6781802f001e3afc78380791e0a456c41a90f100f63e7477c407b8092004403782f113dd01e6783807b0092004404a8d5d1df23c0c01780791e1e04a471c8efa8253120c0078ebf01f60b8c8ae409785de207a03dc049002202546ae8ef91e0e3c0c0028f0d0dd63c3c03cc2eb001e3afc07d8f4480d33dcc8fa82d4809300bc781800f1d7e01a478380fb00f21284024407988fe3c0c0078ebf005e01a478380fb117626dc0028f0d1a6a3c3c8ab8ef900f23c1424f8f0b06fe3bec03d82c70c423bda03dc0e7063e1f14378912080f311fc781802f001e3afc0348f0701f626dc45d8f0f22ae3be40028f0d1a6e34d421884a9012e1bc43b44069800a00bc0738f0d001e3afc05d86f3092a3c3c18f8f0500d201042098f0080d30aec03c8ef900d23bdc14d8efb0d02221203cc0770f2a46ec4038f7304f901de0078ebf23563bd2034c39f1c55017e2ea8d511dd500be0348ef9000a3c34008802f0dd61bcc18a8f0f1e0e0bac3158f0300e2102c2008f091e02017c63f80e91df602542d885db1de9017e251849d1e163c14046807a805f01a477c80051e1a00bc6a4831f1e1e0bcc177862b1e063bec77f80051e1a) (ReplayFast.packedGroup 6 0x1e61fb917480ef29b464f400980123cb479182bd1e55019e261847c80cb019479d819b1d9d01960c481911d8d018e0318f7f03223b6a031c19f031a3b4a02fced11bc101262b48e5c80831dec72a403985260c9c1bd8362805f04dc73040179c8a29ac6018964802b089c2e7401385521a4a008c44d0d25003e13081550689003605780d3020641dc159400b88ea11ec08180ae801300247ef82c31f81002616282bf1f7d001e10f81fc800b1b3436a84a10d25000e0038ef1001222dc0068ef9000e3bc40018005001647d477b87d31be5002e0068ef9000e3bc40078ebf1dea062c00180c9000a03ac77e810b05c20b6c0058f0f1df63c0c05d87b9053e195430f86451e0a370c8b08e948013003477c80071de2003c75f8ef50316000c00280eb002e002477e82db05be3bec77f82490f4e00443ca8a871de500260068ef90006001c778800500123bec3e980668013002477f800d1df2001c778800f1d7e3bd40c5800501d6005c12480111de6267401c803f1dee0b1c7554009800a0424783800d1df2001c778800f00123afa006c003002e0ba41718eff1df60034779820521a100360038ef1000a003c75f8ef5031603ac0d9400b80060b6c77d82e11e1e0b743e38ef88007000c0078015000a042c0058f051dea003478180071de2034c75f80131df2134406280c31e1d002e0038ef1001e1234245800a8027001c778800f1d7e062c00a8efd00060034781800501d6034c0178ef70482453c6dd8f0d1e1e071c009402f800e3bc40078ebf0316005477e800501d6496c0b9879d2256005477e8003001a3c0c00280eb0f721f1c31e8812802b000c06380071de20014075800f1d7e042478390cd001a3c0c24284871e163c3c32381ce802700140758192801b001c778800f090612442478f0700173c3c0328f0a8007001c778800f1d7e06440038ef1052e000c0068ef900260014075800f1d7e018c00590d28027001400b808b01123bec7798249002343440519040801b001c778800501d6003c75f8ef50416032a001c0071de20014075800f1d7e3bfc10b8ef50316000c7718ef88007003c75f8003001700fc77b8241000a034c1414003800e3bc477f8217001e3afc031800501d6452c77f80071de2003c75f8003001601dc3ca910903222d4a004c0131de9001e0078ebf1dea067c003807b00123be48f7874900290026008801702f201ec007800d0012445c00280071dea0424783807b0a2603ac0078ebf002e120c86e8e4307d23c3c782861f0c4e3c347e78efb05c630fc10781bc802b002488b8005000e01ec28980d31a6e34d48f7861f228214dc7818e3d07d100360dc85311e0500263ca80051dea03ac0078ebf033e1e9a003c07b000e3c0c298800f1d7e3bf40b887db00f6001c781853b1e1614c47848efd001e3afc77a81a1041e175c14540079dfa001c77c82dd00f6144c0048795222e444c006805f04f600541f3400d801e042c0024009801e3afc77e80071df201ec289800501d60024785852d06ed002616e848f1cea0014075800f1d7e018c091805f00123c1a003c0170022001c0bc400998b2000c775400780f600140698d371a6a001c78185370a7e4502003c183000a03ac069800f1d7e001c3ca925b02d1001e03d8513000e3c2c00280d30012187c1444009891e445c1f44007801e005c6cd4005800e3c0c0068005094639da002c00d00923c1c0038f0300e200bc77c8005001e3afc00880091de2085c10882191dfe3bcc78590650122342477d8f0f0dc6010403c87f68083001c781802f1df200340048ef1042e3bfc008807120ca3bec020879522263a22004c00900f7005c00881808083003c75f82ed000900260038f0307ee010477f800d00923c1c00480071e0601c40078ebf000a00bc77c887f002201ec778821104323bcc78580910a56342478490b11e1e03d43d38f0d080203c203dc51300923c1c00480071e06001443f800f1d7e14c429d8f091e1606942ea84ed02e23c1442384af02da42da020c00d000e3c0c10b821b01f100360248f070012001c7818071000a00bc77c82dd001e3afc43f8011016a3bec0428f01008201ec75e8795011a00348898f0504f21274832834b1dfd021605a8efb012600240038f0300e200140178ef905ba003c75f887f00c60044042916d011a3c1424e80e905f63c3c05e861f1ae502f60038f03005e3be4200892f0c4a3c3205ac009000a00bc77c82dd001e3afc43f8063011645b4042c00f1d7e00140248f07235201ec78080071e060ffc0b8407b80823baa024c009000e3c0c0388005005e3be416e800f1d7e21fc0318011092e021405d88ad01d20bec77d808b00f645b48d4804880f702140038f0300e2125c00880bb115a03a4180807b1dfd021678780071e0600140078ebf10fe101c20281711e1a200c0c94009800e3c0c0388005005e3be416e800f1d7e21fc008847f001202140b590b11dfe419477d80b51e0e02f478783fd1e02010492784070f2a3c3488986251f3902d605a8f0b000a00bc77c82dd10fe003c75f8009010a05ac77f80071e0601c424384811e1e3c1404a8d08817b02d47858005005e3be416e887f001e3afc004808502d63bfc0038f0300e2030468440b5800a00bc77c82dd10fe003c75f8009010a05ac77f80071e0601c400884850926))))) (q (q (q (ReplayFast.packedGroup 6 0x24243548916804b0064494869f12760c64353890880330e8c00c839d124a2504012839f09560d8c48c855b175210442b9891d0e6a136c434807100de21dc40788530ea21c842e1892d0cb21854494402580da01ac20e839b036e234a00cc94100320dfc1cf401980d6006403681b712820e8c00c807100d6109c2168655004a24641d988d3004e24741be87911a71009e49289190ab6195483e83b90b520f8c26e8751116621bc06e4025879a0f1c49486a5122d00664a080190ae60e7a00cc3a3004a2494036806b123a00644698589078e141c48b834700ca009c256893a8033250439a8025082e0ecc2a689250afa24641be885510a222cc43a875100320f2448b86b9127616bc8ff40198052006449483a107b500962a6894100e201ac21480250afa15cc1aec655124a01b40358919123a1cd43a888ab10a237e2012c06b00e210a432a854d07462504012856511a6247469c88b310de234c492835b174e239a012c54d12821624012897f06ae2362012c94100d601c4214865507460f8c3a888b310de24941dc84d909ba009406ec8d3124242b447383b708e60d72012c5a9070a037c06e802500320d0c0ac83e51c8a0e9a1f2c98306ae23721f1c73712210ee632a89ab1156214427f812b1cbe0ede06f80dd074f0e2c1c743a3921a25041ac88d306cb0dfc1b243a18cba24ec3bd8aac873f24441ab88d2873b1df41cb439b80da01ac02f436b86d60d12013c77b004d0e664c28e54872b439c1c9438580e201b47fe437786ee0d12013c9850032009c6ed876886ff160c5d4437d935e40321bbc7230a150dae391850e86cb2354038806d12a615cc7ec91f086c715f40a6888e86bf01b40358573036d0d761968c4886b7054c651850e86a324744d0891886830d341a58f8885b30b647e3433d9b521c7c7274325855e0dd2189c7210e2e1c74391864f0c5e23f2025d04300950c3e1e99182861b19cc1e68566861719bc30643098e56046c28281c6860f17f4120861685ff1d9c37a42fd8dbe1b9c7f442fb83fa00ec85a42f78ede179a178c5770a210bb6811850e85d7086c28641f589ea13cc01b409d8ab62d1a021c04303ea0272174c5510ab62d32173c3a3079238dc22c42e3a3ea430c1c742e19f7a3edc3158fa684ef19cc13b42df8026128471042dd8c0e0a9c34742db97120c6a16cc34f1f190b16035804d21150b0616082c51486154451c42c58aa6157c61e42c1946e30b42ac8c34857f402c3708fe4857b038c06882231ad10ad61dd8c9a853f2c4c58e855b16190a763bc84c90dfa11e4080829682c316640b0850a85371c5c390864a852f11e48b88474851b2f345f8428b89d6055a142d0750e3e3962140c5f912b109fe2be8e9c84fb15f4748427b902a21841b287030b2109e635f897284ef0f246a542738ab62602138c5ef114109661e4812084a7128422b42518d2e1a6c5f2424d8d963732125ccdd0849092620388e8847f070c26e883f1fb508f6099858e825b08f455c812f025a2fba11eca59142604cc51a423b84763ea43708fba84771b9c36f8fac846b2ccc34f8b3684672c9434c8b288463186c2008616845f314434c8c56844b0dec8ee421b8276052c01b41658e72059205fc749017d08662478230842f1cec4fb41e38892078a10ac60904a5084e2bb8ad2832715f40c942118efa33e2107c77d0bd108362688da284170b2c4d841f986320b420d3c1a71ad505ce2508e38808b1dd44f340238ebe1d84253843520d2479402282f502e61bac74f88ad07ba008c1138ff683bf1cec42f41cf86aa2eba093c59d024d072e272909d0b3e07920e3c0592149071610f90648383130436283f5132106fe261890a81f31ddc07c41bd85fa0a220ddc37b19d106ce1fe864c834b1dec18e8671214503d618c80f5195106863bd8ff48337139c26f419382960f3c286418f8ce6405a0c5c77d205639420c4c3bd0a1105ee27b875082e7129c369417187ee1d24272854082db3a3455f831a82d719b43f4416982d2340c35a8d0482d31abc3588d0082cb17d448f4135899e1622094c5f902470f2473241158d261a3417d86d4822732d48e7410d8a8e045c5c1410b864a0cf207cca5520cd012e02581ae81db421c07640f584d6485c13740f18b721a4a070c4a7044e080404880f513b603e43b380f501e20c0410084a701c2042c0868e291a4211e2086c76708a9042e0488227002a1dbc128859b08f1038607c87670e561cb407a80f10602089c10082050232024425380e1002a1dbc814859b0bda34b42c1815d20de007c4e9904081c303e407a80f10602080410284a701c238a47028d2c81c31d9c395872d0232089c18084a70b7a42d41b68d2d08ae205c69080e081f30c0411382010716076c27e91d081eb0c04113820101f20c041138201040a129c08580f501f9042e3be894481f303e48e540fd8ba203e60ed838a81eb42842b78f9281e34444684400d8bf200440908fc504860154165800c81d701c464b40cb9422032c09781331465032e52b812d17d1032633891e8818f18546a585fb14ed031671a82630c35030e08c81e48183014c05840bf8ae61ea205ec6a90d4a2eda05dc69305aa12848a240b5806a0ac415b82fb2345028e3038010811b00c400e826c8117099c73140898ebe1da2042c77b06321bf203dc6c31a45) (q (ReplayFast.packedGroup 6 0x70639183311705053e8338347029e0e9a0d9c2270446150a003c74f036622b4001803b05060704258866501de43fc0e883b30ef60e4c1bc800710c604ac28141d181de22b4001803b050606cc0e084b10caa199428083bf21fe0924036c25f06ca01b40e842498bee0924280866507a21dec13483071e86193214dcdb508510a0e06980d101aa0e2c07641b391c203be32a88ad000616dc3bd8973155a1b141b681b31caa1c74759858f0e3a419c15e85510f561e6407741b38b6e166a01cc3550af1000e01c85b70cca0efc1e880030a02097c1d98ad10caa1dec14181b30d561cc43bd88ad074e1d3c1a1812b07260de428184ba816f02dc5cb8699173102de34e86a7189d02368338343011a343201cc655007202dc470423381c60acc2b441e1862a22b432a91f51c16121c2b4836c8073163c32a88e10ef625cc3628aad063a000c76184c513d222b407481e105360af48fa8e0b0b3215a401c88ad06f608ca01cc65511c21dec556831d1d86131445681e10ef63b0c4318233102a163401c84ae85370c54396874d115a195483383470e461c7438b8721065e0c4c8a083f707e20a6c1d382c50dda016c0a48589085d078614e84e103c221922ccc6550a9a0ba43a483f71dde193a2b4c3891c2908ce6b28569046502de3bd84c5155a25cc84683c701360c743628e0108fa008405740038b362b442db86650a0202dc08980030b3101e63a480788007000c1aa86a915e9000e5418af1161a000c585459b939e166c4c344af895e2b9a2cdc69d14f9166656c835515ad165e39a8737187513b627682d0809742740a38205009607fa024c21b0091026604c83551809164624083428133357c57840578bda015c1024003813204cc001458f96321a7456c41b383661bd20eec1f503ba1692141d1f5214e0a0a2c6cb6916522a4c13d8b5e8af32c0c2b7c69d15ad15a61c4839e8acf0f0c30a4479814e11e2128c2511605154602a8059040915162a2865b1d822df22a2c54519fe1a6c645454b87a618522a2c6970d42322229fc3930bd20df42f6453b8a762cec2ac8a1e8a7715442af8a208a732c0432d8b04813b02745b545338bf617f4240453181c614be068831e8a5b3adc5aa4359960a0d64516452b8a52196c34b8b768a53408457644d781a6039c26b4505894e17aa0d6c65513ba133c00e83d1035a141421485830f31149e240850e85df0acc1778a748a3f22b432a83850a370fec30a45198ef6022228bc6c12285140e4288503118d145640886f48a0b22b432a861d19b20e12175c3cd0afa0baa27fc7650f1e1bf227bc0af23123312276c70105a50bae32a8ce5115a185438f85fd05d50d9e3908366817302e437a436786ce185a266c9710b9d12f626684bd01d1136619d803689931de424584c901720a72239c57d1ce211cc746416389b616bc0598eb70256058c0d744d58ab62d02268c659178a156c5a1426d806a0084136406180c2196425fcb0106b228a225bcbd519a112d60ea8fea896715e42f644b18ef622b432a836d214e03a20f0c1e1053912be34c8aea83ef03440fb44a98ac21554510406580ca289a24eca071885125e26084d301d1124e4f888be85d30ba459d8555167d12060aa84808923123c28585090782086a247c4e906ba086c1ea8510891b173c11085a489171de44dd44899fe6142a243c6c507ea1932242c22701d107660ec885a8903050401b44778bda17a42df835e88e70ef410d420d8ede0832236c583031511ae2d78bac88cb1b9436d8c1288c31a5c5b8445582320562227c44b0015110e229801284f70dec67685ad038609ec45f44418c1e39cc0f78980887f0e747288dc721ce089c10f8daf10ca47ea206c153081a142a21ec0ad0401062e88a818b041d10d636486cb01d110ce3649149093a3732212c50f06d613ac274826104b600da206c1531945102e10f81fe86130794061808d1cc5006600c830885db006417641f5803207d2175c01905d5071e00c81c68437006410d424b8032092a0e2c0190389062e00c818a818b006406240ed803203b203dc01900f5101e00c913a80fb006403e4199803206621fdc0191c690fae00c90a88557006415543e78032351a1f2c0191e95075e00c81d687c7006464143db803232ba1dcc01919190e1e00c8386876f006462f43a7803231ea1d1c01918dd0e8600c896a873f00644ed439b80322f2a1ccc01913150e1600c8e8486ff0064832437d803234ca0e4c01903910db600c908686cb006481a4363803240da074c01901d10d7e00c9028806f006401b435d8032408a0f0c0af00424152078c0ad05a9028600c8f5b03c2393c226836d01e21a4468484cd014211e21a8c2a9174a004a1a4c0df06da3d6a06fc44d00221a442ff8d1081bb393c839871f089a00446c985a2819f00642dc409f8ad239c2038c019011e32fc01b902300df0f04284406d8032053c63e406b8ef2240a032cb7506b22bfa00cc06500321ddc4f5891c80cb00641a480190b022ea48bb80190eee0e62013ced5033e3e02012c191031a3b7200cc019073e250200cc941003219541bf892506be24742aa87350ea222ac428802502560d440a68952804b250400c837f124a0d7c48e855506ba01b40358e1c8033006406f80cf06ca0094013831f0053098c4d44027803201c40358319013e) (ReplayFast.packedGroup 6 0xcf20e0c71707ee0702300c601179e1a7c5e3462182aa11821f6c60707d9173e63c89be87db033c1f680930b9d0b4631082d119f9182e30280b5816a182a306c0d301aa1b521f6c6cd019e1a1c06c860c856f1a2415b43a987520fb408a42d18d3e1a9464840ff81fe0b42311c95105262692310c6a10d3e321a230c35d08c1113e4d3807b0b9d0f061e0844e8c33078c0f480368c1b18142e790590da9182e22586928c07471c20f841908f9180635186a719f917de2258cde81d716ec07540a5a0d22e0c01980a48beb039c06a831e88d3450c08a446388c611a47b245ed8d3217ae34b8b728bcf2a5c58e8b6d16c609ec59645e386ae2c2a2d9d1e5223e431c380458d945e16cc58e419f804a067c2c645e186e624522c8c3a70b21175e2dc84ba8b1b163477086231dc9067e012819f032217567bd86271ef103de07b87a68ba3001434745cf8d1e1a4404a80ce8b971ddc1cb45c99e323e922c6c6250ee1009e2c68b18804b009401344af895e0e4a010c033004205622e1c2c713c116fe0c6834f1dad16ee02d805d068d16e615f90151fce1b8c80445b382ce2d5a2d8c0e7233514be113801501ce0e2a194d067068601648224103872e0e4c87382f30a5d011e194897707a6333453b805505da011c05780d5020631d483c452b8d2e14aa1ecc37b17d90f5e13190670e420cc4197861b07860f5c01b436b999a0dac1ec83a28b57051c6638377043516761318f9f22f2419c1df83d1074d123e4bb8047091e41d22cdc3d31ccd0dde19982a505fb0dd451880c285e30bc417e825b06ed16661bd89b88b2f0e1430d439592ee0a1483a83d3072a14422c4c67113f9031613183cd018915a65b8869f16f90f161d3906686b70d6c50683c5029d159e0a8813f07f515868618f731c290f6e54683db188d157e5c789811725151638b81c08a671c5c0e083ef074d0f8e7cf86170e420f8a295c69b18510f8e5d183e28a3f39644bb8533065103167c780c50c361c84007423797d608da281c763211913fe2aa85aa873313841cc429b8ce20a6a03cc66900f111ce4ad847289671df425944f78ebe395a1dcc0d5077113862fd856689ab13a460b40bb81761a3a087c0f3021d0fae7008cc0818b3e7c06243b981b60faa155cc150555053e1dc814e845f08bc34f8697189d13467ac8d1d02f912d63a483f709ca15945c1446185fa396a0e8ca0d03a10bf61e783bd09020d747f7423397c208cc0618342857f0bf415f44458d5e085a1fac0d109690e560a084e906c90c4e0a2872d0caa3acc1a38313088a0fdc027805512ad000e1ca80030e9a0fd42308656881b15dc20644c9844e439a25dcb1b06ae28b225bc2cd207112c61e486150e323952230c0030caa11842a2852b04c627f2230c5b708c105c62b28170895f26fc243c223036d111639688ad0caa11121fac003072a0fd42db865508c342043a943f587ea197423043f580060fd45b9444586260fc41d343f580061a645be42298b0639b20ccc77d0451029e23e84750156029c2228198872b0e541fa89688877316c57e4199870e06621fac0030876121c2db83f4835b06b42ad8561146d122e24583551609122e5528bd6890f0e5434b8b34872b000c1ca8b04887714e4552865b1d910fd61fa865d17b50fd6001874d20660e560018aa4871b06e408b81b686df0dbc074431589361b4a14dc3cd0c390a0e1e3847c84930f3c02c8510831315f4285857d0312086a115c96f096d000e6e38002842b1c3c18941f3880a0ec20f8c1f10c4e3d0478881f31f31078626289fd07922ab48c4847c80d71ccc2cb4003800601ac456865503c2046c5d183e304be147c01983b8835b28f42af8c2e82371c84197833100970e14732400782461c64341400380d6000c3bc84cf000e17b42a6804b042a018651383571629000e003806b0006195401d877b00c2046c470417f964a1964593411b898a2ab472a89e501ca439c8f240618006018205cc22b157e10aa003c8e100d6165401d800680d705fc32a800301721de4267824900d627942528595035a1284253914712f21d34456908f071a438427f856b08521d2c1df83a70e520d0c4d481590c22046a0bfc655000602e43bc84cf049201ac4f284a50b2a06b44bc815b0ef2133c03589e50b2a129c0729147071a43842b5817f121e285c1aa8a188493195400180b90992238205cc655017209241e6861d12b217f4390871f0caa3394456859104d2064c04c40b98caa000c124877b11c2131405c809a84930924141877b0ec6000c711829a852f27d45f44249852e23843bd80030caa092214bc77b000619542628aad13ca1bd418e84a1052d0a7602a84f685071d3c141429b89a213545e442838ef6000c32a80070096092684781e1034a22b432a89a904ce097c28f803307ca438402087190ec21e84732845d082213fa0f0c0390b1d012e470800780061dec32a84c5155a279407283948007000c00388ad009607460a9835b01df0d0c1e783bd074d012e001800701de012c04c402382ee02fa003c0070ef2133c32a81d10e52140437e806b0bd647d4011843a83a3074400382490f7e07841ce4249800e10fc00141d18006001c13582490b2a133c4568655073a07441fa8487100e282400f829a8493000c3bc88ad0caa122c55686c503a3394421f831d070d))) (q (ReplayFast.packedGroup 6 0x205c66b8a7683b3105c20e8a8c83af1dec83f41d5844e087c0ec41d38e2238b20a1c143177905fe22681d50b4503b63bd907f134e03b41c486e90712269c1c3807b157503b628c870f0ef60e441b8831d03a61dec83f89a700f62aec07640dd844e0e2c17c8bf48157081416586930d1e12841d640a1806a202a04ec24d03ad009e01380030cba22b4348874d0c1202740508b1b0cae02ac2ff8a9509ee07745b540ab8c121a9c1fa40a1804e000c348809d09ee196430484b10ef609e4380817f162e2f145ae827b15210276013865d0916009c32c86910073000c3bd82791d91009e04e8039004e26f40f1409d815600e6013875f007226f402086da80731a7c013872b0a32122a013c0390142027406e8699168a2d7c5b48b9d004d037606e8355013a303a06ec09d0d29028604e86910332078a04ec36f0142037434f809c81bb028401c836f135622ac459885110c221bc34f8b4716c22dac2208a9481430dbc01c80a10146371c06e86dc83d31a0461940a39122156c35f40a180720dbc4d588ab116621bc0518dc7014203763538ae315ca2b7c53f827b173a2b6a051cdc708f222cc43788ab0143218442886a703dd00e601c80a1170e07a44de86da814318240508569014200e4348860903d20cb41b980dd0f7e397c01e808d04da028c09c41e98dca028601c86910962194447180a101571a541aa8c0e8143194438680a11ac900e601c8691015612440f484f9137a037c74886fb13b2197c2a6859883d300e43048569086a02ac01c86910d3e2cac5a38b6b06f6156c19e41e38d322762055c0390c1208bc2488691086a07a401c81e3089a12f426680ab04b60e9c0fa9089068512f601c80b6892300e43724435807218242b4836f8d2213dc0cc8098816f1a7c31a40399b8e12c41b780390c1202da1b7c9d70d2212c41b7843508f30d543538ad6886b1a444eb836f0d4e2b621b7c77b06dd0cf685e833d19e50f2e792862b1e6109ce2be849081bf3a442bb80de849b0abc15541dd83ba0f2c1398b6083bb17fc25e80ab089a078c1268dcd00220a9c01b81dd086a0e8423c4567855e0bf2266c0dd03d202ac0f183c4897b07a4009436f889a27fc386870b0b3e16946d482210d8601ec25e8478856b1a7c3538b8a814f0dcc0538373065a12e4263838715420dba053c2b5014d0f2e19682de815702ac1e58fc486a324cc2b38f8a8027113400983510e3e028216fc2a91c3e0b7c825838681bf11342738d29078e0c6c7ad8221099903761548e1901be0372139c27b165507be54c8b95171e2e4c2ad82730c1e07bc73946918c121bac34845e38bc62872381c6a914291c0672f803d065a0bf234ac6991631165e06486950b2e225a37dc4bb137a2d1a2cbc6eb0b2d1bc657a835516151a5634a80c90dd7371c11a46958b2e1a52374c0d5073d1b9e37383550d4a2c2a373c6a515e91b9634f848a8db71a7c25d459791e2165a34ac6a70d4a241434a417782ee1b6a0eec01d03b912c63b0804087c7098c1f140d78a262702037c4e900dd01b606b806c80e3014c03843498efa12c20eec0d703b9015e3be8056814302841a480dc8dc30aa47108a31086a17421facae70cba2bb20fcc31d0ef60fd44ff836d00f61c2c0fc46db8b8a47c2365c77d23cd159e3558e248a2f16b45dd450f8bf21a4c28b8e368a031c7c2b3850e876b44541af83b48373057c0dc420da12e0c7c23b820c84a31ca430b87190ed107e6228868c8193032412886db03f21402064c2510d66032424586a11615094636d86b306aa1b2c0fc82508db71b6c47c86db0d660d5440c46dd8e9a0a7a36dc6cb019214aa33ec67d17ad1b2e35980c906aa1b6a362c72917bd19f63508bd08a571b1433e45018a561b2c62b445f87a20efc0eb41f98a02117c0fc46db960a1a8457a46cf8c36159c4e1445f8ce2375c042849b08bd1b2e34b86a1184d1b2620d841703720e3460c46c58d461a845c646c186aa2c3a35fcbfd15f91af621085ce8d67167435946b78efa27fa359c8f10b2e0f2473d45978b2e193234ac6a50d4e2e32326c64d0d231a943538adc8d17155c5d34689873a394434484c914051a263be81028c9b2b9c3548b328b2f419c3908331065e165a2a4c6bf19963f247b985490c9902ee15380ba8bdb2db4517855d169105ee39a817a8ad317b42b446858ce21872341c3df0f320b4a254c4a9145e2d5c2ab8b6c829328b42568a1c827304e40a4803686130cb41ba8a31061112de0a28347072e081402a84b68d03156c50f465b8df633ea11ac65b046a2dca33fc65b16e508d635082348cfb2e6c3548c288ccb1a8c34f8ae68cc713744364661850e47b4841465f96120d5c50d42f18aee0bc43108035065e003e007906704b6164232dc6a50469166e2cd8c3d0e7e31522cdc7410e863322023c59b008d192e12f804a8c83190457686a9166d15660aa814107f62562254c4a9169a1564512464797e64382322c2e916da2d5c2a78b4880970fec02546438caa352c00146418d461a8456e463f9f1e12d231ec2a905f918ee4808a008857233c23d40ef8aca1394077850c826b10a409a842a8c7301ec34740b5819e02d401b4637894e045231ac6a717350f061b9815507821202319c0bd1901030e5f0862f018518c626282828c5f038c5644629878600da19ec5a90d56) (q (ReplayFast.packedGroup 6 0x378c7ee8f9711820d3c43d862d162d0e8635886af16ed0e6602782f5196a371c1b8cb7f0d2e2e0217ac033005600c41f242659a9600cc027901707be43843cc80d5020e099423e845912ea336c04c846284cb03440698d4b006600ac0189179074e08c61598343071e04648d941ef87de1ca429b807502ea00dc82b85fd0461077606982f50fc1076624685c682b7056c0ac80590f7d04760ad8157023a1422050c9490141071608b850681db03b40568199052e07bc03340398072225a093c3650d6500be0ee83990c2636e412e8265074200bc730843d0232049c0e281d922a907160ee8371087a0e643098db9151a108424a81d9016e07141f3821d036d071621e8f1b038a0e3a0eec3a106e200bc2498e61087a04640ee8143098d0e861b883d683bb398421e8119015a07bc0ee84bd03b613021ccc39906e302541b8439989c20e64730811908790dc61e48db8805f02b42fc816f07ae0dc42a58617005e336a1b8c5f911de05bc730843d02320dc40788121054e18a21b8c16f0c260dc41584313998613b2094c6710252143c6a542cb8c1a40ec27641878742061c1ed4237845a117a10bc671097d02761c3809c83c319c40f040ab96ca2d3c2d78b7301562a3c11b8217144e0c4c8564217846e2d945b98b4f0b5e085c460880f05962dbc5678b750eee0cf42c3839316b6171c1bc81bd09c63f5c58a834f01650b2e10b88c1101e1cec0b58b7508ca1d4211bcb65169e15541d68b7481572d945a7892b0596155c2aa854f144e2dd45a0823701550b2e5b98b65169e0b2c189c873204a085e222821715662dc43558b6f1c622c941128b1485972dcc5b28b4f0b5e1cec16591ff16ea2ccc1898445042e2acc5b886ab16de3734218844d16b6138c44486df02650c4e5ba8b4f0e7623044078751204e225c189806085972dcc5b28b4f0b5e24ac11b8b3323fe155c2a78a27168202ae05582ee846f2d945a782cb1682153c78e823716e6131479783f116b50b2e5f589df16b6289c2ab82ca846f02b45b88237088a2d0445f84db0a9e214440d455f8b5e45f410b449996ae0d5457c448589321212283c50719ad0d0600f901885b30d0416c45519f023e0c00181688a6b162c2e3450580fa141228ac06d111512de13582571c2d125e0a8835c87371d1433342df8bf223bc15485f707360b7a22fc55d096d0bbe2f58b70856f2c745d78b068563099412e8036835b14d40d68c350aba312a0fccc2118460be460f40f381e61e9a036c24300da13140fc91bd024619c42fc82ee845731c40bf822a80db01b42a891bc83cf1454214406d8e5219c403687790cf6079a036c6710486024c1588d4b00ba0efc15b8e7f08be0ab424b806d04d1117e338877b03cd0ade33882b11a96090c049855f08be432c15b86f88abf090c3c587ec856300ec65e41e784860ac48658cbd0d861bda099c55503cd042e09981c30216203470342b5879217e409185b7022a0ad472941858a9e16bc26d82170eda22fc462885110de06144be455b8efa388a2a4c5771d3914fe5ec8353163914f61fb8749021907a62a6820f035a1534107835703d114d60d68a42841f16f410745298a6a14f482b4351915622a4430902506a1145e65d8573208513e631781e517c1137e1ae850c88b7129c22d415f8c46282a048c02b0036057c06d80d90dae023c048897b138a05a42f28906899b19dc32b86ba847708ec7dc8fbd0dc63eaa263c3fb13f106be0d78d5b0c29118e0ad8b39025a118a25fc3cd0a021852017c4e1005e0e621acc16906b21ac425f41af9a8a06ba1ccccdd006e09941cc44c1824233c225ec5fd04ba186a223c44716d9093e13e847309ce007c82b824e896f39cc84f898089270f4c3674491996a0fea23ccb810d462bba223ca4115f9110e2fc85d0856f1c2434382b71909110627387610e5622e453d44358b5e177475c8d8a882f14a4351869715d5102e1ce85830a7d0fd630284430c7901ee260807b0de90fc65468c47076610c455b42cb878e2a346dc84ab05950f563c9884e876f406c84f868a875b3c742b443a9888e11d20fac1f508960ec21b8c44b1b710dbe03783b707aa0544288433d8ec2249a17cc493042d0b2e2188866849f093c07f4297878e019a0cdc0bf052d02ee353869f15d902ae0a38be30336137c1e7871f06ba02ac05d428b859611ea13cc0e301ca1b5a126d0b305163a720c4c35d031108be22583bb08e907e6054896683df02b473081ef0401061e054818683c718dc34641d7889600da0bfc027007205fc3bd81e3096e075a0f1c17f0ef600e4013872d0c12028c04481e282ff18240bf823483af1a942f1417f8072182401380a30db503b6056877d1966395206ec44b0776181427740b7898e42aa051c1451596050c7308d988073009c05186590dca00e432a8dc70ef6000c45683971d9207e42a440a38146371c37240a38dce026405189df004d028e01380a31ca2062c1bc854d016e37c443240a3804e09e405b877b03ae03b41c9824d01ba1afc0518379081605fc4d58cf3025622ac2d6822f0d4e2e1215ac447093611d205bc2b506aa02da13cc027007609e43bd902f07261afc0518379049a087c1138cf30d321a9c2d0851684f3182456a424da1da0e4a117c85106aa1a9c2af41f587e20ea20f7c11919ad028605081c683bb) (ReplayFast.packedGroup 6 0xd0c5d88bb9057a0e3a083c02911e21c8419883850c29013602e8029009903f62f18c2a81db01740148a1900323e943ec830d202e1c4c2a68ea10a5639941d98411133e1aac0fc80ed0d522e42076c1850d522e3a02ec05f14323e943ec830d202e1c4c0768dc71116399402e8419196a05740be890e81db405c18680ed143219f458680eb161d03b61e486150e263e9402f406b80d6000c4f640eb8aba16bc39d91f900ca21440c690f680cb0cd48fc4019803200244408a2e803300240328027003201841a480290e06178a00cc74d129e002600c856d0012017e04c82b6801300643be856b00120d0c1a383310a8a070455483ef0bc206541d3817904c20af41cb4009803215ac3be806500122aa419f80ed00bd00262b6856b0e5a419c3df80090e3a1c5c390832f0a8a070448a83ef01d60b1421784cf0986165c16840ed822e0ca46a68d3a803304242a680ed1102019408380fd0032035c58e8b570b1a2d243a184db1e2a258c42785a90b6a215c5b1852507ba08541a190671f9a3432084c0ed1102019407e80d70efa2c745ab8b4919c6258a076c10709a21df42bb80ed02aa191c02f410781fa22040838353160d041e07e88810a7d03f604c835701f9006600c8881020e026429f41079102006458e80fd80ca009c58a834900522c2c026c6a915b10066440877d06a60d5c5bd859b160e16344a184d10cc21d2c026801901db328c7f740198aee05543108647006a1c6c61283c5048e0062026c88106ae01941a98b0709a22d5c2c680d71692136c0978f150aa6258c42785a90b6a409442b8b630a4a0f740768fcd02b2056c2dd8b2d07b22e04026813481db3cfc3138f3881af2a0c1ab8a9680cb0194728839d222a0bcc06b8daf044e03a40808201076a089c07e40d79ca20e74179911503161df40328109090a107c6ac838701d210fc081821f04020b3412881d3080a15dc440856b01ae1c6426687810c91035e3b48e55178602640ea8a05039e290a032c0db01ce03941af88811ca20e746d784c90efa1d8c72a839d1b5e39b42bb8e510ec617042d483790a9a02645ab8b4901ae041c2ad80ed00ca2ce41ea8368820f039406d877d0a0a17d417f912081a71cfc1f0852081a3096406440cd89ba0d42065c3cd0c8502be53b80af158e002a048c73507a6190c27f8133095610c483c407980a604640fd815680ef19bc7d287130245015e37e87991cca21f41d581e680a30e843c6404399763f441fc85a0801327f4064901723d22dfc34d8b38800b405c00289fd0192015c0218093011e0b54456808f0126425c00489508087001430e8419079a0f4420184150766015c00289fd019247a480b85130c2e3c8403b872107f630247778b7b022e047c7b18175068a0f7c02881fd01a6035409681e30da2010c63440779e420c1c1434057800a1a14445840307a21064777805707f605d40d290e080af00144fe80c9202e250a002c2e3009e01e400280570122001403b82e300f2013c39483fb009618540918243082a100c0d286b921c2032c22781770a1d032e3bd8279072643bc6984091800a01dc027809107f6185420a88cc812300141718079009e015e4c980cc800b0b8c03c804f202e015c2b980810196105420183c9079a001406c80db02de033436a8263012a023c48a8cc70e461c5c2a38083221a02440838930800b032c30883bf079201dc1c282b1000a090c068410785463502068c68f0ea5010e0fe81e307e2010c1e5846719221ab46474005819601dc1c282430c220b8c03c80d106020012068c07701960e14171861100f2090c00286cd19860e3a065c2e300f2032c027802d019a098c7c38721198e2452066c02d0bc209a2065c077009e146a02bc077009e438406683fb0c2a01dc02790e1019a0fec125810701aa0344069879907be0b8c03c901708060f241e683bf070a10641b2824319ae183422182e702262dec00181a300ae032c09b8f6c80af015c17d413783ca032c7bb8f5f1ec23d5c7ae8f4904120c12089d0e10c1a041c1ef85131a8202640cd40778e52013c132840308320e6430883cd079210541718079202e044c87087990c1a04dc5bd838f218a13f403b85d6834707a42dc8b78826f184402790e10c1a03543cc82e3026e11a410781a3097607a42dc41a3970208ec2dc81f1034629441f841f18bda0afa0f1c1f1152d04de394804f21c203440698799006600ac0188137074e098c118419b82d2010c59c83db075a17cc23385d31e66081c793404385c20fc48008f7700863cd209bc04f21c2183417180d3006232d434182b909fa0d64223809907b63ef480785db2029044e20c8403082a13c4019802b00620b8c0ba808123e23b9c38b83d7023204dc09c81131bea078c7b186cd033635041518169069e0f6c728839d23861322151c00307e2122c37886b108ce3cd20cdc19b16f5078e0f1849f228617141f380e9054613b20cdc2d9073a066a16cc0032386132416c8b1683371b3424585b917ba066a1f8cfd3201e18ac7fc43db96da2ce41d684ad17010f5e0ba8d5a875b3f543138ffa869f3f747cb900f1e6a0d3c2338c2a8733099420a8033005600c402781a5010a01441f28cb484cb09940ba80310ae60b8c6a58079009e405c17a8cb51f0e371c2f78eef209a0f742d483990e62000c366848b0742)))) (q (q (ReplayFast.packedGroup 6 0x13c1cd86d9144a052409a8a1f026e28842a784351451013e5128135143e04dc510854f0db202641cd867304ee0f244fe84e100a21b342d78c252026013c0fb90e0826f063c04c4135861a02665178135145e02642ce8a15000e1a8c05d4135943a02642ce870282631a7c05d412b817601de337854d0ee60c3403b812b0b92098c3ab87130c2a0ecc20886f50d560be459786a915bd04ae47f85870256161c2a6873f061a19bc3b986ef026204d450f8353161904d642884db23f2403450c83b3064609c473241318b5e19bc3b98af1142e2bdc0c284db0d56426c101412b962e2c041a98a2880c3018458d40bb82622a5402280bb16d604ac1168a2d026a2d542ba8156826b01140ab80bb16d604c454a8045160a1ddc19e839316c20de45df889903862d1c2818b2a825701145828aa516362e041a98777145a04ac7cd8711211904ae2ba8b5501762dac069812b1f462d1a098c0450176034c0958b6b163601840a38b4709162e046f3857506f214b2030c0611459034e0988b811636034c0228b0506a628b42bf91871f35034e02280d302ad04c6022848a81a702ec5a38045160a2dac49e893916360c8c39e8131206215d40b5867316aa2de45b984db0a9e16bc2f88f3d11421a941c0838310b221d406985dd181a177a098cb1b0eee1c9c05d8b47008a2c145b58a2d0262157446d8b550ae236143b44061808a0d4c5824045963601845c080bb16d61ddc84c8b55026a01144de8587168e425438b83431d6604ac75b856906f63b0c3808b2a808b01845c0909916aa23fc5bc873f0cc22c6c05d8b6b145a1344022855702ce2d1c2bd81d11f0a2a541a5822d08d504d60308b81163619cc1869031168e0114516406180c205fc5b9835b02690186030817716aa2d1c26d80bb16362dac2aa874d0b5e24fc09b8027145a2dcc359825f04ce0f941df8643023d05de3a6833701762dac49f8137145a26f45a3817f16e61acc80e825f06c6099c1f285fb07de0efc1d886430862342c320844916c1018619b817f16e61acc80e8061097501364d38638802f013400b415d8916306a0adc2670c9505662ff83ec81f306442df40bb817603e45c08583097502ee0c580ba81f302ec2c0818a81771df405d8a2d01f215d43ae85851eea1af42f440f981f2055e2458b8081f302ec5168199166e03e45c086a915da16740bf8b7281f302ec5168583127e1df41ce8e5105e611dc5b08379137a2d1c54a8575099603e45aa820d16361c5c2da82c7068608fc17e8b2a817724fc09b8157160a220458d8673008a2dcc5a382f10175055e1a98b1a826f060c25d8b80826b167457686b304be099c19b893f0d522cdc1e981330016112c80f4045a1322d5426d855302ce1d0c022833d16c2077c4c0885d025604d41a183210e09011626d884f10ae148c2d485af16d6220402286730cfd04d609a86ff026e2d540b381df0b6a21640328851160a25f43bb88ff02560d0c5bc87170be21d5c3398b72826f426409ac357170104ce1e9835d0a4d04a639485f90a2a27fc094412d878e34a42618e5b0aee11f427382f717f5047e0bd834d19e5046e0a983c0823340c400b40df838e43f416a40cb825a009c479405d8a12144439184e90ace086a02bc6af0abd0106020857b0afa28ba020c57d019612ec02080030ebe1dec846404182fe15942be877b0082297c338829b15a20f34140805714c2131434d8a46808305fc02e857d0a9a037c4ac87190082026206fc7350ea222a48128a3f170e0894522405d8afa15dc2bd805c819715dc2bd857d00ba15f42a687310d42032c3a888a9204a037c08c811b088a2acc52685b714f1046e2b2857d0d2e298208cc0df079a153439880cb0ea222a481286a10aca15f46a58669144217e45538ab30d56292c6d4809114cd037e0bf854d0e62032c3a888a9204a22ac43086a10aca15f45248a5f154e111455986ab14e629c46e680df08622b0a065c57d0cba032c51341178ce2165400c41138b06173a084c5fb0c35041e06c80db0dad03b612180ec81fb06a40e240ed85662e7c6a740619d660cc439087170e3a1c8c565825f04ce051472f88f10d120e140a781af03fe08740c081ef0a2e13bc7148540801301845c08dc7001203ae5ba86a715dd0186004869f16e900260c1805f0b3a0184004867108f1035e2bb90b91cad01865b6818300c2017c2ce847880c3060c02f859d11e219c408d89a90686099c325812b027a050406b8b49046e12c45b14017800a006400b805d06ae2db202ecc3314dd005e002801706a600645124017802e006457e40178032289400280191f5e3e943bb87d921321cf45b387150e221c5c2a6857b169a0d0c59f812b09b625f4427885703be2d647118b650be21a7c3c38b6b064e371c59180170119001600c8b13009a2864002805d1f4a1c44660869f163501763ec8fa50e8e30e402e8bd301d615ec618405d9f4a1d1c61c8faf189a1f642a687170eee0d0c2bd812b1862406c0c288510d621bbc628404d800a2c74014c17f00c1001602e802911e20134270814f000a01ae3bd81e0800b017401488f1009a03b400c84e113fa099c12f8591035a053c1e48d4b1432035c11681070b6e001458785af00d61f52002c3c91a9616dc3668005004a1544321819102d23b7a026c0ed009a03f2083c029020e) (q (ReplayFast.packedGroup 6 0x1c9c396826b02e206ac1ef803904ae08140658d6c82e3057c0b68147020a1c1c38690bf081215041dc836c82db051c08283190a261c1c38686f30846103c2a3808302c31ca4396826b0e4e00e400082571ad9057e18c87270e5a0af402f87070e1a35941138e4c82b307ac25282fe828f1c9c0a3872d00bd051e394872d063209ac18187270ae616540a3814f04ae13ec7088b6d0bb637520a7c7290e5a00e20a3c57311c61b1c670836c825f1ca4396831904d61c9c376803916f6095c6fe8e170c4a386a044c12f076d00b6016808882770ccc192412b871a06e207fc3a5085503e6024804080ef19bc818816b0ee619bc36c84390616423c08680c10b9213442f0815b006603fc0a78051004a04640028077025603e411685d516a10436024805081ff2044202899e80ef01dc5444015894e005207acc8f17560a4c62e40ef8b7a1b2a06dc0850ced03667da83c504b60f92060c7770181035e2c180d6818317240428aa8803b19c46e3801d11e2056c4d440b988960ad200ec01d05e902c60248a528153126458740a186aa2a0204fc0c506b6027c4ad837312ee2544483816f13c626b40af898e813f02840aa8141013e13a41b283c481430f341b5826704be137c004c0090081027e1e68f470133002402b40959f962dea025c67100960bd400b835700a1022615482df028d02162c3816a80c311d423e80a9031d012602483570012060c042809900c10216024835306ae002484c8af902d615ec57b88ff160202143588184810b01241a98357001201d457e40498306017c0248183000a19b458b40818af605aa03ac58102d501260248727030600143bb80750cde2c5434c8089163101d602481830c3e018435887770e4e0e4c14787688093060c02f402d8126025406c80db118500ae016802b0092017a016c8ed009215942728747155e0434200875a80570124016802b06e612d448a402d805a096c47683bd090203ba016c8ed079e0ef4024863f0bc20e8c024863f0bc223b41de8481009200b42b281550a66419a024c8ed00ea1cac28c8075077a13940c98d29155e04ec0ac804908e600dc049818c809301d41de909d009234a439582a705ba1a4c0c68451049e1d2416540759a520f3403a85970aca05ac32d407581020ef41e684e5032601d41558243137a09ba03ac049010201d41de84e503261594395808520ae00dc10d8175030206d2042d09d0aca02140ba813b19ce05848f88403036102163a38d29010201d41de83cd09ca064c01b825b0072196a03ac56509ca305403a898d1229020684e85651a5202140d98081013e16c407a409f8aca02045578d290b2e027c0b58942813f0ef42728193213a34a407f821a8103159404281b3077a0f342728193213a012439580810e9202fc0b8905702ea11cc01b905900ea173406085628103159404281b3077a13940c9909d0102106c05880b90ac6027c2e680db0b620cec05040b9816202042098565010a06cc1e684e50326427405c80c10b6212cc2e640c1829a0ddc13740b9827602041de83cd00921394395895b038e1d1c0d08676816302042b2808503660ef41e6909d1a5213943d285410e2e2abc0a680b10b560b6c33b40b1a18a16c48738df506fe0b4a050c17d006d02065578565010a06cc1de83cd09ca064c84e80491a521cac09d814d01421c5c1378949048602c40408dbd0106150c46580b905e60b4a05cc38b01d236cc2d540b1879a05342728565010a04ec395804901421c5c694842d017206dc0a683cd09ca064c13782430276159404281b3077a42740248d290e5614a40b681cb0b5646cc058821109ad02162b28403090e03042018401079a13940c983fd077a01243958191032a415c3a3808506e205fc177419589ca064c26c4191805a03641c5837304dd03064af8d29213a0fcc06080f509ca064c0c48d2909ca064c84e80ff854a03fa07ad0c521ce37d41bf82ce8183100c2b28ce08093159469484e50ec61d7c3b089890a1623b424483bd17fe47942d890c701ea42740248195018203fc16b82911ee606420cac75f0ec22ffc8f287630b66090487381918f1e100c0d940f58aca1d8c3af88ed23ca05ac2d8871109ca142c85c853d01ea328420084031bae13320c7c09503ad063634782530d25060620184191dcd05f61228243010e41c20bdc4d3063a1bf20bcc7111ca905de1dd81f482d71ddc84a87111aa9055e3508b32829706f48f7839081af1df41ce8e5105e60832064c0c901ae155435f413580de011c1e9814b1d1a02ba06bc0c90d822be2064c0c9137a0ba2064c74d095214ec2a680290192062c00c861301ae04d428841498292055c34e849c82af2ecc5da41498b5e16b43de869d197100f6865803d0b8503d6272810c816331cc07a90c50161051e2fc868f08861834189401b805a006c134413787a6011c142813580b2047608e851081930a14064405180a228bc0278a270d323c74515409991ea1c446604057945e0146027817f144d013e027811701761b1434b8a2a809f0264339804f01321ddc3ab87131d41013e02886d9144a0524027854d013204dc510843500ae157c5148a2b0d56352c1ff8d7880a3026405d8a25009e04ac5588a20809f04d450f8099144a013c05d89550ee619bc510875509b6153c38986ef0c2a214474c404f8132) (ReplayFast.packedGroup 6 0xf1c675801504e600a42db8121005a352c05c802504d2092402a841d0505009609980730115002613e80250b6e00a40048e90804b0094748841d0086112402083c71cce256c032806900e70504093406981f23a42032c67709620122021c90b013619da012ce910aee0f1c13e8d29004a0f7c02180650851010e748857709ce34a425c846f03b20c6a012ce91008201240008e910aee139c1e38e6712b61d84694815302aa05043a58025014e39540cb80df0c3100961e38e6702a63a443188603078e399c0aa895b0282146c6948e9104fa010c32b8025008101962738f710636128c0ec404b819a007a018c48f0269008e00086b6803f007c84c801f00ea008c00f808511fe13440288b4b003e1ddc0a5816b0af615342e38b1100962cf4331816711ca0de40594023803e02140118049142d008e00f80850046007c0b5857b010a00c4032804914b9019639e801f02d615340348b3f14c6059c03240698162236c028405b8ef604a200fcb6302fe007c5ad8b11153a0d5c57d804f0b3a051400e8ae30d46034a02bc4b90751008e0248a3a803f008c5b1801f1445008e0b5857b0b0202142b880228063012452d40239516008c028401f8062007c02b816b0eee02142bd808d0e2e0cb447a810280af00c45ad8dc70d3e011200fc01f16c5012e6228b588063007c5b186730eee05e47d240278ce2162426281230b6e0f242fc829d08f9007e00f80570062009c588892315c62d6c1ab86b304ce097c34e804f16be0bd405a401f80ae19042cb8057003e097c13388f70e9a012a002c3570009015e2ce802716b500c60138030807f04b42a4403196b600fc1968030807f1c0458886b304be16741b98ae306ae397c027813901721aa459840318d66167412f823280472d2c5ac80891679007e31980bd0d4e2e8200ac60700620abc199813b0022021a000cbf711c61c2c00f8001207a3dcc3478057051219ac394856880031ca43968001003e00fc06d83190e4e00e40754001807e007c38587070046103c21084230ca608a400087670726005439487270e561cb401c8b6d0c8a3d52011c001007e008c3b384af0ece0e4c1bc854d0e521c9c39680a900720ce40b18b6c80af1d9c179839280471d9c2c181130bd1007e393872d00be053c00f87290e4e0c7418b8600803f053c02d87290e161c1c393872d00fa330c011801f04d60c7c12b8e09149e193c05f401f80461c2c03e8cc3029e016c39487070e1e1d9c393870d0632195c219864f07ce1b8403491f51ee6201c349801f006a01cc02b84c9072501ce3938457033203c42f340579932393c03f402380fa053c02d8001010601cc03d8eb500ae08a4011408381260c6415d8e8f0e16330c33c80010e0e1c3c1f386e10106187c3278f73100e391c11c808f019639a417283610532373c3fc82212086459475a82191b55032e00087270e5a089c1118eb51b561474054408f8e4e2cb2041c09306321c9c5bd8289207638cc3158eba80fb053c02d808301260c64188808f00fa1b4c566408f829e024c188805b00021c9c386808f05122b3424d84a1094e08a42cf8c711d69023e0a780930632016c38587070c9e023a041c14f00b60004394870b0e0e1c9c38680cb0cae187c3278acd0106126c25084a70452167c6388e9b1d163a947ff882f106e20a43cf80e105c6384a070c7270e5603ec89e8d2b1cf210643228eae8107016c39387290196195c566814f01060c4436940cb829e032a05fc7670e4e2dec8478c1080b71d9c20580bf00021ca438387670e4e1cb4386814f01c20c6402d826b04ae37545278a9f025e3dc45b68e0f03b2176470940e1829e1ca4393813116e902fe394872d007202fc065c7270e520c6414640bf8e4e1ca431d407d8e521c9c03e40838e521c2c38387270a6217d418f809303ba195a03ec657011d01ee07280d501ce1c2c03e80ca80e71c2c0ce405b81ca035403d40578e1a11442cf40238e521c9c115400180ae1cb439480390e4e0004471803f0106144c3868023017e15cc02d866b017601cc08383e704ae345c0d3842102c101ce38689b50e4e414c34b8b7e80b71c34041803f0ae626d4011800111c61c2c69782c9020a129c7fb405791c600fc041870b0e1a19540118573059204144da807d094e3fdc6ba40018ece0e4c000870d010600fc2b989b5017e246c1fb872d0092187c289837d1bca37ac24181cd01ed00063868083007e15cc4da80bf1236008c1fb80730e161c1c3b3872b0e5a0e4c179800102b209d422d8d75084e2b1407486c90202038201fc72d00921c9c02b40018e5a01240798795222e1d9c1c982f30106187c28987290e4e246c111815900020fa423f8483020e0f9c01c82571c1d0006289876707260bcc48d822302b2000404183f700e61cb4024872b1c4e47d4704803f1d06051c6bd805b01fa2ee40958e8703da176c087415981060fdc386807d03922b3420e8592828f144c00084271af615cc5dc41078e521cb44a483e704d50416385870701ce0772049c7290e4e1cb425b408f8e4e1b340b48eba8107023c0418130811f1c9c0a7872916e9020e394870b0e5a0c640b680830126023c45689a71292385c7238d630586041c4a6894b0d6a3aea041c16d02be020c1b680e7077205648cb40cb880e1a32041c72b028e041404183190e52))) (q (q (ReplayFast.packedGroup 6 0x339408b802b0c3a18546a5800f003603b42808005002e01740198535200600fc7f0400b8002195400580130c2a1c7c07c850c80270f34000400b800222b410b800b0682335414d400b85d60002003c05f1b8e010a001c001137a0052000c003004a00040304003800202ec6e38043000e02ec000c6d9006a1a7c0018697002e00b42e98041004e01540008013004600bc2fc804513f20ad412a8431003900062fc88ef0ebe015c7298693003e013c01b804b024a002c00084a703b21d2408a401d805200c4085801c805b1a7c0018697002e1d7c2ad802c804f1a84013401384c617e44778013078901562fc84bd04ba0a9c02a404f87860a2c009401f809e007c025803680c3371c05d405585aa11c4349402b8fea00240158025804e1aa4012403f886e00fa027c04f00aa007a02fc131000501762c5845c803f169400f405b8b4e007a02bc44d003d0156229801e80a7076c00f404f89e6007a025c4f5003d01263b0801e808f1dec0bd404582de0b7a021c0030d4e0092020c6d90071000e0018b74807f000c07a4039800611e201ac00311d500ce0018be68063000c54b402d80062db2014c0031659009e0018b38804b000c577402380062c1a00ec003169100660018dc719e9005e0018b7e802b000c04c401387860422008c03302b609b2006c3cd1cca01642ac8490800b32d438985fd088213e2001c74d001a004447880130006001402280150d66099c12f8017003a30cc027801908c20d5c3348b0f0582008c58b801f0d62274200ec00d000a011400180130022035c3518ae4802b00140018013002205fc01480d716c90016001817f000a00a42ca8b64800b000c006801d022e30ca001c00d0006005405d801d0ce2001200ac003002e003400a8009137a1a842f14017801a1acc12f8267002223c432a8643077e0f94002c005009d00562e98015002600443518ad915be2b8426d85af023d005600980c8800705fc006801100522c540098b4f0b5e15544de8b4109b6047c012800280270034008817f002600540148b15002e0096332864d16e6028c2588a8f003e1c0413d8b24802f00540bf801115ce1a745b84015802a00340088017003a105a00bc00d0e9a013c4ec8357002e19c434b8044802b0034008874d002a060c1ab8ad9002e19c401240158bf20034359825f002223c41b1826700a200741f281770c81004e0068011002600546198ae5003a00963518044802b003400888f106c61df42b58015033213dc0df8ec303a6029200ac11700221902009c011001a05fc0148b650ae606643be818b073a165407781030b2e00f41844011801a16740bf80290022371c022892b01b21a5c5b880dd02ad0046006859d02fe00446e380aa802300342ce80290332165411a400d802600341aa874d0022057435086f0802700341aa8049142e066457e80090e9a00440ae8039065610ec2db8ec90a721ac40dd8ce9223242ec579834b116216b442686a3003e059456b801314c9004600881ed002a01ac01c4015801a0d546e38ad70d521bc2006c039002207b43a6810d15e200546e380bb0d421a5c5858b1907920ad40cc8009001a10c414f8891003e31b411e4015802207b456c86a30d52122c0138b0a802300445418011007200542458dc700b6163a00ac6a10d462c2c0178ad880230d54050801100721a842458dc700b615e2008c04906aa285c236801100121bc2008c01100721bc41e4864280230d5439b801515fa012450b803911221bc421d80d10bf200bc0a18751241a0044025401586aa2c0c01c86f1005e15ba007ce67003d002e2cf801e8003000439240098102002400580f90069002e01680310051002601680310052000400780091a52171c0188025002a0f1c4bb85b7072a031428f874b04be099c099835d05da002c30583af09c20cfc0a484230f461c9201ac031004a0f1c2848e9d023a1c7c892403184fe0534007802d0d7e00b413f814d007200b4004801f04fe05346948091015100b60128015001e00242f3400f8332152414b8053078e33ac72d87230aee01bc012824d001e00fa012c1d1078e2f8c02f4015802a00940188153005900c61e380b719d613545de8205015a00c401d402d878e00540128ceb001204fc0a8802d06de125c01b8035015a00ec225822f019e07ca01ac015078e00946758009005a0dbc0a8813f050611ec20e818f018e00ec01a87af030d00d6156826f01e100b60a883c7016e33ac01a802d14ee00c602b809c805b02b40fd813b0075009600a83c717c6084c2a484c3081a019c09f806100f204ea00ac009078e00942bb8549007e396c037806706ee13ac00a8070804b00040128651005a00c402f402d8002194401680091a52009463883c719d6171c0208511084a398c1848561041611ec141817300850106000832d0ca200b40048d290ec60f1c17e8f73002a00d4037804107ea0a84023828301fe0c54683874a808f082c3df4043880a1074683809480830cb408d80c2802b05546758481002a0ddc0574031878e33ac004857d04fe09cc02e83770fa900b60048025078e33ac04f810d078e15f402e8030804b2e1c1e38ceb00120094016802904fe09cc1bb8ad4805b00041e38ceb0ec634a42db80470e9600c401680c50a3e01cc1968267119e002a018c57d006100b607c8136804b) (ReplayFast.packedGroup 3 0xe72f813d065a1efc003837520e2000c00087bf007a172a005c00102d615ec042800700ee23d433a80471b8e1c5c38985c9011a01b40058389009a00ea005c00111fe17842d8800b01c60e7a005c0010cea172447f85e11b8e004447a80850b620fac84c80070a5e030438a805109a2476402d8009800a018a001c00106e60e143398002800f01d400040058b6a16b45a640039a960f8c01d4001801200140008007000617e41e684bd02de04440c4810c801300140008009003100160038003000200e4002800b00360032005c00700720a6c0004005800e00e43388039000e0004001877b00160f34000830f06ce)) (q (ReplayFast.packedGroup 2 0x14400480c100c50026000800b11fe1ddc0a59099010a134400180070a5e01440b5842300c5000e000832d02d615ec0428e5f0f7e0164001845506ea00843bb8aa900a223fc84c80070b96025c01e80d503ee1834339829500c604640cf8ec48007000404287770f7e2aa40289099000e000c02985350011) (ReplayFast.packedGroup 1 0x400180850219000e0008777072600043bb9099000e000c00280491ca9000e0009099000e1ddc47f814b010a134400580030a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43355 : (runProg 6 (evenMask 217) (s43355,get4 s43355 0) p43355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s43355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,Z7832,(R u1 Z3 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4710,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1847 100),Z5395,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u100 Z185 100),Z3789,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z943,(R (R Z4905 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1981 7),Z5726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6632,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4110,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5083 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4332 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u63 Z1571 63),(R (R Z5190 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u100 Z2285 100),Z6150,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3318,(R Z7200 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R (R Z4759 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1863 100),(R Z5455 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2616,Z6408,Z2616,Z2616⟩⟩,⟨⟨Z286,Z3835,Z286,Z286⟩,⟨Z1051,Z4946,Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z5770,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6672,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4158 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5107 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R Z6939 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4408,Z564,Z564⟩,⟨(R u65 Z1689 65),Z5260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u110 110),Z6208,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,Z7366,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z4809 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R Z5483 u91 91),Z1895,Z1895⟩,⟨Z2652,Z6478,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1080 54),Z5031,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u100 Z2062 100),Z5799,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2854,Z6715,Z2854,Z2854⟩⟩,⟨⟨Z476,(R (R Z4182 u20 20) u84 84),Z476,Z476⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5151 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2236,(R Z6042 u80 80),Z2236,Z2236⟩,⟨(R u57 Z3033 57),Z7055,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z606,Z4579,Z606,Z606⟩,⟨Z1743,Z5295,Z1743,Z1743⟩,⟨Z2432,Z6262,Z2432,Z2432⟩,⟨Z3428,Z7520,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z907,Z4872,Z907,Z907⟩,⟨Z1924,Z5551,Z1924,Z1924⟩,⟨(R (R Z2690 u20 20) u36 36),Z6580,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4026,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5064 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5832,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2885,Z6811,Z2885,Z2885⟩⟩,⟨⟨Z492,Z4282,Z492,Z492⟩,⟨Z1461,(R (R Z5169 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2261,Z6092,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7126,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z644,Z4643,Z644,Z644⟩,⟨Z1782,Z5367,Z1782,Z1782⟩,⟨Z2485,(R Z6318 u80 80),Z2485,Z2485⟩,⟨Z3475,Z7685,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3551,Z7844,(R u1 Z7 1)⟩,⟨(R u7 Z707 7),Z4715,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1851 100),Z5400,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2560,Z6374,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4912 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z5743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z6640,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4122 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u110 110),Z5956,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2950 121),Z6897,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4344 u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1582 96),Z5204,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2291,Z6160,Z2291,Z2291⟩,⟨Z3322,Z7225,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z754 u80 80),(R (R Z4763 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1867 100),(R Z5461 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2630,Z6424,Z2630,Z2630⟩⟩,⟨⟨Z291,Z3858,Z291,Z291⟩,⟨Z1058,Z4950,Z1058,Z1058⟩,⟨Z2024,Z5777,Z2024,Z2024⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6682,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z436,(R (R Z4166 u20 20) u84 84),Z436,Z436⟩,⟨(R u57 Z1250 57),(R (R Z5111 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,Z6016,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6976,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z576,Z4532,Z576,Z576⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3378,(R Z7439 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4853,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5491 u91 91),Z1902,Z1902⟩,⟨Z2660,Z6488,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3903 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5043,Z1105,Z1105⟩,⟨Z2070,Z5809,Z2070,Z2070⟩,⟨Z2863,Z6744,Z2863,Z2863⟩⟩,⟨⟨Z480,Z4232,Z480,Z480⟩,⟨(R u28 Z1343 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z7066,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,Z4595,Z620,Z620⟩,⟨(R u100 Z1750 100),Z5303,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2449,Z6276,Z2449,Z2449⟩,⟨Z3445,Z7612,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z911 u84 84),Z4879,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1931,Z5562,Z1931,Z1931⟩,⟨(R u100 Z2695 100),Z6594,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4052 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5840,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2910,Z6866,Z2910,Z2910⟩⟩,⟨⟨Z506,Z4294,Z506,Z506⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5174 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2272,Z6108,Z2272,Z2272⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126),Z7154,(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126)⟩⟩,⟨⟨Z650,Z4659,Z650,Z650⟩,⟨(R Z1790 u36 36),Z5377,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6328 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3498,Z7729,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z7849,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4746,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1855 100),Z5406,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2596,Z6386,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R (R Z4916 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z5750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2769 u118 118),Z6652,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2188 u110 110),Z5968,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2954 121),Z6919,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4354 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5213 u91 91),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6174 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z779 u32 32),Z4793,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R Z5467 u91 91),Z1871,Z1871⟩,⟨Z2642,Z6440,Z2642,Z2642⟩⟩,⟨⟨Z295,Z3862,Z295,Z295⟩,⟨Z1070,Z4976,Z1070,Z1070⟩,⟨(R Z2053 u36 36),Z5784,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2830 63),Z6698,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z456,(R (R Z4172 u20 20) u84 84),Z456,Z456⟩,⟨(R u121 Z1271 121),(R (R Z5140 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6024,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7020,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z594 u80 80),Z4560,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1706,Z5277,Z1706,Z1706⟩,⟨Z2408,(R Z6234 u80 80),Z2408,Z2408⟩,⟨Z3386,(R Z7463 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4857,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R Z5496 u91 91),Z1911,Z1911⟩,⟨Z2664,Z6512,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),Z3947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5051,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u100 Z2074 100),Z5817,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2874,Z6760,Z2874,Z2874⟩⟩,⟨⟨Z484,Z4248,Z484,Z484⟩,⟨Z1358,(R (R Z5160 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2245,Z6068,Z2245,Z2245⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7077 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z626,Z4610,Z626,Z626⟩,⟨(R u100 Z1754 100),(R Z5316 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2453 u127 127),Z6288,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3451,Z7624,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z4889,Z915,Z915⟩,⟨Z1957,Z5574,Z1957,Z1957⟩,⟨(R u100 Z2704 100),Z6604,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4064 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5847,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2922,Z6884,Z2922,Z2922⟩⟩,⟨⟨Z518,Z4302,Z518,Z518⟩,⟨(R Z1496 u94 94),(R (R Z5179 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2276 100),Z6120,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7167,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u100 Z1794 100),Z5382,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2509 57),(R Z6336 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1859 100),Z5413,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2610,Z6396,Z2610,Z2610⟩⟩,⟨⟨Z267,Z3824,Z267,Z267⟩,⟨Z1046,(R Z4922 u91 91),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5759,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6660,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z5976,Z2198,Z2198⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4392,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1659,(R Z5218 u91 91),Z1659,Z1659⟩,⟨Z2334,Z6184,Z2334,Z2334⟩,⟨Z3353,(R Z7294 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z811,(R Z4804 u91 91),Z811,Z811⟩,⟨Z1885,(R Z5475 u91 91),Z1885,Z1885⟩,⟨Z2647,Z6460,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z302 7),Z3875,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z5019,Z1075,Z1075⟩,⟨(R u100 Z2057 100),Z5792,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2840 63),Z6708,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z469,(R (R Z4177 u20 20) u84 84),Z469,Z469⟩,⟨(R u28 Z1291 28),(R (R Z5146 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7040,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4574,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1738 u36 36),Z5287,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u63 Z2417 63),Z6244,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3422,(R Z7481 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4866,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,Z5537,Z1920,Z1920⟩,⟨Z2668,Z6528,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),Z4010,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1129,Z1129⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨Z2878,(R Z6789 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨(R u28 Z1410 28),(R (R Z5165 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2252,Z6080,Z2252,Z2252⟩,⟨(R Z3120 u92 92),(R Z7081 u80 80),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z632,Z4633,Z632,Z632⟩,⟨Z1758,(R Z5325 u91 91),Z1758,Z1758⟩,⟨Z2463,(R Z6300 u80 80),Z2463,Z2463⟩,⟨Z3470,Z7630,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3762,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z938 u20 20),Z4894,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5582,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,Z6618,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5079 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5857,Z2136,Z2136⟩,⟨(R Z2927 u118 118),Z6888,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z540 u91 91),Z4307,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,(R (R Z5184 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2281,Z6138,Z2281,Z2281⟩,⟨(R u126 Z3304 126),(R Z7189 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4682,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1808,Z5388,Z1808,Z1808⟩,⟨(R u121 Z2538 121),(R Z6344 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7825,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7840,(R u1 Z4 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4711,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1848 100),Z5397,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2548 121),Z6358,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3793,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2745 u61 61),Z6634,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4111,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R (R Z5084 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R Z4338 u91 91),Z546,Z546⟩,⟨(R u63 Z1572 63),Z5197,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u100 Z2286 100),Z6152,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3319,(R Z7201 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z748 71),(R (R Z4760 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1864 100),(R Z5457 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2619,Z6416,Z2619,Z2619⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨Z1053,Z4947,Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z5771,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6674,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4160 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5108 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6004,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z6957,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4411,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1692 65),Z5261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u110 110),Z6212,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4811 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5484 u91 91),Z1897,Z1897⟩,⟨Z2656,Z6480,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z3884,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,Z5032,Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z5800,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2855,Z6731,Z2855,Z2855⟩⟩,⟨⟨Z477,(R (R Z4184 u20 20) u84 84),Z477,Z477⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5152 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2237,(R Z6044 u80 80),Z2237,Z2237⟩,⟨(R u57 Z3034 57),Z7059,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨Z1744,Z5299,Z1744,Z1744⟩,⟨Z2438,Z6264,Z2438,Z2438⟩,⟨Z3430,Z7587,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z4876,Z908,Z908⟩,⟨Z1925,Z5552,Z1925,Z1925⟩,⟨(R (R Z2691 u20 20) u36 36),Z6584,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5065 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6815,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4284,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5170 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2269,Z6094,Z2269,Z2269⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7141,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z646,Z4644,Z646,Z646⟩,⟨(R Z1787 u36 36),Z5369,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2486,(R Z6320 u80 80),Z2486,Z2486⟩,⟨Z3489,Z7717,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7845,(R u1 Z12 1)⟩,⟨(R u7 Z710 7),Z4716,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1852 100),Z5401,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2564,Z6376,Z2564,Z2564⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4913 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1992 7),Z5744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6642,Z2764,Z2764⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4124 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1206 u32 32),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2185 u110 110),Z5958,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z551,(R Z4346 u91 91),Z551,Z551⟩,⟨(R (R Z1605 u91 91) u127 127),Z5205,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2295,Z6166,Z2295,Z2295⟩,⟨Z3325,Z7262,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z762,(R (R Z4764 u20 20) u84 84),Z762,Z762⟩,⟨(R u100 Z1868 100),(R Z5462 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,Z6428,Z2632,Z2632⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨Z1060,(R Z4955 u91 91),Z1060,Z1060⟩,⟨Z2030,Z5779,Z2030,Z2030⟩,⟨Z2825,Z6684,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4168 u20 20) u84 84),Z440,Z440⟩,⟨(R u57 Z1254 57),(R (R Z5112 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,Z6018,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6980,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z581,Z4540,Z581,Z581⟩,⟨(R u65 Z1701 65),Z5266,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6226,Z2402,Z2402⟩,⟨Z3382,(R Z7442 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4854,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R Z5492 u91 91),Z1903,Z1903⟩,⟨Z2661,Z6492,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),Z3911,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5044,Z1108,Z1108⟩,⟨Z2071,Z5811,Z2071,Z2071⟩,⟨Z2864,(R Z6749 u80 80),Z2864,Z2864⟩⟩,⟨⟨Z481,Z4236,Z481,Z481⟩,⟨(R u28 Z1346 28),(R (R Z5157 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,Z6056,Z2241,Z2241⟩,⟨(R (R Z3069 u91 91) u127 127),Z7067,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z621,Z4602,Z621,Z621⟩,⟨(R u100 Z1751 100),Z5307,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2450 u127 127),Z6278,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z912 u84 84),Z4883,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1937,Z5563,Z1937,Z1937⟩,⟨(R u100 Z2698 100),Z6596,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5069 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2911,Z6868,Z2911,Z2911⟩⟩,⟨⟨Z514,Z4298,Z514,Z514⟩,⟨Z1484,(R (R Z5175 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u100 Z2273 100),(R Z6112 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3231 63),Z7158,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z651,Z4660,Z651,Z651⟩,⟨Z1791,Z5378,Z1791,Z1791⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6330 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7850,(R u1 Z16 1)⟩,⟨(R u7 Z719 7),Z4749,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1856 100),Z5408,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2602,Z6390,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z4917 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2770 u118 118),Z6654,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1212,Z1212⟩,⟨Z2189,(R Z5970 u80 80),Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,(R Z4360 u91 91),Z555,Z555⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R Z5214 u91 91),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6176 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7284,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z4794,Z780,Z780⟩,⟨Z1873,(R Z5469 u91 91),Z1873,Z1873⟩,⟨Z2643,Z6442,Z2643,Z2643⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨Z1072,Z5015,Z1072,Z1072⟩,⟨Z2054,Z5786,Z2054,Z2054⟩,⟨(R u63 Z2834 63),Z6700,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z459,(R (R Z4173 u20 20) u84 84),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5142 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6028,Z2226,Z2226⟩,⟨(R u57 Z3020 57),Z7021,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4562,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨(R u63 Z2411 63),(R Z6236 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3388,(R Z7464 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z4860,Z859,Z859⟩,⟨Z1914,(R Z5499 u91 91),Z1914,Z1914⟩,⟨Z2665,Z6516,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3978 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5052,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2075 100),Z5818,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2875 u127 127),Z6761,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z485,(R Z4254 u91 91),Z485,Z485⟩,⟨(R u28 Z1397 28),(R (R Z5161 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,Z6070,Z2246,Z2246⟩,⟨Z3114,(R Z7078 u80 80),Z3114,Z3114⟩⟩,⟨⟨Z628,Z4624,Z628,Z628⟩,⟨Z1755,(R Z5321 u91 91),Z1755,Z1755⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨Z3454,Z7625,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨(R Z916 u84 84),Z4890,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1963,Z5577,Z1963,Z1963⟩,⟨(R u100 Z2706 100),Z6608,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R Z5074 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5848,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2923,Z6885,Z2923,Z2923⟩⟩,⟨⟨Z519,Z4303,Z519,Z519⟩,⟨(R Z1497 u94 94),(R (R Z5180 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2277 100),Z6124,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3301 126),Z7169,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨(R u100 Z1796 100),Z5383,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2512 57),(R Z6338 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7821,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z725 7),(R (R Z4754 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1860 100),Z5415,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2611 u118 118),Z6398,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z268,Z3825,Z268,Z268⟩,⟨Z1047,Z4929,Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z5765,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6662,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4152 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R (R Z5099 u20 20) u84 84) u91 91),Z1224,Z1224⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R u121 Z2959 121),Z6928,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4402,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1663 1),(R Z5219 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6188,Z2336,Z2336⟩,⟨Z3355,(R Z7298 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z4805 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5476 u91 91),Z1888,Z1888⟩,⟨Z2648,Z6468,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z304 7),Z3880,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨Z2058,Z5794,Z2058,Z2058⟩,⟨(R u63 Z2842 63),Z6710,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z470,(R (R Z4178 u20 20) u84 84),Z470,Z470⟩,⟨(R u28 Z1302 28),(R (R Z5148 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7048,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z599,Z4575,Z599,Z599⟩,⟨(R u100 Z1739 100),Z5288,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2423,Z6248,Z2423,Z2423⟩,⟨Z3424,(R Z7482 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,Z4868,Z895,Z895⟩,⟨Z1921,Z5538,Z1921,Z1921⟩,⟨Z2671,Z6532,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4014,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5825,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u54 Z2879 54),(R Z6790 u80 80),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z489,Z4276,Z489,Z489⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5166 u20 20) u84 84),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨(R Z3121 u92 92),Z7103,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z635,Z4635,Z635,Z635⟩,⟨Z1763,Z5334,Z1763,Z1763⟩,⟨Z2472,(R Z6304 u80 80),Z2472,Z2472⟩,⟨Z3471,Z7631,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3763,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4898,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5713,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2720 54),Z6620,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5080 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨(R Z2928 u118 118),Z6889,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z541,Z4308,Z541,Z541⟩,⟨(R u63 Z1566 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2282 100),Z6142,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7195 u80 80),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z683,Z4683,Z683,Z683⟩,⟨Z1817,Z5391,Z1817,Z1817⟩,⟨(R u121 Z2541 121),(R Z6348 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7826,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7841,(R u1 Z5 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4712,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1849 100),Z5398,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2550 121),Z6360,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨(R Z966 u84 84),(R (R Z4907 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z5739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z6636,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R (R Z5085 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2171,Z5869,Z2171,Z2171⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6895,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z547,(R Z4340 u91 91),Z547,Z547⟩,⟨(R Z1574 u32 32),Z5200,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2287,Z6156,Z2287,Z2287⟩,⟨Z3320,Z7223,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R (R Z4761 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1865 100),(R Z5459 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2620,Z6420,Z2620,Z2620⟩⟩,⟨⟨Z288,Z3840,Z288,Z288⟩,⟨Z1054,Z4948,Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z5775,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6678,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4162 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5109 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6008,Z2213,Z2213⟩,⟨(R u121 Z2964 121),Z6969,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4416,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1694 65),Z5262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u110 110),Z6216,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4820,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z5488 u91 91),Z1899,Z1899⟩,⟨Z2657,Z6484,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,Z5033,Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z5803,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2857,(R Z6733 u80 80),Z2857,Z2857⟩⟩,⟨⟨Z478,Z4190,Z478,Z478⟩,⟨(R Z1339 u94 94),(R (R Z5153 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,Z6048,Z2238,Z2238⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,Z4584,Z615,Z615⟩,⟨Z1746,Z5300,Z1746,Z1746⟩,⟨Z2440,Z6268,Z2440,Z2440⟩,⟨Z3441,Z7602,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4877,Z909,Z909⟩,⟨(R u54 Z1927 54),Z5559,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2693,Z6588,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z5066 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5835,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u54 Z2890 54),Z6817,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5172 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2270 100),Z6100,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3195 126),Z7146,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z647,Z4650,Z647,Z647⟩,⟨(R Z1788 u36 36),Z5370,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2501 u110 110),(R Z6322 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3493,Z7723,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,Z7846,(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R (R Z4733 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1853 100),Z5404,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2576,Z6380,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z4914 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5747,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u118 118),Z6644,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z387,(R (R Z4126 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5092 u20 20) u84 84) u91 91),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨(R u121 Z2952 121),Z6899,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4348 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1641 96),(R Z5211 u91 91),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2310,Z6168,Z2310,Z2310⟩,⟨Z3326,Z7263,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z771,(R (R Z4765 u20 20) u84 84),Z771,Z771⟩,⟨(R u100 Z1869 100),(R Z5464 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2634,Z6432,Z2634,Z2634⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1064,Z4971,Z1064,Z1064⟩,⟨Z2044,Z5780,Z2044,Z2044⟩,⟨Z2826,Z6688,Z2826,Z2826⟩⟩,⟨⟨Z452,(R (R Z4170 u20 20) u84 84),Z452,Z452⟩,⟨(R u121 Z1268 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6990,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z587,Z4548,Z587,Z587⟩,⟨(R u65 Z1703 65),Z5273,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2404 63),Z6228,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,(R Z7443 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4855,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5494 u91 91),Z1905,Z1905⟩,⟨Z2662,Z6500,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),Z3935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5047,Z1114,Z1114⟩,⟨Z2072,Z5812,Z2072,Z2072⟩,⟨(R Z2872 u127 127),Z6751,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z482,Z4240,Z482,Z482⟩,⟨(R u28 Z1347 28),(R (R Z5158 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3071,(R Z7069 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z623,Z4606,Z623,Z623⟩,⟨(R u100 Z1752 100),Z5308,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2451 u127 127),Z6284,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,Z7621,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),Z4884,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,Z5568,Z1951,Z1951⟩,⟨(R u100 Z2700 100),Z6600,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z335 7),Z4060,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5070 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z5843,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2914,Z6875,Z2914,Z2914⟩⟩,⟨⟨Z515,Z4299,Z515,Z515⟩,⟨Z1487,(R (R Z5176 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2274,Z6114,Z2274,Z2274⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7161,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4662,Z652,Z652⟩,⟨(R u100 Z1792 100),Z5379,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6332 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3501,Z7795,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7851,(R u1 Z17 1)⟩,⟨(R u7 Z720 7),(R (R Z4751 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1857 100),Z5409,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2607 u118 118),Z6392,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R (R Z4918 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5757,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2771,Z6656,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4136 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1217 96),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,(R Z5972 u80 80),Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4362 u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5215 u91 91),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6178,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7290,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z783 u32 32),Z4797,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1876,(R Z5471 u91 91),Z1876,Z1876⟩,⟨Z2645,Z6448,Z2645,Z2645⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨Z1073,Z5016,Z1073,Z1073⟩,⟨(R Z2055 u36 36),Z5790,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2836 63),Z6702,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z462,(R (R Z4174 u20 20) u84 84),Z462,Z462⟩,⟨(R u121 Z1280 121),(R (R Z5144 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨(R u57 Z3021 57),Z7036,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4563,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨(R u63 Z2413 63),Z6238,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3390,(R Z7465 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4862,Z864,Z864⟩,⟨Z1918,(R Z5501 u91 91),Z1918,Z1918⟩,⟨Z2666,Z6520,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5054,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R Z2876 u127 127),Z6762,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z486,(R Z4256 u91 91),Z486,Z486⟩,⟨(R u28 Z1398 28),(R (R Z5162 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨Z3118,(R Z7079 u80 80),Z3118,Z3118⟩⟩,⟨⟨Z629,Z4630,Z629,Z629⟩,⟨Z1756,(R Z5323 u91 91),Z1756,Z1756⟩,⟨Z2459,(R Z6294 u80 80),Z2459,Z2459⟩,⟨Z3458,Z7626,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,Z4891,Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z5578,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u100 Z2709 100),Z6610,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4083,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5077 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2925 u118 118),(R Z6886 u80 80),(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z523,Z4305,Z523,Z523⟩,⟨(R Z1498 u94 94),(R (R Z5181 u20 20) u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2278,Z6134,Z2278,Z2278⟩,⟨(R u126 Z3302 126),Z7171,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,Z4678,Z663,Z663⟩,⟨(R u100 Z1797 100),Z5384,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2518 57),(R Z6340 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7822,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z4757 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1861 100),(R Z5427 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2612 u118 118),Z6400,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1049,Z4933,Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z5766,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6664,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4154 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,Z5980,Z2207,Z2207⟩,⟨(R u121 Z2960 121),Z6931,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4406,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1666 1),Z5258,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6192,Z2339,Z2339⟩,⟨Z3357,(R Z7300 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z4806 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5479 u91 91),Z1893,Z1893⟩,⟨Z2649,Z6472,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5025,Z1077,Z1077⟩,⟨Z2059,Z5796,Z2059,Z2059⟩,⟨Z2848,Z6712,Z2848,Z2848⟩⟩,⟨⟨Z472,(R (R Z4179 u20 20) u84 84),Z472,Z472⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5149 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2234,Z6038,Z2234,Z2234⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7049,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z603,Z4576,Z603,Z603⟩,⟨(R u100 Z1740 100),Z5289,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2428,Z6252,Z2428,Z2428⟩,⟨Z3425,(R Z7488 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4869,Z897,Z897⟩,⟨Z1922,Z5540,Z1922,Z1922⟩,⟨Z2677,Z6572,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5828,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u54 Z2882 54),(R Z6791 u80 80),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z490,Z4278,Z490,Z490⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5167 u20 20) u84 84),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2255,Z6084,Z2255,Z2255⟩,⟨(R Z3123 u92 92),Z7105,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z638,Z4636,Z638,Z638⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6308 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,Z7632,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3764,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4899,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5715,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2723 54),Z6622,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z344 7),Z4106,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5081 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2930 u118 118),Z6890,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4328 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u63 Z1568 63),(R (R Z5187 u20 20) u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u100 Z2283 100),Z6144,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7198 u80 80),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4688,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1845 100),Z5393,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7830,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7842,(R u1 Z6 1)⟩,⟨Z705,Z4714,Z705,Z705⟩,⟨(R u100 Z1850 100),Z5399,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2551 121),Z6368,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4910 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,Z6638,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5086 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨(R u121 Z2949 121),Z6896,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,(R Z4342 u91 91),Z548,Z548⟩,⟨(R u96 Z1581 96),Z5202,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u100 Z2288 100),Z6158,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),(R (R Z4762 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1866 100),(R Z5460 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1056,Z4949,Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z5776,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6680,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4164 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5110 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6012,Z2216,Z2216⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6970,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,Z4524,Z574,Z574⟩,⟨(R u65 Z1695 65),Z5264,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2347,Z6220,Z2347,Z2347⟩,⟨Z3376,(R Z7421 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4850,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z5490 u91 91),Z1900,Z1900⟩,⟨Z2658,Z6486,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3899,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,Z5038,Z1103,Z1103⟩,⟨(R u100 Z2069 100),Z5804,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2858,Z6743,Z2858,Z2858⟩⟩,⟨⟨Z479,Z4212,Z479,Z479⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5154 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u121 Z3047 121),Z7064,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R u100 Z1749 100),Z5301,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2448 u127 127),Z6272,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3443,Z7603,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4878,Z910,Z910⟩,⟨Z1928,Z5561,Z1928,Z1928⟩,⟨Z2694,Z6592,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4050 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5839,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z6852,Z2897,Z2897⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5173 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2271,Z6104,Z2271,Z2271⟩,⟨(R u126 Z3200 126),Z7147,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z649,Z4658,Z649,Z649⟩,⟨(R Z1789 u36 36),Z5376,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6324 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3495,Z7728,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,Z7848,(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z4745,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1854 100),Z5405,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u54 Z2579 54),Z6382,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z4915 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z5748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2767 u118 118),Z6646,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5093 u20 20) u84 84) u91 91),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2187 u110 110),Z5964,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z553,(R Z4350 u91 91),Z553,Z553⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z5212 u91 91),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6172,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z7264,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,(R (R Z4766 u20 20) u84 84),Z773,Z773⟩,⟨(R u100 Z1870 100),(R Z5466 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2635,Z6436,Z2635,Z2635⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1067,Z4975,Z1067,Z1067⟩,⟨(R Z2052 u36 36),Z5783,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2827 63),Z6690,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z453,(R (R Z4171 u20 20) u84 84),Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R Z5138 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨Z3018,Z7005,Z3018,Z3018⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4554,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1704 65),Z5274,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2407 63),Z6232,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3385,(R Z7457 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z4856,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R Z5495 u91 91),Z1908,Z1908⟩,⟨Z2663,Z6508,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z5048,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2073 100),Z5814,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2873 u127 127),Z6759,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z483,Z4244,Z483,Z483⟩,⟨(R u28 Z1349 28),(R (R Z5159 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z6066,Z2243,Z2243⟩,⟨(R u28 Z3091 28),(R Z7075 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z625,Z4607,Z625,Z625⟩,⟨(R u100 Z1753 100),Z5310,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2452 u127 127),Z6286,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3449,Z7622,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z914 u84 84),Z4887,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2703,Z6602,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z336 7),(R Z4062 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z5844,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2921,Z6881,Z2921,Z2921⟩⟩,⟨⟨Z517,Z4301,Z517,Z517⟩,⟨(R Z1495 u94 94),(R (R Z5178 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2275,Z6118,Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7164,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,Z4664,Z653,Z653⟩,⟨(R u100 Z1793 100),Z5380,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2507,(R Z6334 u80 80),Z2507,Z2507⟩,⟨Z3503,Z7809,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7852,(R u1 Z18 1)⟩,⟨(R u7 Z722 7),(R (R Z4752 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1858 100),Z5412,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2608 u118 118),Z6394,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1044,(R (R Z4919 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5758,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6658,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4146 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,Z4380,Z557,Z557⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z5216 u91 91),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2332,Z6180,Z2332,Z2332⟩,⟨Z3352,Z7292,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z784 u32 32),(R Z4803 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1879,(R Z5473 u91 91),Z1879,Z1879⟩,⟨Z2646,Z6452,Z2646,Z2646⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1074,Z5017,Z1074,Z1074⟩,⟨(R Z2056 u36 36),Z5791,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z2839 63),Z6704,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z467,(R (R Z4176 u20 20) u84 84),Z467,Z467⟩,⟨Z1288,(R (R Z5145 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2230,Z6032,Z2230,Z2230⟩,⟨(R u57 Z3022 57),(R Z7038 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4570,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R Z1735 u36 36),Z5286,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2415 63),Z6240,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3412,(R Z7472 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z4863,Z882,Z882⟩,⟨Z1919,(R Z5503 u91 91),Z1919,Z1919⟩,⟨Z2667,Z6524,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5057 u20 20) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2080,Z5821,Z2080,Z2080⟩,⟨(R Z2877 u127 127),(R Z6780 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z487,Z4270,Z487,Z487⟩,⟨(R u28 Z1404 28),(R (R Z5163 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2249,Z6076,Z2249,Z2249⟩,⟨(R Z3119 u92 92),(R Z7080 u80 80),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z631,Z4632,Z631,Z631⟩,⟨Z1757,(R Z5324 u91 91),Z1757,Z1757⟩,⟨Z2461,(R Z6296 u80 80),Z2461,Z2461⟩,⟨Z3469,Z7627,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3760,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z935,Z4892,Z935,Z935⟩,⟨(R Z1972 u110 110),Z5581,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2714 u84 84),Z6612,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5078 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z5853,Z2131,Z2131⟩,⟨(R Z2926 u118 118),Z6887,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z526,Z4306,Z526,Z526⟩,⟨Z1499,(R (R Z5183 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u100 Z2279 100),Z6136,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7172,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4679,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1799 100),Z5387,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),(R Z6342 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7824,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R (R Z4758 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1862 100),(R Z5454 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨Z1050,Z4943,Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z5769,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6668,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4156 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),(R (R Z5106 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2209,Z5984,Z2209,Z2209⟩,⟨(R u121 Z2961 121),(R Z6933 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4407,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1672 1),Z5259,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u110 110),Z6200,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R Z7303 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4807 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5482 u91 91),Z1894,Z1894⟩,⟨Z2651,Z6476,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5026,Z1079,Z1079⟩,⟨(R u100 Z2061 100),Z5798,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2852,Z6713,Z2852,Z2852⟩⟩,⟨⟨Z473,(R (R Z4180 u20 20) u84 84),Z473,Z473⟩,⟨Z1322,(R (R Z5150 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨(R u57 Z3032 57),Z7051,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z4578,Z605,Z605⟩,⟨(R u100 Z1741 100),Z5294,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2431,Z6260,Z2431,Z2431⟩,⟨Z3427,Z7510,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z899,Z4870,Z899,Z899⟩,⟨Z1923,Z5547,Z1923,Z1923⟩,⟨(R (R Z2689 u20 20) u36 36),Z6576,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z5829,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2884,(R Z6792 u80 80),Z2884,Z2884⟩⟩,⟨⟨Z491,Z4280,Z491,Z491⟩,⟨Z1447,(R (R Z5168 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2258,Z6090,Z2258,Z2258⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7116,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z641,Z4639,Z641,Z641⟩,⟨Z1779,Z5337,Z1779,Z1779⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6316 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3473,Z7641,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3787,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z942 u20 20),(R (R Z4904 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,Z5725,Z1977,Z1977⟩,⟨(R u54 Z2729 54),Z6628,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4107,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z5082 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5863,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4330 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u63 Z1569 63),(R (R Z5188 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2284,Z6148,Z2284,Z2284⟩,⟨Z3317,(R Z7199 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4698,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1846 100),Z5394,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2544 121),Z6352,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43355 ok43355)
