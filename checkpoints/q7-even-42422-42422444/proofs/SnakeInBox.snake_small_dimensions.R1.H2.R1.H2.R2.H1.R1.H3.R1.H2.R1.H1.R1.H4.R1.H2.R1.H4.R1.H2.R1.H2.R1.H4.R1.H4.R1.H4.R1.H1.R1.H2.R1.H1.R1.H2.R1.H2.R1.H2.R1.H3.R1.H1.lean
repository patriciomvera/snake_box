import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 8781623039076013375510) (lf 90117)) (node (lf 12013838499) (lf 1008898681950502936) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 963864885103083564) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7453178234893030866952) (lf 1908841) (lf 1908841))) (node (node (lf 92368641532038) (lf 131950724382744) (lf 7969849213937586257956) (lf 92368641532038)) (node (lf 7046766629) (lf 1026932871938015256) (lf 7046766629) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 8855446060660679245876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1144046262788374734) (lf 7674755336560062316552) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 7969876242132420296752) (lf 14027202705)) (node (lf 16040468655) (lf 8633941003393546321948) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 1053947873035337792) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 1008922873824018516) (lf 10537361555) (lf 10537361555)) (node (lf 434217) (lf 963862685005971496) (lf 434217) (lf 434217)) (node (lf 14161633435) (lf 8855491114249139077204) (lf 14161633435) (lf 14161633435)) (node (lf 3359035) (lf 7969930269934786052116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3539315) (lf 7453277323980437848090) (lf 1204359)) (node (lf 55528894275589) (lf 1053936877918584856) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 8264979113515059462196) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175145129) (lf 7305649318299359805448) (lf 16175145129) (lf 16175145129))) (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 792724800190939174) (lf 112710479093893)) (node (lf 792726454291169416) (lf 123152148201496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082885) (lf 8412580091001303466042) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194345) (lf 6493920523659648335884) (lf 16175194345) (lf 16175194345))) (node (node (lf 46730922074131) (lf 954865381221548043) (lf 8560226103384309628990) (lf 46730922074131)) (node (lf 91882494649641645491159056) (lf 8265096193911231774748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933397) (lf 1144030862041055304) (lf 5704933397) (lf 5704933397)) (node (lf 3244303) (lf 8560145011103226118156) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 1144031962157006934) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454634) (lf 9371900844932887904296) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393488019486) (lf 9372026976508780085344) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342661) (lf 6493992586751244533782) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 92368036757528) (lf 7453250305681208459296) (lf 4630618117)) (node (lf 125906229436549) (lf 102259413696536) (lf 125906229436549) (lf 125906229436549)) (node (lf 963883583311200390) (lf 954862082686779444) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411765419) (lf 6494019600652427411464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 1026913080728420363) (lf 8560181054193896308774) (lf 1433745)) (node (lf 8633913991695816810634) (lf 756690504137375772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 1008908577958264890) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7305586270103599759372) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 1026926274868150283) (lf 8781623064364780814404) (lf 954862087049461892)) (node (lf 8855301943827497320592) (lf 7084324435803647606824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 8265096220299510841420) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326241) (lf 6124994653782087483412) (lf 3326241) (lf 3326241))) (node (node (lf 10805829783) (lf 128649974824971) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 9372026945722454507560) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7305541231908302716936) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7453250300183650320406) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 9328721944) (lf 8560262115688654241824) (lf 1122439)) (node (lf 95668720124038) (lf 105559961894936) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874309) (lf 7896161325630509187124) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929871) (lf 7674701293364533772296) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 8781505956480817807402) (lf 5435957261)) (node (lf 11879686309) (lf 7896017197248293535772) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192781) (lf 7896161332227578953792) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 7231844329804901122060) (lf 17114783959) (lf 17114783959))) (node (node (lf 48929945346057) (lf 125353386082376) (lf 1071971067906211920) (lf 48929945346057)) (node (lf 1387137825643986964) (lf 9371756729744811786280) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 8412679184486756958292) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 7010528441314304147476) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454623) (lf 954848888546885656) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362477601) (lf 954857684640268332) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727093284) (lf 666607517949919240) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375457) (lf 7969876227838769135638) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 6272613645666841002010) (lf 155659)) (node (lf 15235080355) (lf 1080956277062172696) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 8634085127377715462188) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243913) (lf 6493974564656153624584) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 221195) (lf 774704900767711243) (lf 7969876235535350530084) (lf 221195)) (node (lf 57727649128457) (lf 963886874261880856) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 8855464075059188760628) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788145326) (lf 8781587002582412951560) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1812127763) (lf 1053941275965161479) (lf 7453367415764194721854) (lf 1812127763)) (node (lf 12819226791) (lf 1008892084880998428) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1008918473160097864) (lf 5839151123) (lf 5839151123)) (node (lf 3482023) (lf 8560054939110678544396) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1080980467862077524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 335897) (lf 1053934678895558696) (lf 335897) (lf 335897)) (node (lf 14094516378) (lf 1053959967663243350) (lf 14094516378) (lf 14094516378)) (node (lf 3522875) (lf 7969687076654419230742) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7453367395972985421850) (lf 1335435)) (node (lf 95119098552483) (lf 864790088797028376) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 9371783757939645825076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 8560027915313891016712) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 810740295393411083) (lf 7305766428382346068006) (lf 7527046280383705464964)) (node (lf 1044931881915941000) (lf 125351171489816) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13758980237) (lf 1008908577555415098) (lf 13758980237) (lf 13758980237)) (node (lf 132507192074417) (lf 7453151215494289850380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 1144016568389681163) (lf 8781623061066245931070) (lf 46732801187861)) (node (lf 132503030849705) (lf 8855392004271011168284) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307530437) (lf 1026943867054456904) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 7674728317161321299980) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 123154362843232) (lf 86321998758028) (lf 86321998758028)) (node (lf 855786745484361882) (lf 1008898682353614888) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1080992560946430054) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 8781388851895389683734) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 94560952975371) (lf 7969786161343779700768) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1008908577555300376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 98962892193844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925325) (lf 7453250292487068925960) (lf 1925325) (lf 1925325))) (node (node (lf 1695883) (lf 1053934678895296523) (lf 972868785286086694) (lf 1695883)) (node (lf 26941055131685) (lf 756690506150641692) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1080966172667330618) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 675616916227932172) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 1053947873035026443) (lf 8781560015069509140550) (lf 84023517438318590189256710)) (node (lf 434227) (lf 8264916056523206393896) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 8855392030659290234956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162407) (lf 7674521155976508391444) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 139646433280011) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866543) (lf 8264952087519248678956) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181492323) (lf 8781280757807751200776) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 8560081966206000955414) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 116553869885451) (lf 7231871364596804927524) (lf 1122313)) (node (lf 22542605918217) (lf 112155286896664) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 8634031088580233429044) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 7305793433487435923464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 94564845453323) (lf 7453376411968333201450) (lf 3288604689)) (node (lf 1433647) (lf 8633886960198017777692) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8634031095177303195712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16510681304) (lf 8560009903114404757516) (lf 16510681304) (lf 16510681304))) (node (node (lf 48929945329673) (lf 128652189450312) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517749035156) (lf 8264979106917989695528) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348809) (lf 8412724220483030745172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 7305766418486741418004) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454609) (lf 85768752300056) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567408) (lf 1080958476085690412) (lf 12953567408) (lf 12953567408)) (node (lf 128108474179749) (lf 6272568599774962565128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 7674737329858134196246) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 7453205266386399789082) (lf 548899)) (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1053936877919060012) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 7674566185375712411656) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1269899) (lf 837755296490422283) (lf 891802892481642532) (lf 1269899)) (node (lf 128104447402149) (lf 1080980466318344216) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 1144013269855158324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913457) (lf 1044909887320735752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1080962874132037643) (lf 8781532989073698357310) (lf 14161191059)) (node (lf 1450033) (lf 1080949679992668188) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1080976068271767624) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 7305703363693911605260) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8265060171711282511912) (lf 1531963) (lf 1531963)) (node (lf 794653) (lf 8634103170363527299168) (lf 794653) (lf 794653)) (node (lf 3408193) (lf 7305631311597431685142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3408255) (lf 8781541976481743814682) (lf 1597603)) (node (lf 125906229436579) (lf 963869282075574296) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 7896071253637961613364) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943843) (lf 7231871349203642138632) (lf 16040943843) (lf 16040943843))) (node (node (lf 253963) (lf 92368037019688) (lf 8560145025396877279270) (lf 253963)) (node (lf 90068884478223274941366282) (lf 128649974824984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 8265060181606887161914) (lf 13758931085) (lf 13758931085)) (node (lf 16174948529) (lf 8559955859918876213260) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136283283) (lf 954868683179196480) (lf 891820484667686980) (lf 117110136283283)) (node (lf 106114751766673) (lf 1008892085283848220) (lf 106114751766673) (lf 106114751766673)) (node (lf 118761551708356) (lf 1053967664244621384) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195163) (lf 891789698342109196) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 1080987063388209163) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956091) (lf 1026913080863129640) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510223393) (lf 5682227753418909384712) (lf 6510223393) (lf 6510223393)) (node (lf 3162443) (lf 7305658333195195957270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 102263641554968) (lf 8560145022098342395936) (lf 13221601413)) (node (lf 6912548903) (lf 1080966172666970136) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 7822338320538517733428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974445) (lf 7453277314084833198088) (lf 1974445) (lf 1974445))) (node (node (lf 1433759) (lf 1144006673389568040) (lf 8560081977201117233194) (lf 1433759)) (node (lf 1351106279510458404) (lf 7822194192156302082076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 963875879145504832) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 6493947545257412608012) (lf 8523800679) (lf 8523800679))) (node (node (lf 117658348609670) (lf 1144019866924613643) (lf 8781587036667273412678) (lf 117658348609670)) (node (lf 12148170915) (lf 810740296735686696) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1008918473562914892) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 7231817312605183361044) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 1144046255204073483) (lf 53330676293661) (lf 53330676293661)) (node (lf 1144019871287689374) (lf 7822257251347178405932) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15772442787) (lf 6124985639985762959368) (lf 15772442787) (lf 15772442787)) (node (lf 3473751) (lf 7674701301061115166742) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760605864921497911300) (lf 125353386082328) (lf 7010528450110397169700) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 125351037042712) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 8412679166894570913844) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361578709332567638062) (lf 882780300064096264) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715085) (lf 864790088797028363) (lf 7231979457584931782704) (lf 10805715085)) (node (lf 7449485359) (lf 837755297430192156) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 8412724209487914467392) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640414) (lf 6272640659568023879692) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959257) (lf 954875276826345483) (lf 5972959257) (lf 5972959257)) (node (lf 417815) (lf 7896071247040891846696) (lf 417815) (lf 417815)) (node (lf 53332287332377) (lf 9371954912317672259668) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375413) (lf 7969876226739257507860) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079184) (lf 774711497837576216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 918828888829296684) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 8781541974282720559126) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7453250302382673575962) (lf 1204357)) (node (lf 55528357437477) (lf 963864884028997656) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 837768491569725492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 6272631650169745866760) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 7305703377987562766374) (lf 42334217805837)) (node (lf 97318121808009) (lf 117654589980696) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996997) (lf 864793387868880954) (lf 5167996997) (lf 5167996997)) (node (lf 1657386792662138928) (lf 5903624713299868942348) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 8560181067388035842110) (lf 12013756563)) (node (lf 62126769446953) (lf 8412634117704157593628) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 1026937269984591944) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 7305766414088694906892) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 117654589980683) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414162721943142426) (lf 8412670153098246389800) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 1080987063388258400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178821) (lf 8560009908611962896406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 8781388857392947822624) (lf 1409359877)) (node (lf 125906229469349) (lf 1053941275965161496) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 8633941016587685855284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442795) (lf 7969741112153366380552) (lf 15772442795) (lf 15772442795))) (node (node (lf 81605370723245044590002182) (lf 963862688294420520) (lf 7969876236634862157862) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 1144042956669141016) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 8855392020763685584954) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 6124994649384040972300) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 1008911876090232839) (lf 936856480941473860) (lf 117110136283269)) (node (lf 132504104607889) (lf 1026906483793362972) (lf 132504104607889) (lf 132504104607889)) (node (lf 118761551593620) (lf 1080992560946430024) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211553) (lf 909804096851623948) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 1080989263955099748) (lf 6375596059) (lf 6375596059)) (node (lf 8523341871) (lf 1080956277062680616) (lf 8523341871) (lf 8523341871)) (node (lf 15101264032) (lf 6272523563778688778248) (lf 15101264032) (lf 15101264032)) (node (lf 3342667) (lf 8560036930209727168534) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 105562444922904) (lf 7674737335355692335136) (lf 73735)) (node (lf 783718705347707014) (lf 954868679756480536) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57730333745223) (lf 918833286875807796) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992568731861164) (lf 8781442887394336833544) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1187857) (lf 864785690750451719) (lf 7674701312056231444522) (lf 1187857)) (node (lf 11879686315) (lf 7084360458003596869660) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 1080969471201968192) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 7453178237092054122508) (lf 974951) (lf 974951))) (node (node (lf 18143619768329) (lf 116557292929096) (lf 1071965570348073030) (lf 18143619768329)) (node (lf 837768498751226002) (lf 8264952085320225423400) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972895731106496662) (lf 1026932872072429644) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919787536) (lf 837755296490422296) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 7231790284410349322248) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244383) (lf 8781505945485701529622) (lf 3244383) (lf 3244383)))) (node (node (node (lf 756683911430455428) (lf 9328967704) (lf 7969786163542802956324) (lf 756683911430455428)) (node (lf 3288670245) (lf 139646433034264) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 7969885227341442498568) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456905) (lf 954862086109429812) (lf 8560145030894435418160) (lf 11879456905)) (node (lf 7449468967) (lf 864776895194464284) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 9371954901322555981888) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114775790) (lf 6494019602851450667020) (lf 17114775790) (lf 17114775790))) (node (node (lf 87421711769747) (lf 1053954470104891403) (lf 87421711769747) (lf 87421711769747)) (node (lf 974887) (lf 8855301938875533361192) (lf 974887) (lf 974887)) (node (lf 14564384981) (lf 9371972926716181774420) (lf 14564384981) (lf 14564384981)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 92363808899096) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 954857685848326188) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 8559964864919107715080) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 8560226081394077073430) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 1044917583902130198) (lf 155653)) (node (lf 15235063971) (lf 1026913080728420376) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9371909854331165917228) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 8781343808202534502408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 92368641532036) (lf 139647037456408) (lf 8781505953182282924068) (lf 92368641532036)) (node (lf 57727112224777) (lf 112157031759896) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455107) (lf 9371954894725486215220) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144046262788374702) (lf 7969930263337716285448) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7674638256168252833928) (lf 1008905279020367883) (lf 7674737344151785357360) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 9371810766343270563868) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 1080969471202213952) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 1026937269984591883) (lf 12550643867) (lf 12550643867)) (node (lf 434201) (lf 1008898681950765096) (lf 434201) (lf 434201)) (node (lf 1720522) (lf 9371999948313946046548) (lf 1720522) (lf 1720522)) (node (lf 3391803) (lf 8560226080294565445652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3252619) (lf 7453340374375221149722) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1080958476085461016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 837768493582991412) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033566376) (lf 7674584199774221926408) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 112711552966797) (lf 1080949679992307723) (lf 8560081975002093977638) (lf 112711552966797)) (node (lf 1044931881915957412) (lf 1053965465221333016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027432139) (lf 864793389882146874) (lf 14027432139) (lf 14027432139)) (node (lf 16175194321) (lf 7010429357724455305228) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 963872580610506763) (lf 8781587032269226901566) (lf 29139004497941)) (node (lf 97318524526761) (lf 8412670146501176623132) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 1008923970718318664) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 8781505939988143390732) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 1144031961552699403) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 8412679160297501147176) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913288357932668928030) (lf 1053967664244637796) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162439) (lf 7010501420816051503126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 92361661284363) (lf 8781415878990712094752) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 918836583665713176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113263053914246) (lf 963869282075738164) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071985919098699946) (lf 7010528434717234380808) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 92368037265448) (lf 7969930279830390702118) (lf 1695889)) (node (lf 8633913990596238000266) (lf 7527028272577902870556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 8855446063959214129210) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7453160222693544607756) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 105562176798784) (lf 8781695121958818873412) (lf 7822230220957683957892)) (node (lf 8855301943827497287824) (lf 774711499716657192) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 48934106488855) (lf 8412670172889455689804) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227941) (lf 7010438369321756573716) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 131950455947366) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117051) (lf 810742495758942252) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 7674611229068567592982) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1237127) (lf 112159246352408) (lf 8781695102167609573408) (lf 1237127)) (node (lf 1384489) (lf 1053947873035026456) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 7969849198544423469064) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 963864884028997643) (lf 7305793452179133595690) (lf 2214731785)) (node (lf 11879686285) (lf 8264952078723155656732) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192777) (lf 8265096213702441074752) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577798361) (lf 7305631306099873546252) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972893719) (lf 9060532296) (lf 1071975465952723032) (lf 5972893719)) (node (lf 99517816152213) (lf 7084387486198430908456) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 963886875335639124) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522861) (lf 7305676346494193844244) (lf 3522861) (lf 3522861))) (node (node (lf 106113677893777) (lf 963856087935844376) (lf 106113677893777) (lf 106113677893777)) (node (lf 1441187619047604256) (lf 963864884029227052) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474425541) (lf 5682272789415183171592) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 882787996645490710) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7010483408616565243930) (lf 286731)) (node (lf 12013887651) (lf 1144006672784883736) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8855446056262632734764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 7010483398720960593928) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 352267) (lf 810733703893778460) (lf 882795693226885156) (lf 352267)) (node (lf 7046766601) (lf 1008922871206674456) (lf 7046766601) (lf 7046766601)) (node (lf 13893198019) (lf 9371972909123995729972) (lf 13893198019) (lf 13893198019)) (node (lf 1144045712696787118) (lf 972852292611670024) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10134659219) (lf 1053941277911760948) (lf 7674728344649111994430) (lf 10134659219)) (node (lf 16040452263) (lf 1026906483658915868) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1026932871938015304) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 8781415867995595816972) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1080980466318344203) (lf 1286173) (lf 1286173)) (node (lf 4362510361) (lf 1080956277062434856) (lf 4362510361) (lf 4362510361)) (node (lf 14094516378) (lf 1080981565830119510) (lf 14094516378) (lf 14094516378)) (node (lf 3277119) (lf 6125039690877872898070) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3416479) (lf 8560172040397571784730) (lf 1597579)) (node (lf 99517145063587) (lf 98960878764056) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878448541828) (lf 864790089333997620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 6272640657369000624136) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980775231620) (lf 837761893560287243) (lf 7453340380972290916390) (lf 7527046286980775231620)) (node (lf 1400875) (lf 1053967664244621336) (lf 1400875) (lf 1400875)) (node (lf 14027432133) (lf 1026922976333332538) (lf 14027432133) (lf 14027432133)) (node (lf 132507191877809) (lf 7674512144379207122956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83418980732527781374738436) (lf 105562176553024) (lf 8781695118660283990078) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 9371900838335818137628) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530389) (lf 123152148201544) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 8560172032700990390284) (lf 3162391) (lf 3162391))) (node (node (lf 87971467526284) (lf 123152148201483) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 8634085125178692206632) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1144046255204073574) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 98965106622488) (lf 7453340377673756033056) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1026922976333217816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1053941275965325364) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925293) (lf 7674611221371986198536) (lf 1925293) (lf 1925293))) (node (node (lf 1302663) (lf 1080956277062172679) (lf 8781623047872106397734) (lf 1302663)) (node (lf 26941055131661) (lf 9371702679952213475356) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1144016568390041658) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8781325796003048243212) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 1080969472745799744) (lf 7969930297422576746566) (lf 86871553228934)) (node (lf 3959857203) (lf 8412490009113151242280) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 9371900864724097204300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1080992560946429963) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 8633886968994110799916) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 7231979443291280621590) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 117656804573208) (lf 7305658340891777351716) (lf 40134926082057)) (node (lf 57727112241189) (lf 116553870278680) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 8855392017465150701620) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 7453367386077380771848) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436088337) (lf 1053936877918584843) (lf 7674737340853250474026) (lf 5436088337)) (node (lf 3288719403) (lf 8855247889082935050268) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 8855392024062220468288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1900760) (lf 7010501415318493364236) (lf 1900760) (lf 1900760))) (node (node (lf 5972893717) (lf 131950455947336) (lf 5972893717) (lf 5972893717)) (node (lf 12148048020) (lf 9371783751342576058408) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348761) (lf 1008922871609426004) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260721) (lf 8781505944386189901844) (lf 3260721) (lf 3260721))) (node (node (lf 864779649745649808) (lf 1053928081825431576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953567392) (lf 1144008871808401452) (lf 12953567392) (lf 12953567392)) (node (lf 15369543845) (lf 6493929528659879837704) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 7969885235038023893014) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 7231862351899992031258) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 94562832187416) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 1080958476085936172) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139051561) (lf 7969714090555602108424) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1400971) (lf 864776899422322716) (lf 7969930278730879074340) (lf 1400971)) (node (lf 97318121824393) (lf 1144030862041055256) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 8855491096656953032756) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1071931485487611912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 1144013270459334708) (lf 7674737351848366751806) (lf 10403111059)) (node (lf 35737416605737) (lf 1144000075715379228) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761491) (lf 1144026463994478664) (lf 1761491) (lf 1761491)) (node (lf 3293449) (lf 7453277316283856453644) (lf 3293449) (lf 3293449))) (node (node (lf 1946378253) (lf 1026938371845161046) (lf 1946378253) (lf 1946378253)) (node (lf 1414164371814629418) (lf 8412634124301227360296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 696397) (lf 8855464099248444571744) (lf 696397) (lf 696397)) (node (lf 3473729) (lf 7674566193072293806102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7969903251635556663322) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1008905279020367896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7305658325498614562824) (lf 16040943819) (lf 16040943819))) (node (node (lf 385035) (lf 918826692020633640) (lf 8781505954281794551846) (lf 385035)) (node (lf 90068884532267569981440010) (lf 131948912361496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 8265096210403906191418) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 8781316788803793485836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626117) (lf 954868679756480523) (lf 8560181070686570725444) (lf 99516339626117)) (node (lf 132504104607917) (lf 8634085118581622439964) (lf 132504104607917) (lf 132504104607917)) (node (lf 118761551708308) (lf 128649974825032) (lf 118761551708308) (lf 118761551708308)) (node (lf 3375389) (lf 8560181039900245147660) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 1144037459715145824) (lf 4228128799) (lf 4228128799)) (node (lf 8523358271) (lf 8855464068462118993960) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738332016672) (lf 5903588682303826657288) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 7453232285785140805654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 102258473893899) (lf 8781505950983259668512) (lf 11074183301)) (node (lf 6912598055) (lf 1144016568389681176) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 7896125296833490157620) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876173) (lf 7674638242969750470664) (lf 1876173) (lf 1876173))) (node (node (lf 1695903) (lf 1144006672784883723) (lf 7231979454286396899370) (lf 1695903)) (node (lf 1351106279510458380) (lf 8264916049926136627228) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1008911876090298432) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7010456379322219577356) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768341) (lf 112159246352456) (lf 8560262136579375169606) (lf 18143619768341)) (node (lf 12148170899) (lf 7527082322370501181480) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 8634085144969901506636) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326247) (lf 7305604288900155785236) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293657) (lf 756690501989793816) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 8264979109117012951084) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1053967672365564066) (lf 6272559592575707807752) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3490135) (lf 7969849206241004863510) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869319544422404) (lf 125351036649483) (lf 8560054952304818077732) (lf 79791760605869319544422404)) (node (lf 2751782921) (lf 6845693976) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 963869283149594676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110621361578709332299202606) (lf 8560172030501967134728) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 98965106786356) (lf 7453340386469849055280) (lf 11879456909)) (node (lf 3154468903) (lf 7822257242551085383708) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1008911876493148224) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563640382) (lf 7010510422517748121612) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893705) (lf 963882476215304203) (lf 5972893705) (lf 5972893705)) (node (lf 516135) (lf 8265006128515753967656) (lf 516135) (lf 516135)) (node (lf 48933972287513) (lf 1026937270118940756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391797) (lf 882786897133862932) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880453062800) (lf 810740295393411096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4765294659) (lf 7896161321232462676012) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7674521149379438624776) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359079) (lf 7674755344256643710998) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7674611231267590848538) (lf 1335429)) (node (lf 55528894308389) (lf 1008900880973791256) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 7527109350565335220276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960348811304) (lf 6493992579054663139336) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 7453277330577507614758) (lf 80999653353768227677749252)) (node (lf 128104984289445) (lf 1080981565829988376) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 7822284280641524072506) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 6051198665889813790732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 102259413696523) (lf 8781541996272953114686) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 918820092736274460) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 116555078336584) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 7453340366678639755276) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 1053959967663112203) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 954855486825070632) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701855) (lf 1144037459110969440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195205) (lf 8781370837496880168982) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 9060532235) (lf 8560036935707285307424) (lf 2483101701)) (node (lf 125905424130181) (lf 1080962874132037656) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 747672311242735624) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187979) (lf 1008898684568207400) (lf 7674737338654227218470) (lf 1187979)) (node (lf 129205167022243) (lf 1144046255204073496) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 9371900854828492554298) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 6272568601973985820684) (lf 811091) (lf 811091))) (node (node (lf 810733704834072708) (lf 1008911878707740736) (lf 8560226106682844512324) (lf 810733704834072708)) (node (lf 7084346957107568115856) (lf 9371972895929856196636) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 1144042956669141064) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 8781559983183671934988) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1080989262411497483) (lf 6375596055) (lf 6375596055)) (node (lf 8523341855) (lf 1144006672785391656) (lf 8523341855) (lf 8523341855)) (node (lf 15101198496) (lf 6493884492663606050824) (lf 15101198496) (lf 15101198496)) (node (lf 3375437) (lf 6494019608349008805910) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 4832034823) (lf 891800693458386976) (lf 188423)) (node (lf 783718705347707014) (lf 963875879145439256) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 8633995059783214399540) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7231979435594699227144) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 864785695515344940) (lf 7969849217236121141290) (lf 1140957193)) (node (lf 11611234469) (lf 810733699665920028) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434569) (lf 1144019866924679232) (lf 62127843434569) (lf 62127843434569)) (node (lf 974935) (lf 7969687071156861091852) (lf 974935) (lf 974935))) (node (node (lf 2214797335) (lf 116553870278667) (lf 8781695123058330501190) (lf 2214797335)) (node (lf 1482805) (lf 8412526037910170271784) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 8634103159368411021388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326251) (lf 7305631310497920057364) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972785569808) (lf 864776894657298456) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4362592305) (lf 8412580083304722071596) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 7305577260705321746440) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277151) (lf 7305793441184017317910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79174032212100) (lf 128649974185995) (lf 8560081973902582349860) (lf 79174032212100)) (node (lf 26940786647049) (lf 954875276826345496) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175202411205714526218) (lf 8412724202890844700724) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203907735727) (lf 891787499318853640) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026940553) (lf 954862082686615563) (lf 8781505959779352690736) (lf 14026940553)) (node (lf 11879702699) (lf 7822284264148849655836) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 1026926275002662976) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140204243271870) (lf 7010528436916257636364) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 102815008792731) (lf 1080976068271767563) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228177943) (lf 9371810772940340330536) (lf 4228177943) (lf 4228177943)) (node (lf 15101272279) (lf 1053958868151615572) (lf 15101272279) (lf 15101272279)) (node (lf 3359031) (lf 7969885233938512265236) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 918826688060915736) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8634031084182186917932) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8781325793804024987656) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3228009) (lf 8781587010278994346006) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 1071939182069006358) (lf 286725)) (node (lf 11476983971) (lf 92365822165016) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8412724198492798189612) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 6125039683181291503624) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 139647305891864) (lf 7305793448880598712356) (lf 1138699)) (node (lf 3288670217) (lf 1080976068271767576) (lf 3288670217) (lf 3288670217)) (node (lf 13893214411) (lf 1026919677932896308) (lf 13893214411) (lf 13893214411)) (node (lf 1080995317913600174) (lf 936823495592640520) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1543675923) (lf 1026919677798285323) (lf 7969885249331675054128) (lf 1543675923)) (node (lf 12819226795) (lf 918820090991411228) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1144019866924924992) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7969759128750899150860) (lf 3195139) (lf 3195139))) (node (node (lf 12550660251) (lf 116555078336523) (lf 12550660251) (lf 12550660251)) (node (lf 532521) (lf 1026913080728682536) (lf 532521) (lf 532521)) (node (lf 1720474) (lf 9372026969911710318676) (lf 1720474) (lf 1720474)) (node (lf 3440955) (lf 7305604289999667413014) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3449251) (lf 7969849208440028119066) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1144008871808172056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 8633913994989921583156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 7969732104954111623176) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 774711497837576203) (lf 8781442903887011250214) (lf 6346382602072256233604)) (node (lf 1044928033423917192) (lf 1080987063388209176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 918836583665827898) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194289) (lf 7231790286609372577804) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190542357) (lf 102261426962443) (lf 972881979425620030) (lf 46731190542357)) (node (lf 106114751783085) (lf 954848889755303964) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 1026938369496236104) (lf 5704818709) (lf 5704818709)) (node (lf 3293455) (lf 7305793435686459179020) (lf 3293455) (lf 3293455))) (node (node (lf 87971467575444) (lf 1026943869403299936) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 963862686079828008) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424395685918) (lf 1080989262411513956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211591) (lf 7231862349700968775702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 92368305192984) (lf 7010555469509138186272) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 954865381221548056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 1008905279020531764) (lf 117661100425350) (lf 117661100425350)) (node (lf 1974507) (lf 7231889363602151653384) (lf 1974507) (lf 1974507))) (node (node (lf 1302667) (lf 92365822165003) (lf 936839988267057190) (lf 1302667)) (node (lf 8633913991695749628042) (lf 7822176177757792567324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 9371954898024021098554) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7674521151578461880332) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248516) (lf 105559961894923) (lf 7674755370644922777670) (lf 954862087519248516)) (node (lf 8855301943827363070096) (lf 7527046293573482151976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641470535) (lf 954875278034370636) (lf 52232641470535) (lf 52232641470535)) (node (lf 3309861) (lf 7231799298206673846292) (lf 3309861) (lf 3309861))) (node (node (lf 10671579287) (lf 131948912361483) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117039) (lf 7822230229749414133804) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 7674476113383164837896) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 8781415873493153955862) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 112155286503435) (lf 6494001601647080685604) (lf 1368199)) (node (lf 26940786663461) (lf 1080969471201902616) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 8412670159695316156468) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856897071) (lf 8560145008904202862600) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 7674728333653995716650) (lf 3288473609)) (node (lf 11611185293) (lf 8412526031313100505116) (lf 11611185293) (lf 11611185293)) (node (lf 62127843385361) (lf 8412670166292385923136) (lf 62127843385361) (lf 62127843385361)) (node (lf 2015464) (lf 7453205258689818394636) (lf 2015464) (lf 2015464))) (node (node (lf 2214797333) (lf 6845693963) (lf 2214797333) (lf 2214797333)) (node (lf 12148162724) (lf 837761894499958824) (lf 12148162724) (lf 12148162724)) (node (lf 48934106603593) (lf 8855401042256591503444) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 7453250299084138692628) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 1008892084880637976) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 1008900880974020652) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 5903633718300100444168) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 8560172038198548529174) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 7231844337501482516506) (lf 548875)) (node (lf 15235113123) (lf 810742494416699416) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 7231844327605877866504) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 614411) (lf 810733698323546123) (lf 7674737337554715590692) (lf 614411)) (node (lf 97318121824421) (lf 1026937269984591896) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 1053941275965571124) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1053941275965161483) (lf 7969876249829001691198) (lf 10403094675)) (node (lf 16040583343) (lf 85768752660508) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 112157031759944) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 7010555458514021908492) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1144030862645379156) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362412057) (lf 1144006672785145896) (lf 4362412057) (lf 4362412057)) (node (lf 794709) (lf 1144031961552830550) (lf 794709) (lf 794709)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3359103) (lf 7674737332057157451802) (lf 1335443)) (node (lf 125905424130211) (lf 918833285130780696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276495052932) (lf 7527136372163099492404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 6494001586253917896712) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 864783496492089384) (lf 7969849215037097885734) (lf 139275)) (node (lf 58827831877675) (lf 1080989262411497496) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1144016568389795898) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145169) (lf 7969660049559096819724) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516339626131) (lf 918839886160166976) (lf 7674737355146901635140) (lf 99516339626131)) (node (lf 106114751766697) (lf 963856089010061340) (lf 106114751766697) (lf 106114751766697)) (node (lf 117112149942421) (lf 1053965465221333064) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 7453376395475658784780) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1053965465221333003) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 8855446054063609479208) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 5460866824533992112136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7010510428015306260502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 98959536357387) (lf 7674701306558673305632) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 102261426962456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166964805) (lf 1080962874132201524) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974501) (lf 7231916385199915925512) (lf 1974501) (lf 1974501))) (node (node (lf 1433735) (lf 1080956278606266408) (lf 1044926379995152422) (lf 1433735)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 918839882200711232) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 6125012663782550487052) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 963857191810515078) (lf 1080969471201902603) (lf 936857580453101638) (lf 963857191810515078)) (node (lf 483379) (lf 774711501729923112) (lf 483379) (lf 483379)) (node (lf 103367511432038939215052822) (lf 8265105227498765598796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227943) (lf 8781325800401094754324) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 1144042956669141003) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144299262110) (lf 8855247897879028072492) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 5682263782215928414216) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 7305766419586253045782) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794008) (lf 747687704405524516) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 117653516124184) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 9371900851529957670964) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 7674728314962298044424) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1144008871808172043) (lf 7969885246033140170794) (lf 5436219409)) (node (lf 3288719399) (lf 9371756723147742019612) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 9371900858127027437632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087))) (node (node (lf 2214797321) (lf 139647037456456) (lf 2214797321) (lf 2214797321)) (node (lf 516147) (lf 864783492264230952) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 8634085149367948017748) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837821505680) (lf 1080949679992307736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115624206496) (lf 7822338316140471222316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1044961022799544484) (lf 7010438362724686807048) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457381) (lf 891795195900248086) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 7231889373497756303386) (lf 1106053)) (node (lf 55528894275619) (lf 918828887084204056) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1144008871808647212) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129453998121) (lf 8560009900915381501960) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1663115) (lf 864776894657298443) (lf 6494019617145101828134) (lf 1663115)) (node (lf 128104984289447) (lf 1008923970718318616) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 9371999930721760002100) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 5534689831825006821388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1144013269854748683) (lf 7969885257028256448574) (lf 12013723795)) (node (lf 62125695672361) (lf 7822338307344378200092) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 963886874261880904) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 1026938369496236043) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 7896161319033439420456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 696349) (lf 9371972933313251541088) (lf 696349) (lf 696349)) (node (lf 3522881) (lf 7969714098252183502870) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3473791) (lf 7010501426313609642016) (lf 1089541)) (node (lf 95119098552453) (lf 1026919677798285336) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 8412580087702768582708) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943787) (lf 7453232278088559411208) (lf 16040943787) (lf 16040943787))) (node (node (lf 647179) (lf 918826688060915723) (lf 7305793449980110340134) (lf 647179)) (node (lf 102815948431523) (lf 139646433280024) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 1085498367650955440) (lf 5682272791614206427148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108525670533) (lf 963875882433953856) (lf 8781541999571487998020) (lf 117108525670533)) (node (lf 106114751733905) (lf 8855446047466539712540) (lf 106114751733905) (lf 106114751733905)) (node (lf 972894631594852500) (lf 131948912361544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3473693) (lf 8781541968785162420236) (lf 3473693) (lf 3473693))) (node (node (lf 6375612447) (lf 1144037459110920203) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 9371972902526925963304) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709622460577) (lf 6051162634893771505672) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 7969741119849947774998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 7305793446681575456800) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 105557948629016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 8265060178308352278580) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876141) (lf 7969786148149640167432) (lf 1876141) (lf 1876141))) (node (node (lf 1695919) (lf 810742494416699403) (lf 7305766430581369323562) (lf 1695919)) (node (lf 1351104630041640972) (lf 774704904660156444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1026926274868215872) (lf 16040714439) (lf 16040714439)) (node (lf 1040503) (lf 7231817308207136849932) (lf 1040503) (lf 1040503))) (node (node (lf 13745439023113) (lf 112155286896651) (lf 8781623065464292442182) (lf 13745439023113)) (node (lf 12550824099) (lf 7822230227550390878248) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162411) (lf 7453178241490100633620) (lf 3162411) (lf 3162411))) (node (node (lf 87045020344130017658339344) (lf 774704900767711256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1144019871287591070) (lf 864785691287486508) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 855766398881218582) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517784) (lf 7010555471708161441828) (lf 79791760605869320014209030)) (node (lf 7046766631) (lf 128649974579224) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527523827993837576) (lf 8634040095779488186420) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 110621361574202983892762670) (lf 8781532959386884407304) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940557) (lf 98960878764043) (lf 7674701315354766327856) (lf 14026940557)) (node (lf 7449468971) (lf 8264979100320919928860) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 8634085138372831739968) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884563509310) (lf 7453232280287582666764) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 1026932871938015243) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 8412580081105698816040) (lf 516119) (lf 516119)) (node (lf 53332287234073) (lf 8634103163766457532500) (lf 53332287234073) (lf 53332287234073)) (node (lf 3424565) (lf 8560172037099036901396) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 837761893560287256) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8265096202707324796972) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 7969669054559328321544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408231) (lf 7969930271034297679894) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 7969759136447480545306) (lf 1597573)) (node (lf 55528894341157) (lf 1026915279751708696) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 7822257255745224917044) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145189) (lf 7010501413119470108680) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 7674638259462424887334) (lf 81000833945388945089052676)) (node (lf 128104447385737) (lf 1144031961552699416) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7896071256936496496698) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488242360368) (lf 6124985642184786214924) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 102263910105146) (lf 8560199081786545356862) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 8855355975473992138780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1744981) (lf 1053958868151468104) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7674701295563557027852) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 1080981567373705302) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 8634031081983163662376) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 8855491120846208843872) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227973) (lf 6125057705276382412822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 85770966892568) (lf 7010528447911373914144) (lf 4630585349)) (node (lf 99517413499013) (lf 1144013269854748696) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 9371810779537410097204) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 8560036922513145774088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 1008898681950502923) (lf 7969885243834116915238) (lf 1187975)) (node (lf 6862972516324592599178) (lf 6641584557038233780252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 9371909862027747311674) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 6493929530858903093260) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 1008911876090232843) (lf 8781587035567761784900) (lf 954848892909928580)) (node (lf 8855301943827497320616) (lf 1053928081826037788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232775721043) (lf 1144046255204073544) (lf 52232775721043) (lf 52232775721043)) (node (lf 3277089) (lf 1071933684510867468) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 1144039658738401380) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608856825886) (lf 8855491090059883266088) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709555343520) (lf 7010393326728413020168) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178833) (lf 7010528442413815775254) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 9060286488) (lf 8560181050895361425440) (lf 319495)) (node (lf 92370185240710) (lf 1008911876090232856) (lf 92370185240710) (lf 92370185240710)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929895) (lf 7305766411889671651336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 864785690750451723) (lf 855777393997496362) (lf 2214731789)) (node (lf 11611234445) (lf 7527082315773431414812) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 7822338327135587500096) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089207) (lf 693631314737446924) (lf 2089207) (lf 2089207))) (node (node (lf 48930482233367) (lf 117656804573256) (lf 936859779476357194) (lf 48930482233367)) (node (lf 3557187605) (lf 810740298748952616) (lf 3557187605) (lf 3557187605)) (node (lf 1108004270018969750) (lf 1080976068271980620) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3375405) (lf 8781388850795878055956) (lf 3375405) (lf 3375405))) (node (node (lf 106113677910173) (lf 85766739034136) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 864785693300752428) (lf 4362592289) (lf 4362592289)) (node (lf 13134550210374361710628) (lf 7674512142180183867400) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 131950455947288) (lf 7305766427282834440228) (lf 756683911430455428)) (node (lf 57727649128485) (lf 963882476215304216) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 1008905279423381556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 8560181037701221892104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 7305793455477668479024) (lf 11879587985)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 8855464081656258527296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114775742) (lf 7231889365801174908940) (lf 17114775742) (lf 17114775742))) (node (node (lf 10671595675) (lf 1144026463994478603) (lf 10671595675) (lf 10671595675)) (node (lf 11437512784544167936022) (lf 918826688061177896) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 15101272277) (lf 1080980466318491732) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 8560181044298291658772) (lf 3227961) (lf 3227961))) (node (node (lf 11208532131) (lf 954855485616750616) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855392013067104190508) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 5903651732698609958920) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309929) (lf 972859989193064470) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 8781695096670051434518) (lf 548869)) (node (lf 12013854883) (lf 1053934678895296536) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1008900881376870444) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 6272613635771236352008) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 106507) (lf 756690501989793803) (lf 7674728330355460833316) (lf 106507)) (node (lf 7046832169) (lf 1144026463994478616) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 8634103146174271488052) (lf 13758980291) (lf 13758980291)) (node (lf 9372026984762365821102) (lf 8560226073697495678984) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812111379) (lf 98962892029963) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 16040452267) (lf 954848888547246108) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 954875276826345544) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 765688908775505932) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1053958868151468043) (lf 12550627475) (lf 12550627475)) (node (lf 532505) (lf 92365822427176) (lf 532505) (lf 532505)) (node (lf 1654938) (lf 1026938369630568534) (lf 1654938) (lf 1654938)) (node (lf 3473723) (lf 7674539171474529533974) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3187075) (lf 7305793443383040573466) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 837768490630152216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839618) (lf 8855274923874838855732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 738665111987978248) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 810740300963545128) (lf 7231979452087373643814) (lf 7526974222789667537028)) (node (lf 1044931881915957384) (lf 1144037459110920216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13758980293) (lf 954865381221662778) (lf 13758980293) (lf 13758980293)) (node (lf 132507192074449) (lf 7305577262904345001996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 1080966172666970123) (lf 8560262132181328658494) (lf 46732801155093)) (node (lf 106114751783081) (lf 8634031075386093895708) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544182333624451366932) (lf 1144031961552699464) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326223) (lf 7453367388276404027404) (lf 3326223) (lf 3326223))) (node (node (lf 87971467575436) (lf 1026943867054456843) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 8412724196293774934056) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913288357382309134366) (lf 1144039658134224996) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227975) (lf 8560027923010472411158) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 94567060045848) (lf 7305703374689027883040) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 963872580610506776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661570228358) (lf 1026919677798449204) (lf 117661570228358) (lf 117661570228358)) (node (lf 1925349) (lf 7305676339897124077576) (lf 1925349) (lf 1925349))) (node (node (lf 1433739) (lf 92368305700904) (lf 8560226090190170095654) (lf 1433739)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9371972912422530613306) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7969669056758351577100) (lf 1859795) (lf 1859795))) (node (node (lf 5838675991) (lf 1053947874981527616) (lf 909835982688829510) (lf 5838675991)) (node (lf 1466419) (lf 7822194198753371848744) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8634031101774372962380) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326245) (lf 7305586274501646270484) (lf 3326245) (lf 3326245))) (node (node (lf 12819095707) (lf 139647037456486) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117023) (lf 7896017206044386557996) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 8559919828922833928200) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 7010555464011580047382) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 116557292929048) (lf 7010510435711887654948) (lf 1630343)) (node (lf 2751782949) (lf 1144019866924613656) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 954862083894837300) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 8781505937789120135176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 1026915279751708683) (lf 7969876238833885413418) (lf 5435957257)) (node (lf 792728653582860428) (lf 810733701679185948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 954868680964603968) (lf 62128917192721) (lf 62128917192721)) (node (lf 2015448) (lf 7674566187574735667212) (lf 2015448) (lf 2015448))) (node (node (lf 1677893641) (lf 128651921014856) (lf 1677893641) (lf 1677893641)) (node (lf 12148162708) (lf 7822257249148155150376) (lf 12148162708) (lf 12148162708)) (node (lf 48934106603545) (lf 9371909876321398472788) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211569) (lf 7231916391796985692180) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454621) (lf 1026906483658555416) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624206496) (lf 94564845682732) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241445) (lf 6124994647185017716744) (lf 15638241445) (lf 15638241445)) (node (lf 3375461) (lf 8781532967083465801750) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 7305631313796454940698) (lf 548883)) (node (lf 8338730055520019054755) (lf 837764092583575576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 8855464070661142249516) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 7305631303900850290696) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155211) (lf 810733704162213916) (lf 7969885242734605287460) (lf 1155211)) (node (lf 92919941079177) (lf 116555078336536) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246211) (lf 1080962874132447284) (lf 15772246211) (lf 15772246211)) (node (lf 62129856913489) (lf 8781623031379431981064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1053941278180196404) (lf 8560172060188781084734) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1053928081825792028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1053954470104891464) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 7231916387398939181068) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1144030862041055243) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405158271601672216) (lf 7822338313941447966760) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 794701) (lf 1026943867188707424) (lf 794701) (lf 794701)) (node (lf 3375425) (lf 7231844335302459260950) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8560181047596826542106) (lf 1597587)) (node (lf 99517413499043) (lf 954862082686615576) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 7010510420318724866056) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 864783491727163403) (lf 855775194974240806) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1144039658134208536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432077) (lf 7822338323837052616762) (lf 14027432077) (lf 14027432077)) (node (lf 16175145137) (lf 666609716973174796) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108525670547) (lf 918839882200645643) (lf 7969885260326791331908) (lf 117108525670547)) (node (lf 97318390276241) (lf 8412724189696705167388) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 1080987063388209224) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 7674737324360576057356) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1080987064931844192) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 9371954888128416448552) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 5534653800828964536328) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490121) (lf 7231871356900223533078) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 98965375057944) (lf 7969849211738563002400) (lf 11074117765)) (node (lf 1368103) (lf 1053944574500093976) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1144013269854912564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974477) (lf 7305703361494888349704) (lf 1974477) (lf 1974477))) (node (node (lf 1695879) (lf 1080956277062172683) (lf 7010555475006696325162) (lf 1695879)) (node (lf 26941055082509) (lf 774704902646890524) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 954868679756546112) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1144019867529101376) (lf 8560226107782356140102) (lf 117657878806662)) (node (lf 12550840499) (lf 7084360464600666636328) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 8412724216084984234060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260711) (lf 7010456383720266088468) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777241) (lf 1144046255808168048) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019871287689390) (lf 9371756731943835041836) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15772442819) (lf 5903624711100845686792) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 7453340372176197894166) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 123151744958475) (lf 8560036937906308562980) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 123151745351704) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 8265105214304626065460) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 7969876220142187741192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 864790093561856052) (lf 7674755355251759988778) (lf 9731940489)) (node (lf 4228259887) (lf 7084387479601361141788) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 9371909865326282195008) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438225983) (lf 8560027917512914272268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 139646433034251) (lf 48930482233353) (lf 48930482233353)) (node (lf 417831) (lf 7822284270745919422504) (lf 417831) (lf 417831)) (node (lf 53332287332425) (lf 8855446078252865290324) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326257) (lf 7674728321559367811092) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880453079196) (lf 1144000075715018776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953452704) (lf 8265060173910305767468) (lf 12953452704) (lf 12953452704)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506533) (lf 8560181045397803286550) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 7305676349792728727578) (lf 1138821)) (node (lf 29140078370853) (lf 954857684640038936) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 7084387492795500675124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 85770967253020) (lf 7010555472807673069606) (lf 1155085)) (node (lf 128104447402121) (lf 1026938369496236056) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921869) (lf 9372026952319524274228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 5682263784414951669772) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161207443) (lf 864793392096739386) (lf 891817186132803646) (lf 14161207443)) (node (lf 62126769446957) (lf 8265060165114212745244) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 1008922871206674504) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 8560081960708442816524) (lf 3195149) (lf 3195149))) (node (node (lf 2214830093) (lf 117656804704342) (lf 2214830093) (lf 2214830093)) (node (lf 1414164371814563866) (lf 8265096200508301541416) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 630813) (lf 1053965465221382240) (lf 630813) (lf 630813)) (node (lf 3547567) (lf 720658410059857942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3506559) (lf 7231862355198526914592) (lf 872488965)) (node (lf 99517145063557) (lf 98962892029976) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687883331) (lf 864790091347263540) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442827) (lf 7674593206973476683784) (lf 15772442827) (lf 15772442827))) (node (node (lf 385055) (lf 954855485616750603) (lf 7674728331454972461094) (lf 385055)) (node (lf 129205167038635) (lf 1080992560946429976) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 954865382429720634) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 963875879145439243) (lf 7969930296323065118788) (lf 117110136348821)) (node (lf 132504104607913) (lf 9371954881531346681884) (lf 132504104607913) (lf 132504104607913)) (node (lf 117112082825364) (lf 139646433280072) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 125351171489803) (lf 2080595991) (lf 2080595991)) (node (lf 8523341883) (lf 1053934678895804456) (lf 8523341883) (lf 8523341883)) (node (lf 15101264080) (lf 6124949611188743929864) (lf 15101264080) (lf 15101264080)) (node (lf 3293515) (lf 747680007824130070) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 105557411430411) (lf 8560172043696106668064) (lf 13221798021)) (node (lf 96218610196643) (lf 918839882200645656) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535120453641) (lf 8412634130898297126964) (lf 44535120453641) (lf 44535120453641)) (node (lf 1679533) (lf 8560081958509419560968) (lf 1679533) (lf 1679533))) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7453340383171314171946) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 6862999529118679597084) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 105559961960512) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 112159514787912) (lf 1044943972181196870) (lf 1677910037)) (node (lf 12550824083) (lf 7896017203845363302440) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 9371954907919625748556) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195179) (lf 7010483405318030360596) (lf 3195179) (lf 3195179))) (node (node (lf 87046200935750735069642768) (lf 810733698323546136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1144019321196232862) (lf 7822284272944942678060) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 7010429355525432049672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211615) (lf 8560145016600784257046) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92918464454789) (lf 9060532248) (lf 7305703376888051138596) (lf 92918464454789)) (node (lf 57727112241161) (lf 131948912115736) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 8855401024664405458996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735787) (lf 7674737322161552801800) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715081) (lf 918833285130780683) (lf 7969849220534656024624) (lf 10805715081)) (node (lf 4228243495) (lf 9371783744745506291740) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 8855446067257749012544) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310388927) (lf 747674510265991180) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404098780955983101962) (lf 112157031759883) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 319511) (lf 864783494277496872) (lf 319511) (lf 319511)) (node (lf 123709622509781) (lf 8855464092651374805076) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473717) (lf 8781532965983954173972) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 864783491727163416) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 675614717204676616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 936831192174034966) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 765696605356900378) (lf 1138823)) (node (lf 55528357404677) (lf 94564845453336) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 7896044232040197341236) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241449) (lf 7231862342004387381256) (lf 15638241449) (lf 15638241449))) (node (node (lf 112710479126669) (lf 85768752300043) (lf 7969786164642314584102) (lf 112710479126669)) (node (lf 128104984289417) (lf 1026943867054456856) (lf 128104984289417) (lf 128104984289417)) (node (lf 12248998395249496195084) (lf 8265006138411358617658) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792259289136) (lf 6272559594774731063308) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1220629) (lf 918836583665713163) (lf 8781560010671462629438) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 9371864809538799108124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933445) (lf 1080980466318344264) (lf 5704933445) (lf 5704933445)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1080981565829988363) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8855392010868080934952) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418591) (lf 9371999954911015813216) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293509) (lf 6272631657866327261206) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 85771235328024) (lf 7231889376796291186720) (lf 2483134469)) (node (lf 125906229502117) (lf 864793387331960856) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 918833285130944564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 8781397851398063046664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 1026913083077722152) (lf 891803991993270310) (lf 1302673)) (node (lf 8633859947400709554314) (lf 7084306414808068325404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 8412724206189379584058) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 7231799293808627335180) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087519248530) (lf 1026926277217255488) (lf 8560262135479863541828) (lf 954862087519248530)) (node (lf 8855234388183685070992) (lf 6641602578033813061672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 7896161338824648720460) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293473) (lf 5903633724897170210836) (lf 3293473) (lf 3293473))) (node (node (lf 10805829787) (lf 1144039658134208523) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 9371999924124690235432) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709555343520) (lf 7231754255613330292744) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211601) (lf 7305676347593705472022) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 4832034827) (lf 8560226086891635212320) (lf 581639)) (node (lf 95668787273862) (lf 1026926274868150296) (lf 95668787273862) (lf 95668787273862)) (node (lf 48933703852101) (lf 9371864822732938641460) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 7453340364479616499720) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 8560145027595900534826) (lf 3288473613)) (node (lf 97318390243469) (lf 7822230220953321111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 8265060184905422045248) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023639) (lf 7010483400919983849484) (lf 2023639) (lf 2023639))) (node (node (lf 1677910025) (lf 123154362794056) (lf 8560262142076933308496) (lf 1677910025)) (node (lf 3557072917) (lf 8855247895680004816936) (lf 3557072917) (lf 3557072917)) (node (lf 1108003719927611542) (lf 8265105231896812109908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440941) (lf 7305658332095684329492) (lf 3440941) (lf 3440941))) (node (node (lf 123705863954589) (lf 918820090991050776) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8633941012189639344172) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 7969660047360073564168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342687) (lf 7674728322658879438870) (lf 3342687) (lf 3342687)))) (node (node (node (lf 92368171745412) (lf 131948911722507) (lf 7674701308757696561188) (lf 92368171745412)) (node (lf 2751766537) (lf 1008918473160097816) (lf 2751766537) (lf 2751766537)) (node (lf 12175328513094859710474) (lf 8634085131775761973300) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 140203773485231) (lf 8781541966586139164680) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027071633) (lf 963869285632622644) (lf 7674728336952530599984) (lf 14027071633)) (node (lf 12819243183) (lf 864776897207730204) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 9371972915721065496640) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114710206) (lf 7305676342096147333132) (lf 17114710206) (lf 17114710206))) (node (node (lf 102814874558611) (lf 963886874261880843) (lf 102814874558611) (lf 102814874558611)) (node (lf 532533) (lf 954855485617012776) (lf 532533) (lf 532533)) (node (lf 123159866687700) (lf 1144030862041202772) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277113) (lf 7674755343157132083220) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 963862685005709336) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 9371900847131911159852) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118569510) (lf 6272586614173472079880) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359083) (lf 8560262110191096102934) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p31597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6e40587da8eff202c3bf473d90161cf23cdc8290f351afe41086be8e03206c35f40138e02004a0eac0e300b20752940c0ef008a47ba916c0652459472636f91c8a363024c8d851ab812646aa8d6c093235945ee033917a8157023c05540a9811e02a2248c09509210986032826084bb019412e425b80ca096a12fc06504bd0b1604982c4857b024c15e42bf81260afa160c093058145ce04991728587024c1614635812618d2221c0670885052e031814a82a3018c0a8408180c20202053c08f014d029604780a4829f018c0a7414d80c605320c4c091031111160338444888f019c2234441880211028c5c0fb231549fe0259192a2d301948b45277834249da3aac755056149f60b781d683ab0754036527b8382479603191e4a4f3173c019476190321d8293bc0f1011e029c32b80a4a3ff018c0e0814a8eaf47fc3ab52758092464a939c5b503dd49c62da85008893019c224526f81fe13fa728c26d04e639427d9c37306ea3eca3dcc78d0f714636024918ca4db070406b526b83fa091a903c455240d45d60499174a4d3012c8be52678c1220b2391c04922f902e639180b895df040426680d68e3b0ecc577407d853e01f2041c04b053e020a12cc0590172016438e88270e16096403652658d2613aa931c0f5035509661318258978319745e052618f461c2a92fc5f924bb20743fa525b89de163c275524787ee491a92cc10124a9495e3d287b390521eca92ac09305f6035a929c05901721c74413870b00e20014415525181fa07b22d3c6ef0b4d1cb605c872d02912ef65dc8bbd0cd22f02927c06505fa035a926c65d1a75492e25b805907ee115c21d472181721c8438780708e4f1c9c05c524980b205640a452478c4e1202922c2c90635490e38e80b8a3b302e438e88270eca0f84190482ba3b2095240ec82b103a1afa920c05904d200ec036523f8e1e1da291ec3df064148ee2d784ee8f17202c3c552398d660cfa8f5c2c706751c1600980b923d61c123acc7dd0eb148de06a85008f3b208c3ce47ad8f1a1eb238fc71f0171075690b81d4a46b02fc19d52338e1e1c62157c08b055d48c6418878390561e0a917c1c706120f4a38dc7590fba1c6a901c08f01e60b7c901522d85fa0962915c0bf019601e2392c7250171466e3e987e5106d1f1e41587c68eab1d548cd831aa453079c1f652278da6166437a5225838e0f5a911c04501de4642910c34d076e0e528e8c0f123a11ca639488290e19487e024807ea43b133c06b521b808e01fa90cc8270ea9468e02491a28e9b208c3a652178e761c3e411870e8f0320bc3c0521581fe16d40f8521381a60f5a908c75723fe0c7238bc8290e2d483e8ea831ca41b45c43f3520b8bb6478635f91e10fcd480e02780a4a3ef022c02e81fb24060ac43a58ad590521d5a3a8c1e707dd1d2602e92028e0f2b54573821d16711c0e3a487510e061c1c38587ab23ed482639080b8a3ef47dc0385207817210ec39087a790461e9a902c7510fba1eaa901c1fb04a933261568cc895770fdc2a3843e956f1a4c5598abb0cd22ada900c0472325462e024918aa3ff20a43b34079808e01e28fec04701ee020a8fdc0950996035a8fcca090cbe282a396c72d10461c823b6c7070ed947de003843aa3a3023c0d091d08e57209c39551f580b600ec071815923a701b405c91d30e1547ce1f0831aa3e3209c3a451ef80c201e2398c8290e6147b607883ee8f47209c3d151eb90521c7a8f4c73703ad479e05c91d30e6d4796085814aa3c71ce44148728a3c320bc40d424d812609328efc7070ea147760f385baa3b720c4400c82b100147663a880b90e0e1c92126c30505810916122801b0499475e18d91d581721d948e9c8270e39474602680a4a39f02fc8e6c0c107ad472e032830903fa0962281c5030de501fe030807e902f20d434c87098e12205a8c0c04b23010f4611c8364879f0f4406883cea39315e437351c7840e082436651bfa37e30123b9c82b0ee547161018032981f0c6460751c18a1615e48e051c38daa1bd28e0c1370a651dee417877aa37f16345fb481f903e1afa8dec6dd0df546ee035856d1be91f2e41787caa3730e8c1d28355057d46de8d986cc8eeb20943ba51b586720cac06b51b3805a00bc2e9409f813e07940d351b1841a0c1c15f51af83c6027c0d351ad860a0af28d5c303057d46a620b80130f32209c380482d8de2140e34b882d105e204227dc4fb0186140a8d3c019005e10a2100c20103fe0e9a8d2c3a3074e024c0ff8305057d468e030829d00fd46868d08e8308aa39e28d0d1971d0e116473b519f863a46763a4919b904e1d928ccc0c301a607b28cbc46b08a639f2397c80b0e5d46561a783648407080410186cc8883019c268844080f7018407f807a89db12dc276519381ee4646030807a8fab209c3ea41f3821604f20f7c1f3017e07ba8c7c6dd0dcd463603080f9053201f28c5c061053a01f28c4c0fd0681461e3d188270f79157618086888ab315743618558a30b13348c1c06707f2110a8c0c06101f601f28bfc061099a110a8bec06101f601ea8bdc4cd088145e628a85170d960d948bbc241046200ca31ac63522eb0c1c1605173840a0af23f4c82b0fd145c6417882ca2df143c2888032a2db0c5c34f516b869a0eb41c95169840a0c0c13051678ad213748b2c43508e5) (ReplayFast.packedGroup 6 0x1ffc996535391d2241c02a808d010e26dc215821d00620fec1258589033e3bb29a8c08d010e1954328864b136e27144e084df264f4bfc993849ea69f087409b89068863195c213c427003a10c29a6c0f501514d2e4b2933f26934d144c25347899649ba9a2c59312ee193c32493050ca627144e08803136e17143f5860f082617629a1c6df0dcd4d0636186e6a67f1434299533d930a164c4bb533b869e0e9a99cc50d0a6d4cde1d88396a66b021c0459316a65b1e544e4808d01161934323932d13894cce1a78366a663142c299532f8ffe1d72996c9c10c5b197c316532b83ce0faa994c4890b054c9e3ff87baa63f060c2c2531b866e0fba97cc30507a53b763cd87be8b9b17342e580329d6b14342c149998d86160a492d3230b751e563ca93031356249436186f90cee19e433d86fd10760214044808d010e022c28c85130a3611244cc931b0b0e124427a85bb03864be476e8ed70a8e053475a531b8a361b0c37c86790cf61bf42c081c7264a035c0c484f9073e16ec97c8f00924b1e5498189ab1076021498f889f0b0a24940be93250dfd24961d5931f113e022404585850306249498d8396a64b19ec33c80d726464c8627c85baa63f4c7c2ca8984a63f1e549908795260626ac98f86f90cf219ec41d808526461a8c2dd532383ca077c06b531f8d8a1e5498f9321913e193c2cb8976a63f021c045864d0ca24c044db88e9100e1d8c16a8211043a241c98ec13706d14c6e3ca8787100a4c023cac7950c9225dc2c989850a1a160c36e86330df14c5e18b82d2a61b1d843c3479593824c5c4bb86dd1382271498189ab011a022c37e86f90756196c186862d0d0a201c26787950f1216ec98681cb128a0f8c18b93198cae23a298bc0890116164c2cb8985113e14342c28183124a4c5c1a68398a62f02340458787100a18b432d93158dba1be2989c76305a94c463198684a61f0ccc1f7530d8112022c1d5839707862492985c34f07414c261a58398a60f07fc15f53058c92194c4e089b725ff023404592fea6070234043808b0b1e16442c68977113e261432b86490ca623a44e089b70b8a18bc403876305aa084410e890725cb04dc1b550ab865a0fa27d9d2e51f660ddc8555301811a022c3268645136e270497fc5c50c5d4896182839f24494bf602e87ab0f4e477c904800b04a94bee04684c30fc94be604780f101ad497692e85faa5ef014405352f58e2e1e9278ac0e701b6039478a52f387ee1174978c43b25df498403852ed807a0394144846900e14416930806ea2034404882846721f94406228845b22014bae79d85f71e594ba618086ab25cf133c34252e59f663f3a8ffc11323fd4b8e0e2811303114b8634785ef0cdd48e614d9238a5bf0cec1a086a905494b7608c834f0311020e07c8082a5b7144c2c152d9821a06fc0cd8188a5af0914123835106cd1c6e17981fb0e35046e0c4811b0b05484616481f924214b5619f80d509fd49e60e181f0a2bb14ec2d251478ba249e28a2d147097613148a25147a2ba12e48a352d38ba61b32968c0b90fb61682967c40508061b32966c4cd08854a261719288a59719e437c52c989aa110a0bbc6e10df9041e0838176a58f19f437c52c5803247ba961c01723214b0618086a9067d49b6031926ca57f170c2ef52bd81aa13f295dc6b30a014ae60e181eaa56f0f0406b52b5827a05140878364a56703e48c852b187e610e2957c53b02994ab6085814ca55748f421652a9a3fe4a9e00c919083ab00dc0c781d4a54b0954008843aa5470fe42244177832205da950d21703ad491e1669246a53f0d2c1c9529d8d1a188a94dc65308594a66018842aa52f080c123519f85da17c4348919f04a947a63f291e88d7f1e2435f5295861a1a22949c02d04954a46096822b00654a2e94583cca51f080c125528d8e1e01c2945c30d0df14a2625780a8a50f07248f25285861a4a0e26a80d6a4230bac90882b0a4ef00b408a8367049549262f4842c895b03d425680a8a48f00fc0fc871b81361c6c158475581160b240fc8754a48701248f7523d87fe0ff4366523b83721f92902c3cd079e0c348fbc6e10df147d607f84fca34301248c85197809a49da577c77d0e752aee131807e905f481421d425980ca09623aac2eb0ea920ae02e882a9053011c8c8470380be1c0a413c1b123e9209625d923a90470bbc91e4821811a491a2d3c4c90b4d207e2608aba903718048d0407d80ce01f240cc06715dd203e0d89248901b0bcc8fb480b88da465a038c05900e101b602c806c80e70164039406f80b201ba03ac05900e90ac604582b082ef02240bb443b80be10ea04dc087013511f6046847c8873017c21c443f80be10fa21ec05f0879095602e82548293016c0a4447b811a11ea23fc08d08fd0276043809c8567022c1594481811a120203cc06300f12026412881e8fef20943fb47cf904a1f3a3f5c8250fd51fee41187fa8efb208c3be474390461d0a3f2c8272485004e41380128f63209c4044797904e1ec23cac7970f291e263cb87888ef31e5c3bc47638f2e1d8a3f1c7e50fc51f4e3f287d28f931f943e447af8fca1eba402c81910091fe640c87f88fdb20643f64701905e1c023ffc82f0ffd1fce41787f28f1b1e3440747df8f1a1f7a3e2c78d0f891e863c687a08fbb1f7440647fd8fba1ff23a2c7dd0e89)) (q (ReplayFast.packedGroup 6 0x20f48b093a1819e02f4280864f09f9458603180611fee057c742483d907a15e4a06483d90ee20f49d0806700ca01848b08621280a431471d90bf0d664284142940aa80b20f49d0887722c21884a0286b3282a5024420540580ce0184742914d04e6502a8b0c0cf019a02f403380650a021a24862914d0bee4582857c06500c65012428c06700ca018c7f68377217d20f69d080cd019621b4441941f0dca1b0c362885107ae164498f883c90a3032c05e806500c642bc1db885107460fac0c181eca83f4e8444180cd01960194031885507aa0ecc857541d802a008c32986570495506e128887691370b5c19d488b9116226a9d0c6dd27421b92a0cd0bb06ee3fa2a0bc877282b217421a886aa82721040a388b8914f229c42083811095229e1c18389114d50466f983771c6d503e0318061281e37cc0ad8e10a81f05b40af8f92a81b21b42c68866a81722e421a88b0a813019c030826d04e6393aa03c9590b1a257a9d0c06500c61be49d09405a18a0ddc7fb53a1819e02f49d046198f561ff430c5403853e0202982c2932609500600d825aa7ff1c443d484570872001c03753fd85da20aa9fdc70304a94fe62aa814ca7ef07dc9fac2f904a94fce2988140a51b4a343e053f1809601fa3dac4b7092a11ec20b879d8f3a1ed29f7c0d3018607c29f6c303040a0b648d58645067d4fae1ed828706414fa602d81bb0e494f9e078819d01494f9628a93e388121b329f0c0bd01760fec02a8032a7bf015421553dd890a4b6a9ebc1e927ad4f6e269863d081212429ecc17507294f5e27b85ba91f323e49ea89e7024e2c8a9eac12302522a3247cca3515ca0494632489b907a219c094884a911723e44458127113523e6092812311f14f4e03293d184b600a406b53cf8a1e10aa9e6c413279717142ec53c98a26160c7da855ea78f070c9a553c58c52476c37853c3834e069402680a8a633171498c8628a7830d4c0988368a77f19742e48628a77b014405553bb87d20c4434c53b98c461b929dbc7eb10294ed630086e4a76708cc17353b18c4e4292833c37520cd4ebe1bb90b2a75b0254047802b002e4a6c25953ab8192031c04a80930d821b749c853a9a16e0ddc7ef50699f4a0ddc83453a789be1a5a9d2d3a51d8a125475f53a5892e126c7ef41d5835e0752857cfd506ee42ba9d1c1471f2e05b46fb53a18d4e1402764cec906ee3bda9cfc0c901760254047802b002e194c21684b30d5a14029cec33f07dd162e04a80910d86162a9cdc57f0dcd4e660af8e6ca72f15ec9a15395a2e21bca9c9c3b713554e4632186450d111fb632d83ab0df51dde3f68776a717023c048938aa0eb15dc9984f0d859a0b247864eeb9dd60b2c83a538f8b8a176a9c6c0950122161a9c5c1e7034d4e262e282ad0c554e1e04a80910a1a16229c2c03700d94bce4028786a01712fc9794ed3a0163b4a9c0c027018a052a805d3811eae064476f4ed39da6402a9c1d18d07dd4096812904f031e3c7a7a7c08f0122069a769cf4f032a3b4a9c0c18d031e3a8a9bfc303040a096a5ccc2fd03fa0a3412d420d97322e3c2088b7e8417082c10686cca6fb07f4148825a802701740fb80128e5b130c1fb85f7087d0426084872ca6f7023426087e4a6f30bdc0de9208a6ef09a40fb8222a6eb1b44379537381fa4dc60e180d6a6df1354223536d8d664dae26684fea6d30bec16b81ff05794d960e182ff07ca0f3272bd3651cae09cc851536781ee490a9b2c28704da0a1471e53638a264c7a9b0c5c50bbd4d7e02b92aaa6bb125c24a8ea4a20b441421c535b89aa1be29acc0ff01e23aaa7f8cfef1fe217c47d853578972115c977843ca6ab189c908535388da118c7f04ec18bee3b02919c0530281026e919809aa69f189c338534b81260c1406b472988ce148c394806ea68b04140848e968e531ca4095472d80b61cb23abc2eb06361d5c157534185d607e416482b0a66b131c2f7843aa65b0354061930584b64c0e00d91eea6031a4c190520b838a044c0a64fb589a24d024e4c1c7073e0c141e649c5873e46b24e0c62b07560aac1d049b785c60d1607980a8867b0d14060833c93570ab432f90e0930b13fc2dd497785fe0f5a4b2c3751f6925162e185da920f17ec474c7f30fcd23162e1920a913f144c2c24145821a062209fc145003204fa3cac65f0de5127e3ca889f0b2a164424f47bb860a0f523cad301138a1e544e4808701161eec4db8655265a191c4748807100a27043b188350cbe0b4c3ca89c906220c5c18a8945118a187c1f486e507561b3c37947bb8f76195c4bb93030b26127e4d589850afa127a3ddc8e912ca047c99a930512ee4c0c2c989ab130a15f428681370a62241c20687baa66b4c044e280870116201c3b182d3266a4c0c18889450ea226aa980c965010e022c328864d2602193c47489b7100e25dc3b1859305aa4d3c4c2496592ca4c0c4d54965a69226149a28964a69315f499f53418802110a24fc965093e4d2499ed3410a614c662ec883b8fd6200a24fc49f2632127c9a5896526920154206811f10760214211841d136e1eec483813100660d4499e808701160b549a8c21106c94cf63ae87ff26091eee043808b043a0b543af87750fd60d8435e85de893f10349a58965011a021c4bb933d0a5a165c44f813726a24d4c9aa87bb093e137c32689c4a6ab) (ReplayFast.packedGroup 6 0x23de47b8087011625ec46f8645043a25e416a932f25fd23de328865712f523c62be86e68ebf23d4a3189110ebe023404388fb11ee137c48188f1062e235432a864b120a2434208932692071d7c18888fb11ee165c44694650ea2240a47dd465120623d4a3189110ca61924482890d0c1e4bfc2e288030fd617649e6840d11f6519e2be933ca8cb23d4a31891109c6163c47b86530c922414486860f25fe200440986970cba127aa31d4630c9a241447a8605093d518e322890d0c9a241497f88030fd61714327946711ed1d7e043808b0ebe244432886450c9a2354486890525fe201c3b182d28ebf127ca32875f121a023432e9463277d51963af890d010e022ca3489050caa2354169808d0eba1ffca3254698c06127a3afc64b11aa021c04582d30ebe1fac32488f70c8e241424f85c30c06519e2ec841111e951969df849ea8c720044098698a8c3181c10c8944a8bf0bf412f545d83fa0972a2dc34f07454fee26983070c821a126e5c00527f505ae0b58dcaa8b3115ca1a524da5ea493469b52f58cc6197c699481ba5ea206aa0fc3a705ae4692405d2f51d0e202c74652f5a83e4bd2a2bc41508262df204dc037013551569db8698a8a70a6c16b85e928a307fc123544f8a1a16128d5c3a707ad41de10291aa8137036c04d806ca0d741ac1379076a89b03dc040544b82da038c0365449808611842eb8418a88f03f4a22c33b0ca20d0aa21c1c907a91a0e0fe82608d031a0406a8682920f170c4a28663120d3d2e36086c7052a471c9164ddf9bbe057c7a5544180964642a01c0f928054fd62fb93f4a87f033c066864f1d1550c6031943108a2115c7ef543d88963a128b0c0cf004a00542539161085550ee0dd94398a8e0522a1bc4130aca44baa1ad43508c611a48a75435a25a11bc899507784d241daa19ce0d1c22112c707543180c601846f7942f889637ca95dc45525754a860ac92a100d950b6156916aa857198c2fc54298cc60ecc9ba54278d961b142af542588b211947345423a84644bc2389132a847119c2349152a843114422e845b227d507e22d845708ba457aa0dc1fb10551d261798748a007033c05e84ab200613faa0ace7d089a39caa04c6dd0dd1501e2978fb69d033a0424d8dc4a5eb4bd4236846f22a54bd68a58471229d4bc63d487a70e5e48240048148a577113c73652498b8617628b1c03723a542be01280152491403e857900f03223b8a857c195031a3b5a801c025002a193c326842a9b9f0fdc23d4109836e04226e6d0031b9e36b40c78dcca007400c6d981911bf9400e0ca818d1b61270e10e85e09373193c32284909313009400a842d00ce019403189891372270c4ce8413086a3f8e7ed83772169230e1c28840800b004400292f090a31b74372483d90a220f442e886d1186137432788629f5f055c6f84dd180ce374471dc45708c63db26e8c06700c2259e6ed844b1bb1254e031806128112146428883d00ce018c7d78dd112a6115c231816702be3d1c2978fda92a737444288faf0af238ec41e895d028e257c06780cd019602f4031816702da400c1c1862111e6258c4b584e112a6192434289670cba3e6c7a68df7826e07b26e8c8511f5e20f406580bd00ce019403180611bee38cc6f3815702b63744702852f03da38c409b844b1ff937de4288faf0af23f8c6fb895c9fc721447d785791c7620f47f184e3215e37de0a38df6a15f267431090ae9bef018c0308df69fc7019c03180611322051c6f8843513513ebe7d78fe300c601841bb8df69fc720f47f19406a19316344ac4fe388c63edc7f150c58c3e229a7f1c15f00c63f8a7dbc025002a10b432984289f5f38ec41e806500c63edc29d90c52192057c84c8faea19300f423180e700ce0194031815f07123ec403884b907e61c2c3d18438a18b0194030806700c6008400a8e331bce12e40ab815b1ba2381409e81a1031636dc07090991c62112c1f98041093a10e497a809ca133009400a90058bca10b2801c38911613ede2bf88509c7738ec41e80611f6e115c22a8e909f6f019c03180611cf6057c7f64e3b80ce01940318e3b12c63edc7f685f320053ff61c188f2849319541244e3b828e25744c0c6df0dc9230e43684e310f92146428806500c63ff41bb90c890a3019c03188c310a222ec2ac88b90ad222c2428c83d0dce018c0338559019e033436e86eb0c421a244288e3b200a11b44b589630cc625b2428c95d08a62142461c83d00ce019403185591302431485f88c31f6d260603180670ab201841398e7b1c76114c4ae455b93021b7c2ad506ba0d609ec84c450b8dbe142a862c06700ca0184229846d1c652606862855b0a162602862c86d0ab62174285856f10cd156e2ad90c5132215d44ae50c58ad615b44af455b90da21742b4886a8a17019c031850b0ab526064c085730ae2257a4c0c9810aea2562857c8b904a2265a850d41b10813a2e32486849c77019c03180611d1637dc2a18e7a907b01940318061107a37dc1bb8e3aa00b019c031916322b2150c80248c38a86257241ec83d00c6019c2ac80cf017a1bac85088c30c42140485748c3917222c4461843510a1428606780bd00ca09cc14290c525764282a06c1631bc9502679f940902ca502e0ad8dcaa813018c79f8061280b37940ab8dce9e7f05b40b3815f1e7d45863238490907b))) (q (q (ReplayFast.packedGroup 6 0x56162e2862aa927524c32e8c90aa5f060c98f86cb0fd6006c8d2851b0a1a4654a974d198b1a3462ac1c21d13860b54ac0c7630fe155fe0c1834f28b61eec0e185870952069aabec21913e555ee1c58aacaaf303dc0d5539b8dba4e6aabbc5c90db21974abac2510bf555ce1c48a28aae312142c3528380ce4a0a8dcc183237155be3028944aabb1fbc3d78476aa935524428555984224652aa4c6210cb1551e00d802d2a8d318e0d281a7009a050258ac903162a060caa495592aba318aaaccb15120655b4329954c9a2b556468a856b14d555262c6956d162a194caa4555baab6348c2b38a6eaadb060caae47938e121e4aab5c0d309f955a608b814eaacf0c645ea55658a2a52eaab1c2390bd9558618a8698aabf204434b555d869e46948ca555b8aca15cc54a55598ad215d454455578dca1bac36f857e962b0d6c58a55558b32526aaa3c1412a8d1eee1d387bb0745554e18b8698aaa31fcc4084b1592062c526abcd710b26355a6aac5931aa9553e32e8d9aaa9b16342c78c50aa97318caa4c59318a946e61e191b8962b060c58a8586aa3307fca8c5547834a06a407880a88853006c0188428aa8b341c2c78d16aa870d541d0552f828254baaa0c091003e0e92a9fc357074154f604880290fd554ee27084e3187d54e62699314aa6f172432e862aaa6b163c62d55338b1e3172a98c34f026e0d9aa97d51b074654b60e181a4aa5726dc1f743a587460e940498356aa53024404983a4aa4f02ec06281f11e9d54960bf87ea86af0d541ab8032aa47024404781a8aa430e0c1c089f6a3730e941d180930d8a46e2a8fc3c307d55476271916caa3706940d480f103e1546617d82bea3c70dfc1c18a5ca3730f0c8dc83a5060e1bea095c12b23c6075aa8bc3c30df954561fd84909383172433489c126e90fb60f183ecaa27198c41655118a0a14c2a87c4d508912c9ea87858d0b222c9aa87cd6d0b2a2cca58ad3270ca62c52a86c61f10a13e9684285471f49542e21a93feaa13138c36886630c121664416514d89a61be289cc14b0abd3a1689c914d08a23a12a83c3b3244d54161bf8cf88d7b1af41b05503809a03cc05247eb874e0e8c18282be88b311ac232845922591dd63ba87eb06c253fc2ef55018a1a14c499f93df87f64f7aa7fc40d023e14da58cd4ff0b1e164458c54ff9a9e165c59754fda9fa355c2cb8b36a9fb163c2c88b1ea9f70dcc40187f70bf553e628694f780ae014c29b51db8cd21d0c8ed9374a9eb10542098d0ea9e719a436886f0a9e3049451e4ec981323b22a77c5471d5d4c1607c9304a8e316545745469a64e51c42699468a9db1ff43d54c578b26315a1e5c5990de106160c283cb29d7161436186fca9d3187442854e786921b6438054e58b9219a497a54e3866e0fa2a70c59118c5537e2c88d70a9bb1b7c37454db81fa0ceca6cc0d103d5535e09389dc95c7163457154d589ea16eaa69d1b507dd53463108850a99f165c6a154cd8b262c629dac7eb276a176aa65c04f015551de36286e4a7c7101c9f14b218c421b923a1c5c90cd218a2111c74304452c5658a946d28ee2c82a35c34906c12c860c1814103512c5e3618584962b00b4017946a8eef1ddc58b8b150b1e2c8258bc5910b2e35023bbc5930b1a165458b45d38eee0d82204c4090ba5532626c85b6a98f146c0c38584a98b132c24854c387560fa2a60c40109a21242a5fc60f0c5d52f6250933ca9771b8436654b9899616daa5bc0d307a927ae0e889eaa96b200c3f593caa9674b642dc54b1860a52be0e383d2a95b00bc00e8140a957145401954a98ffe2042a53c6d507661bcaa52c57b0dbe155aa51c7c90fdd528607f8500a93f2004a4ec8130d2d526e36886630de152666c086631af534d632f86691a69525e32f86691b3146ee0a391baa92b197c3348d7c8ae304a409389ee8ac715c42b154938cbe19a4647481b8dba4b2a317c5c50c5e4f32405c81b101520ee06881f08c5f20ec31754918cba35fa97ac4350bf134e697a8d38a91f201441a86f2a91b198c9ba548b837e035aa44ca5b086a2982a43c60f2799521610283030589520e36e86fc8ac715bc2b18a6ca46348c43795481991e19a464b542b860e1a1a950c0e325414a4611b9290a4ef042c93b49078c06241a9ffc6d128554fae07393fe9e1b0bbc9f547b587ea1ed2775cf0d1dd54c060769300a6f301749bc527d81c649f29abc0e726ad47ce07491f2a5c3131c970519f84e2467aa2cc0fb1051508e26c9458a60b0bf498252bb88ba4aeaa10d42128454dde01d9376a6db04049b6537385fe4dca91cc101247120960758824904703a44114821897e20822d3c1bd0b4d207e02f881ea8a7015ca29547f83820532a3ec60312894a261858260a3870ecc8e151b181ea4a2203ec0f900f9142e2bc850a8c7f18fc8d85173860645caa3dc63b09520b74a3b547980ae10aa875c0870116228444488fb113923de326864f0d1a23dc4ba50e5a1d643942288e4aa8ef4c4ca3680a8a8eb0804027824aa8e7124428683fb0a6d51c62488031080e4c7c161546f885614c2a36c01b003a51ae15f80d5092151a637c86ff0d860e7c2c254658bee372a47dd2ff043a23eaa31c1830b0d4c9e0c185850d960e9a984c08901164c22989c0c101860afc0188490920b087416a49038306513a47dd313100d) (ReplayFast.packedGroup 6 0x204c9dd563589be1044b19c697276e17627e2cfc5059a3b2ab18c3370c424c6ca7182a92c5f070cb16c0f703d958aeb138794920f241c1b9920cac531fe441a56278756583ab12c3732919475e2478582877306f41dc91d6a41b5234906947cac4745a415151d781da12ec8eb549fa93e18a2b10c0572b9956aead58381070a30f2b0fc1bf03115876327961b8cae0cf2932c0ed24c91c8602c8720ac33471c12e5449892a5122b0bc0f70b7d5826049830301ad50ae25f83f708711ca601c872892bf1904a1549139276244c45380cf019a21448c786210df215fc342850d12bd51fe1c1837f10a923f647e838310d5244e489886b12260e0c47e4913a8fe0dbc41e85990706244aa3fc36f120220f29ecc6c3263d42a61b7883d0dba1b7c4a7859912693fc61a693d89f5b131c0fb880e9367194458a493b8dbe0dbc49d88fd107a1b742cc8912935f0dd485449a988a244ea4d2c95d0b3225b24c8c06700ca018c7ec8fad0bee3f324afc6330b0524ee36f836f0dba20f41c189019106166443548bb91d217f2436d2d9162d0dbe033806312be0dbc43689910dbe1516289855e86df0dbc033806500c601846f38fb108ba15147dc486d86de20f4033806500c2151ca3f8e3286df0ddc43696091176033c05e806700c601841b7862112be14042a28fe91be2118c0b3846d1fb63d1ca038fea8a8b582445d8621019e02f4280895f1352187c0128015286210d4216850b13210dbe41e96091176033c066806700ca018c030838312020a9c1528851042208e44d989a50daa0e1c1b7893b0dca0cdc36f89a9135e1a244c885c328fa3fc42a291e0ac2b104c7d2561386ee151c85a56118c8e188ab07c31107d158261c4886ca8ff057c43649078da2241a9f5c2f126014bc636f9608a5bf042ca3f461985021862882c30125bd3c3602d92f0905f0bbc392876d1e19203e2fb882f27e9003e0ac93eb08ae1cbc407800f00064412084c0890211583636e960b8df20c34a4156098af61ba2b03c23306c9581626784cb13321be2b01c35306cd580607f921cabff07a4afa43e3862e0f8aafec233232957ee2428582abf3046c2c355f78dfa57d61e383c501ad1a1e06880d30d0d57ce04880950b115706a108e6f2b823a32aa0c0c5018e0f54aa040ef81de02a2af8c1e72635412682490f707c2413aaf7c2cd01354f162e493c4abdb079c0d55545aa8a16342c98d08abd7078c1f755e9838e069a41dc0c11075579e0d581a7021a48caaf2c055028105fe019817f0749578e28a840a96f709045bd55e18b1e2802aefc19b2bbb516c0e187baab7b06ac0d3812d2b790b4615682d0abb710842878536abb3060c0d355bd812200ca918c1c32b7a07c2867c09101260e9a838d5b50d693bae77590cf1df60b3c8384d57a462355aae6c0952b992e862c68ba097b32f5c2c68bd8ab530604ad455d785f60b0219dc0d50675575617d82bcaba70ab41c9556b817e55aa91ac0d124690cee061833aaba307fc1614ddf9bbe059c0ab8df4ab9f0714089814aab9b0fec01955cb81aa0af28a2c4c12289572618282c48563189c15855c7826e571629b86cb06cd05e6186868a823b05e40d281c10239570e2a38108a2072dbc2c68b72a1ff394c87f8451220557062278e78ab7705f42c24b7ba2ee56dcadd4b6b96d60eb45bd50dba1ee420416490daab7f045c36655bd818202fc1e955bb825a0d9aadcc12d006556de1a88353006512b602884acab6b0304061868aab6737e42a38e7c96c70ecc1db8b62ab630c2c12d52318b1a163c6a5412fa2de00cc0978532872f0ec49188396a2cb137c8b2504987b60f748244d15875a294a2b1c5631a2956be1db8c9aab5b2d3c72bce5705160a1c13a8e2c969f54845a7838713e5043e08781110d9956ae5b0837f16f556a628d8584a56f0efc95b4d27ab52349c2b98565153956a66b38a930ada3482670cce12b5215cc2b28a5a99c33384667856d14b156a652a856719a1349e693856714f1569e98f94632b4b146424855a38cbe20b2ad0c4af034d567e41887e9279556761bf8c60ab37141440e559983061eeaacbcfdf1bde115c7ed557f99a2051c52a409f9206027aab8c0c1017e0f52aa3c6c50dcd54f61fc8444a93b0a9c8d082a2a92f0bfc1ea5469ab220d92992c51527ca102a04fd325013d4bd632e92f4a64b1b2c98f51af99da0dfc6364c638fd2527204fc09f030646943f583652a8d027e04f8c628de31b4c2a486f098c7318c0c191ae98c7525c58a81832afe1eec0ef8c6287934c9437c418589ee13c406b409f962a54f40c183a30fd60614a3183c9004651a404f957101ad33962c68ce4a6c308742e99360ab2b060c1d15511881a5442ac9c41d0a6d466e02b842b0062091a2a4d19b0a9156461158237006546d6a5a95848cf7130c23d4525869214921f6c67b236a0fb406b558d882a104c688554f87062a7a9cad395102154be2bc86e88a4b171428387010fce1dc49b0852506c154961c18aa6a92f00b4a9251afa35e54f41d187eb07820efc011958d01ad4d2ea4b954f1b412c56ab6952f162a060c98f86cb0a1a1fac9a5864f2a8d4d2e0c187eb00460e9c1d183c12695563e2c68d82a69719648d7934b2b1b1214a31558b8b1a31b2ac4c7af0fdd4cc62bc9330ab0f48349c7548fa91e5612a90c37f2a41)) (q (ReplayFast.packedGroup 6 0x3acc74e864127f6194483b471f8592099418e431f8c4e0bac045934105921d6c56a878d0ece1c7c9a783b5063d59962f78ea52d8a113c99a94eda9da185aa0dc28b00e54b86045941aa4d7001c75891ad234636b28d6c0ed05f209bc22b946490571284b32400b81d206d4005466f89423a92005c6910be209c4176882b011602240058e9f1d2e467c12a839f060a0b1c3a982c10f1a1894337482b85da01744158725241e07d40fd87dd058e3a7c33789c5235a18941cd87eaa4cb06f47575253811a12dc92947fb86ee3a52008c14b1d29001e14385ef08aa1a4c07684b9000e10ec3d38010800f1a4c07684550972001c008c7c124c9001e1f98ea50022001c34982f101da5b8c18e82c70bde115425c870f0e9a1fec03882550c2e36b474e85d5009649ac74d82c91d3e41dc31292e10f621ef4932526b851e49aab71c5ef08aa0bc434980ed09721da43b2876f0f4e1ec43e2843d0ce613bc2cc8eaeadbf3a84349826301da115cb6e8eb12dbe5b863d58713266a001c03856df8bde186e3fe861aadbb0bc4076826308ae519474e869309720a4474d803b00e21c543e29265a4ca163c27756db85e21a4c13180ed052e0a7474e8e9b0bee3eb49fb844b0e9a3a943b4927f2db30c841f08e98adaf17dc1f984c7087d503632793c29f433e847378457226d3e8622584511d0533fe221803104c133ee029813c999733ec642838b1551328e65183ad1995331e67f83ad198d32861d983b719413e561d98ca29a2b34545334ebdadae097a709cebd1c26057c7ca4ebd82e6503275bceb7059a0b2475e4eb79d6e0b2c7d056d78d060aa27c7c57115252b367c796d715a2049c56656d7824604945e24f8f942e27540948a0c9eff05b40af8f8e89375b5c7bf849b1d555b5e24e84951d514a36073928d09d55b5600e84428f7f125427586270f7e1ecc23e44eb892a13aab69c04b23dd209e2648826a69f0bd49a7506fada641bc1458e16ada709fc1408e3cada30e9c0e383a0a9e327a4592812715cd15c62b894f115d9502eb68940a958b16342c88ac4ada35b440e981cf157d5b465b981cd158d502e50089f703a2274a677d38d01ad046608c8188997732ec1d68cec997b32f41d68ceea80b2f842ca8ace9e7f3cfca059404ad9f115c2258e72ad9b44841ba8ff8ad9711848a556c9803600c421656c78b2a165c6a25541826e548a3abc0ed0ead007e9c3801f011e00ac0138017005204f4ade8140a86b00ac00b9540a01f180422e94349ea717cc73f4e19a01e3d4a6dace192d8e36d41648dbaad8f0b2c1668e1a8b1718042c586e4a58702ec96156c59d36175c75253918192031c04a809327215b0e71586271c7d5b06297842ca40f017c0709206a677024c048933a9c3336e470c82cf1c8110be0158017270e10ba57ac15b1c1d0d66018802f06b12bceb608af50b1a2bcab60c5910b2a32cab5fc5190b052bee671859115f55af62c8858d164558d63079634ace346549998053056d076eb3881daad77163451956b98b5e06d40ec56b7a44606aab5acc2f0b1a30cab59c59513ad5ac651796af8b2628b2930d26128555ab625280f5099613fab55c1e70b7147868f085d8ad53098415056a782965a960168260ad4728c44f181291511475607691d4ad430d2c1ccc2ad0731561eac38794856f0adc15d8246aaeb1b64aba5251837e4942b4fc3c329055a7610c938ead370eac1c952f59c46116c846529980364a6291fc35106c93e5e2118530836f182497a41af836e06bc0dc8f968f3b01643ce50a585ea0bcc17590a48f3b016c02f8df08a9306dc0d78de4883359bc13d923e82571b4c2a486f4820b04140d8812a81df0fd423e879d0831011602280eead33013c9a6569780aa14c2b4ac3b7069a0e4ab49c10d02221612416c6030cc61b44416569181260c1cb004d058be6592a651cd05076e328ab47d1ad057e4ccc323824aad1b0c2412d5465898e5192b45c6fd0d015a2618382c4ad0f133422350a3a1460a1c140827520c9428eb43826704f2428ab43d07b04da41bab42c4110bb15a0e31086eaa01b16dc07f85b88dd315f4374418da01a06440c68ee0a01b3b540ca900c9ea73d4c75356819ea2063c7ac4f539eb6063c7a949698c4e25a2b37c03b2cdd59fe17284acacfb056c0b681711be959ee016813aacf31db418d567785960bac18d56758bd258f2b39c20b235948fe91f831aace3485c036566f84f601b2b36c4ab0d62040427f566b806e01bab34c0bf01a613fab33c117029959962659514acc711e42c1566188ae3d1ab2fc1892cb30064b2c4395869a0e52a05c16503963cfca05565d8116022476751d585e247549f5475783f20b243ab565b9d423a6c3aa8e9eacb300bc2155657806200bc1ac923cacab174c4e1565385d60c827cec3731f3926be1bb89aeaca303ec0404aff966227a40e98afeac9f28cc5188599147948ae085922b0295546ea8d81c1034959360238140a54f05440a780bf254d18662f986190875592e97e843b001b0034008882aac93592467c8a67039e2c0ab24d649166e0734553564983a607444f75647899219d2b22c10b029d590e185825eac8307240a854b9a972160ab1fc30b0d0513ae25b84eaac7b015c125563b847251dea3b8364ac7304dc99f56378cbe318c9c753bb8cc6251490687e90756) (ReplayFast.packedGroup 6 0x72c0e483e71d463a8407483e1035a034c06882591d4e017c262844f105e335434686470d091dae0b6810884b31554b434109ae1206b43b58ea1052636b40848059230a3a8c75787110e1e1cf467f8e9901c60f740ec97031e2a16a474a8eab038a3a5c04491f30d563acc12c84c9241147ce06980bf0a0133fe0e096e48ed71dac395c0e901ca052674c807b1b5904268f9872b2e1206b40e481c71d2a4d1408481491d6653bc944476b8ed60f841ed8e9903863a8a3b5d1f30e565c240d692450ed21dac387873d230a36b403d82971d323ac40ec943919fe3a9aa1cc5a900f63a6418881ad01a602fca1c8ea307ce3abc2d797131d561a34280571380be131442b882e99ff034c0688cfea48b5c24b8797131d3645a474f82eb24895c4e0fe829125123ac49518eb2ae2345a474f5439835a07240e38e95268a50e475751f3ae125c3c3858765230a36b403d8293051e3a647508e9b22d23a7c17582c923e54a8e17892a2a30b5c248c28eb1052a0a447508e9b01ca59ba8c2d7092e1e5c44750828d1d3600ec8c2571181a20394b3786831d354616036807301ce11a422e8eab1d4a4614753570f84c65c3c13180bf01010a1e1438ea0ae1f36b4068825b03fa4feab86c15f1d295c2e0b68e98ae0b132475748278a8e10f2084c2632e06070c0e38e991d2e3abc084808902b25c2c6d64109838e3a5c75780892e1636b412c8109104e5c12b85c4c9052e0a4c7588ea105e21a4407483e127d21db419041099d5e13240e38e97011206b406980d11b5a038c12c95c302123a9ab84c0d104bd5c1e16b833eae0b07f474d52a38d220c8212cc0d105ea3a7c10282608213022408482590a7600f49518ea48b370be413b84b5099a13443398eaf1d563aa423780e724a6166c277482783863a644138eaea9df14ec018950f29de3a9ab79c2eb2de63a82b5cc1c9029959965cc93fb84fe3a6a936c0fd24d9496e25c803b08de1d6c38a87c501ce4fec759868f24b54fee01d846f0eb61c2c3d184d31d523abca1585471d2a034c17e96a69e2b039c0b696b88903098c18584d9052e0a541488dad1d423c5474d803b2cca3a9c22b84b90eb61c2c38892190f2e1cf424080d326f63a64757816d036a0f842d781d889033a8418586850c4a4d0474f93fb1d520fdc24056658076136426a91832cca3a9431284630eb61c2c90c879726823a7c9fd8ea9093612dc1fa847cadef1a3c3498eb1052a3a82b32c30b09aa1a12954cea507e6599203dd6f700f63a8c07b837525515b6eb6d917eae070dd475157018a760542b7fce9d2dcf0c3417756db803a47bab00c01d23210bbe1b98ea280f703dcb0091ef2c020c240e180f700c2098c14782971d363ac42c596ff01ae3a9c03d84cf1d560bbcb6d407badce01ec75556018612070c03080170092012c74d8ea52e02098c14982971d423ac4b7f8ea707e60bbc75596011d661a44b32570180365a32b7fc06101ee070c2c5830901ae133475584d51d661a3c2688ea90c025bfc35a927f1d4a12cc9ae84611a215bfe07b830907ca0a4ca2256fda59e110ab7dc4692df3110c1fc8ea4a50b162c2f985f11d4e4a1475956f781ee3a741bb92a9a5523a52337c66f09fd0dee17e82ff1d3a0dec75155bf829a0454adf56f583f20bcc1348254ade7040475596f106ee3a7406096f31d4e3b7413056f381fa3a6407c8dad02023aac06c94ef001d5bc625d8eaeaddf056400856ed8a76151c98251ff837606e40da8e951d2e47fc74c56eba65a110ab6ec06101f2035aa76c6252cb5496617682f31d42496474f517b880245ea9fec2970c2f0ddc74e4083811a1154758844b1d4a020c75087672dba3a6407584b900be06d43f28617018651023b3c2e905d60bb474f8e9d040a0a5c12d4617adba3a642d781b507ee02342258ea508aa3ac40418ea1009603ac25c805f0eca01fc8d18263052e1d9c74d8e9d1d6607dc1f0837305da4ff41908ea3017210d434692950fb61bb42d240ed85da12e402f80ed0186134c7578ea9011a185c74c81b50b5e1f943de94ed0896510475256e987c20762a76c4b909d251049ae4617811a12e402f96dd0c2e1e9c90481bb03723a548ff8e96a6f75b7402f8ea101da09ec01d80710e161e8ca768e9d05da46b475984d31d5e3aa49bd942b037606e429d8e9524163a5aa76d6dd1d4203b413d803b00e21c4c3b6870b0f46512475984d31d5e3aa4a1585472d4e3a52a24cea104f603b417896df0d264dfc18e82c91d3d4c160a68e94a6074c0c76ec0c30062110a3fec1fd051e096a3cdc2652dae17dc3d591df27ed1866a018ea08c2f50ac29d94ef1d2a175e0e0815085df0fccb6e84b90b165b9c30c85d71d4203b434a93050be63a7418582ef0872185c2698ea909d63b74a24461781ee49b4a778e9485df175c02183f30f4a1e6ca248ea90f5a1c543d587fd2dba1d6c6d696e70c32134c750869505de185a3adc0e700e10bbe2f78eb30be63a7418580650f5a1c543d3858b0972017c07692ed0eb636b407b80d7035a070c90482ef1d454c16a76843a8c3349fc75283f32dba12e48c68e9b2d8a18649828e9cadcf49fc75283f31d66001c3478ea1231a3a6c1409664adcb0dd474a56e381da1a5427756dd88ae112c6d696dba4fe3a923b3d6db2dba36b23adc08d1d52022c74f80070be6)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbe30c8eb10d220ba4395807b1d3217c40fb8255233e1d3416487691d3e208c1828ea28e471864758858b00c21cdc75580fb02121cfc26680d706220c2c39182a28e7f1cdc75580fb0c323ac42c5806102121cfc75984cf2562035a39fcea70e6e3aac13186191d621a44391926925511c8e391873784c601ec74c87371d3a0f849748e950362056c30c8eb10d2a1cac03d8e9901da076439f876d2ca65c4239bc6191d621a54131807b1d32044c08482ed0e6e3a5407687671d4e1fec3b787c527f23ab423593588ff71cac03d96d88ecf0bb425c84550be65b8c3e087a70e9a4a9239bc2ed0e56098c30c8eb100f63a640d887371d4e12e422a8d048e6f01ec74c81b105da017430c8eb10d2a1cac13187372de2476239bc08d1f6a3aa230cd2e91d2a4ff439b8eb30c323a9c964801d00fd186603d8e9925d23a540ad87fb1d4218644fc808323463a741328e9a8c331864755844b27e23a9239bc6191d5612f43fd8ea10ece052403d8e9925d23a540d8805b02b60f8475785af248a1cfc39b876d0fca4fac045826d1d3e4dfc74e47fb81f2020230cc61925d23a5478693fd25d203ec8f7801d2dd61fea786c7670e5618044138eb325d23a5403d8e9902b63abc26481b11d4e45f42a3801b00963c3475296d71d3a0a5c12e52458e565ba28d6c07b1d321cbe0da8eae8873134c18096dc81db01ec74c85af1d5d020e040807f0182500202fcea71d3a017c74d81f701da3acc8d693f51b5a1d3403d87691d320f849f5405f85da017c0a484b5022604249358eb309a63aa4757808d07ee020c21c45ad83760042076c2ed0622134c7548eaf010602340a484b501aa04240768dad00764dec39081b51d31154675984d31d523abc04183f7011a017c0a484b5022604241028e9f05d610e68ff92090f4e5bb421c44ef9d421a5439584d509a23acc754826103fa081474d8e9f04fa4d52104ceaf097605245cc8e9b0076082426a84d11d663aa43978eb108de0a0c3478071251a1c5475287c507f213bc2d68ead088a15442a991c704c11cbe14a86f704b50826104810928361cbc922541b8212493c104c0fd1d3205b45cc8e9b007603f474c81011d560364a2f8263052a08240368eb11d661c5423796f70f8a4d664128eae8ff71fec74e52af80760bc4395946500e23a74385806524320424178934128ca3a7cb048e9ca4e30c2c9e94e8b81fe1a9c2679270904f209c26c8eb11d164d6407d8dad099e1a9c9578e9d266b0ddc74a92e9822604240a552af9d420a1474c83e101821cac9be86850c4a45a4b2d4e8b8d4e133c74592b1231e1a22745c6a7099e140427f8ea10b6a3a641f092af1d3a5b9c74552af9d421cac084806506164f4cb0482910d0a098ca76521dacda3a92413ceb1099e040497486a70f63192427f472f852a4f4a057c11302124aba001ceaf2e1a3a542c5872b1d420524755810900d20dec40c8ea708ba02bc00187b1104e01942f98e9c800711743d487ad0e5e1c54a1d800328350dee6d6872b1d420bf474e827706023acc2f882fb1d3e1d243a787db05fe3a8c1bd81130212053429d85a78b4e3aba1bdce950e560dec75047b1821203640a48eab0b161cac750921d1d66206406b8ea709961ec41fb8ea8a5470f6c95147b188ba4cd21dac10900ca582474f87130eda1c2c3d880590b16035c927830b06123a847598ea30e560a2434884c325f64a8c1da934ea9df040490e52fd86120982006d2fd001a10fa089c1131d2a53bc30b566585fa0982a77c1131d2a5a941849702a8731334755534581aa0982958c30b2dfd0bbe17f82ee8e471c8c7554117807a5be2089c113022e1612936c10904e209dc75096dd1b59496619a92b08107115c0418dac8fab0be47598109099e496237bc6f70062110c26892da8def00c4222459b8be20be413b82550ea61f143c6859a8b4b12f426384c31d563a9c75480951031082601d82630292042414a8eb10b1611bc9368071249e1c2c38880fd066a1f5439e820925623a52104ce9904123a8c1ee8f151d5d082618581092ae23abc37686f7097606d42d785a50a7656fc1048260a5630dd475188512ae149b626a925b1d4d1dae17d876a80fb135408483012dba005c2c5807d1d6149162c58eb0a43b0c0490e406f81c605bc037443d88ae0524263805f05ea022c21e81bd037606e40da8ea31d2a3a5c74c82ff23ce0244936944704c6519474e8295051a3ac492d8e9a887b115c0a484c700be0bd404587e50e1610f42fb8e9d17323a6c01d966500e110f604582f5098e017c0a487270f5a115c0848827087a5c0474a51e787b205241f28e99036a479c78a51859d3e07d4158c2f5056145fe03187fa99ff042417482f12dba3a82135c26b04e23a6c8c68ea08293039c0758148927309cc6e5482f88964ac2084c109105e3a52084c1091d3a0724177482f8212185a3b5c2d7247109663558500835b082c1624109821206b474c807b03825c346d641ad82125c240d681cb0ed636b414b829302b63ac47508e9507c203a40e481c51d460f9c74b8eaf0112096475584bb0b5e1a5441785bb12710966b84876b1b5a0a4c75082971d620a3cb8780bf24d2464400e82591d661a44954917f1d4d0966b84876b1b5a0a3c14b8eb1021249a4b628ea502e23ab40ad8e95038a3a5c0448eaf0526) (ReplayFast.packedGroup 6 0x3b4755865326d903b6261800b1b5a0524231924d0f7d01f6001805f1d3a0c9403d8eab058e3ac40058dad00b2188c2ea807d1d4e17dc22b84b91d663abc0768e9b05ae3a7c04582f323ce520c323868081db09a40fb803b0eb6089405bc7450e2501f60018eb10c46017c74e807b1d5604247da807500fa1354759407d9d5e3aa425b808d001636b402c865b05f2191c98a91e71d461bbc1288bc1177d01d6033807501ad01ee08488271d6617dc75384cd103201d6015844280bf000c758829528bd000e0058dad0212162c001807500be3a74032941b17323a6c03e8ea70bde3acca77807a80fb0bf40058dad041250e202fc0030b1604242f885f31d663a9c18092828007000c032917f1d39000e0058dad0516162c0058dad0212017c74e941b05fa2e6474d800300fa3a9c40c82091d55000e0058dad02125a9c001407d801636b401d900b1d52132c03dd25b1d55017e02f8eb30b16002c6d6810905f201ec92a80d71d3e0dec3a491f10e1602dc75384c700f902de0058dad2df6002c6d6811700e101ee17c858b001636b408480d5096a01ec03e8ea7103213447558eaf1d521a3c23792530b3606e40de81fb1d2e3a8c74f839f26d207dc74d407d88ba372a03dc00b1b5a044c084814b0005017e2c5800b1b5a0424a7783011d56035c0a4846f096a13542698ea71d523abc925808d0f561e9c3d691df0e2a01d4805803b1d362e6474e93790e92017c7518e9f0cfa4da41cf839b283d01d60058dad04ee0a0c74e8b991d35017e0058dad0226042413b937900ea3a8cb7783d500bb0f9474c400b80ba3a9c30c8eb10b1601f474e800b0182030c07c80fb24da3a8475580ed0ecd002e02e8ea70c323ac403e8e9d0be6002c759858b00f63a640308109016e017c75094ef08723aac75484b908aa0fdc757843b230e209202fce9d00ba002c75986191d62162c030810904e206cc06b84cf00be3aaa0d9c6191d6209c402e8ea70be6002c759807b1d320c1c1868e9f1d461d248ce8822816f017475386191d6201f474e85f300163acc05b858b00f63a64030810903663a8434a82711d56133c06b830d1d460f7c1f38b7683670174753800b1d6602dc30c8eb10b1601ec74c8061021253bc21c8eab1d52052425c845507ee3abc21d85af0f4e1f040fa84e880fb002c75980b72c8501760058eb3016e017403e8e9d1dba56c203ec6191d62002c759807d1d42017407d8eab0d2a09ac74d827d00f63a640d987c30eda208c75180c10e56135408482ed0e3e0c8418e8e9f07b20b1c31f9571079a111c221839b2ac909ae30c8eb100163acc03e8ea100ba03ec755869501821ff474e82ed04e206cc3e1876d0ff506ce30c8eb100163acc03e8ea100ba03ec75586950e56135422183f908023a94754846109d501760058eb309aa1864758858b00c2042406b807b1d32002c759830d1d4606cc1838e9f011601f475086191d620c2c74e827100ba0ba439580b704d63aac34a88230eca5bc43f2400b8c323ac400585ef1d4e17c474e80b7050e030476e825a850f186475880b7001617bc75385f1050e3a72149c2c906390a1e8f7932d2da909ae07d96da801709ac75586191d62002c75380b723023a9422780b701f6186475892431d360a045c3426b80163a9c30c8eb1000e3a8407c868f016e4634b698e9b05024aa2005c00b0c323ac414380b704d64cb474e428780f63a6475784cd1d5616bc05b85bb175107d6b69935c80171864758800b050e002c30c8eb10b16042407c924f04d63a72005c6191d62162c084800b1d3a07d475080f9249d07d605b800b1d3a4c0c03d8e9903ea3a8c0d983df05323aac25e8292853302dcb2842938c323ac434883110cb602dc75586b5119e232c8ea41f5816e5a32005c6191d62162c67f807b1d323abc0da800b1d460a4c750872b0d2207d441142939d5e002c75186ef00f63a640da84c90c323ac42c58cff00c2042407c92551d3e1d24970874f0ea605243ed878d1d5619ccb23868d0c4e140475485a922ba45ea005c4c90c323ac42c5807b1d3204240058ea105fe5b720fac05d0c323ac42c5806102261da43b2874d25f609549fb8ea903ea3a6c2008049006502de30c8eb10b1604243358ea105263a7405b81491d560a641778818853319ac75082931d3a042430c8eb10b160a6417796dc85333a9c131866b1d420a6474d82931d3a042430c8eb10b16018405b81491d5653bc75985f127ee1d4c3d6811309963aa4757872d103e14ec98240b78cd63a841498e9d01f21864758858b00f63a64030811302121c8cb6e84b50e5e02dc3ea82f905ee3aac7598ea300fa10e49428ea71d523abc22a83f70b5e10ec3d487db2dda1682397c6191d62162c084866b1d421c8cb6e84b505263a74131807b1d3201843978eb329de01f47558ea71d5e11542f981b52c951cbe30c8eb10b1604243358ea10e465b7425a82931d3a017414c8e9b04c601ec74c85f127ee1d3439b872f24111cde7588e9d0be2127a391c66b1d420a4c74e82630c323ac403d8e9905d20c0417f82fb1d663a8c74f85f103665c14970466b8e6e3aac07d91a10c323ac43918eb30d22162c03087371d5603ec084873f099a035c174872b0622098c03d8e991d361dbc74e960906120f9c74f82e707c246b404582c924222364907866b17b9)) (q (ReplayFast.packedGroup 6 0x164003945d1d36596c18f92af07be1a340578e9880e71cac0058dad04c60a440388e9b0e260f6c164967880bf002c6d68ea508a200f4002830b1d66131c1818e9f01160c2475182e900060a14395800b1b5a4994390400780160a146d6400580ca000c0058dad0212001475591fb1d52017c7538285000d017e0028eab00ca042426680d700564b32003ceaf000a3aac001800b1b5a044c084800708ba116c75888271d5a3acc2d682f107ee12fc046872b001636b402c8113021248243d3805f2dda10fa02fc2f10e5602340058dad00b21c9c3dc92fb0eca1c2c084937d1d3659bcb8582f10b6a48541ec83210d1a197427d849308f9001e25f808d000a3aac03280030e56002c6d680071d62209c75982f123fe1c8401d937d1d35001e001872b001636b4084858b01ae133c75985ef0d22186cb70400580ca000c1888109000a3ac42c580d709de3a9c003855104c100160028ea700060c440058dad02124df474d803b04f601ec389876d2892017c12d855127a5017e0028ea700060c449be8e9b001636b413d803b00f61c4c3b694491d661cac240868d2e2201761758292800b1bdc1304003801636b4750800500ba3aac0018e9d05fa0822001c00b1b5a09cc0398e9b00063a7c750805f0e921d2c56a807d01260014033810906e63a8c17f88c701ad01f60fd82f30116024c02e8eab1d4200140058dad00b2035425a84d109aa0dcc7578ea91d663a8c15891e723d5000e049805d1d563a84002806700063ac40058dad0212495403e945309a21a347528ea9007a118c946407380ba3aac750800500ce017c0058dad021201ca049c05d1d563a84002806700be000c758800b1b5a0424131829b052a3a6c74e807380e61c2c8f896f527ee3a7c75984d524a901ce0058dad0076052408981090eb64904236815f01da3ab202ecea1000a019c02f80031d62002c6d68109104e1acc2668eb324aa140474f82f5037a3a740fd805d04c60a6c12a8e9b23e200ec385944b1d3216d4756817300e6119c90e405d8212000c7588005099a06f474e805d00ce495474f81fb0d66209c759805f06860cf417f82c71d46024c3a5874f15aa1f6c1588ea9088214ec2d38eb28127002c0d98dac80bb000c75886b3000a133411288271d66042403392551d3e0bd49b6849300be07ec02e833f05fe3a8c25184ab1d523a94261862707ea11f43db87590fba0acc1db867480bb07ec0058dad04c60a6c12a8e9b23e200ec385944b06e60172002c05f00063ac40058dad1d4e001404988270d663acc0fa8e9d05f213fc112826904d648e419f8e9b04c600ec0fb811704aa02bc8f88e990e16512a135c493098e002c6d682fb1d3e128c2558ea91d4a189c228847d24ae10ea134c3f707e619bc75442258cae13fa0fac003000a3ac408481bd80ca0a5417e93d08373128427f4117898e203c7d681fb1d361dac74f40af801636b422d85010b6a3ab2049c005021202bc74f8093249e045c74e40af855602bc7548ea7001636b47558457000a000c758810903723a7414a8f4b24e2493c32189691d6506e602f800b1b5a492c3d591df036709cc3a440af9d4e3aac25c800b1b5a115c0a4800500be042404a924f1d3a045c0578e9e822f04248bf9254815f0bcc49c407d85f65c1a03ac2fb11350016001805f1d4e01d406a8eb1000a01f4357833e80fb002c6d682e127f50016001805f1d4e01d4758800b1b5a01f475580052582134c754924b0f5a1c54057807a800b12d4753800b1b5a017c03e8eab0292115c3818005000601d475993f51d3a3abc21e93ed1d3d01f6001805f00ea12d406a8eb1104e1acc2658eb3067e3abc03e8ea8815f00ec1708e9a80fb0b1c03e8e9d015e3a6c3b58e9f0c4e203203ec3f700fa10fc3d28ad5245a4dfc8c2407d8a8e01f2057c2c727ee07dc3a58ad505620b6474f40759d62002c6d6826305360a5474d8e9d007601d475993f70ea647c43d6870b00f63aac2658eaf1d52207c396807d815e3a5203dc4570eb501d60058dad0076044c08488271d563abcb76935680bf000c758800b1b5a044c084805f1d3a01f4131829b1d3600ec03a8ea70bee01ec75988270d52441475584570eb63abc38587a3022e134c75496ed2855045e2fb8eb30602192c342407580063ac403a8eab0d661334b4393970a0101d60058dad00063ac403e829b1d3600ec1318075096a134426a8ea91d66045c75283f925b6111208bc4d908c6126c94683f50eb61974385879708f901d602f8e9d02120dcc75182ff00e901ee001805f1d3a01f4193807b1d560f640058dad1d620a6c74d803b04c6115c3ad8eaf0e221cf41b98f1500bb017475140eda7f23a5203ec05f1d3a000c758807d01da3acc2fb8ea7022e3aac359961b26d9045e03e811705f6511208bc14900063ac403e80ed1d66017c74e85f71d4e3ed4754800b1b5a3a7c0778ea523060354a2240ef8c4e1364261803d08c6126c1fa80ef0f7e175494e40ed8d520c041a1407d80be3a740018eb100fa1a3435486b306560ccc7598eab05f217dc7538149021216941ec800b1b5a01647da8ea91d5e02348f38ea30dde06f405c87270f161e341de8671269e0e4431295d71d3d01f602f8e9d00063ac403e92c1067e3acc06a82ff05f617dc74f8ea723063a9431184431f6a46f432383f11d52) (ReplayFast.packedGroup 6 0x31fc2c7864f18b5169e090858d18fd13962be853287c7599c9568532843f112c2d341219472185c10f857b18ea15f463485ad024217d46498c950da620448b884e50de60eac1f141218bea324c62585c7024216b464a84e50d2d171e3048c8c89cb198c64644db832210aa10fc4db18725aac57485950b6e087c634422384461c6226dc38714710f8e9959470843f173499e412189b2048463482138afa16da090c4d9024216da0d9c5c32ae9048651c861918b604842bd8c74824351c428385ad192a1b4c26c85bb039615842fa8c93121224340f38c391896136c27286571796194c64384130c1e027c61283b107c606cc3c8878f0cce1fa43e391710bc2176429386f5043e084c2e381210b3e1c1230cc5f51926137c6254617870e30e22d6c6170af631d498a865b0afa31a462585ad0bea324c64686d7086a18243298c870b86104c2d388e90bb1185e485890f201a16e42db9483262a17fe267805c8beb28e41c38c390c9e316c2c9859718d22ba42be96aa83fb08b40fe45cd90563ad22d6c59318b5169e2e186050bf1169630682512181044e089914a8b431434a7c92968b37403427f85b68ac74bf48b483a08aa3021c02c80db22c50966267825884130c5410444ef8b86526c275d62927fd13a632f8c632795134633180ee8993158caad8d17151615b46af44c38a5e0b3a260c0552d81025e04b8eb71d7512d607e81f086fb0df45e183831425126e331948d2c5217ea24bc60b2aed083e15d820e8903015429791a7028111fe0c187ea86fb0df421d8b430712284a21dc62128ed0df61be843b17c24e5c2c68be488fb4bf41504475838e0f521becbe906fa2f541c38a1286fb10ec21e8365068e1b14509856117c615fc372860117c2141ca02932b03ce0eac1f7831106fa204434f84d90b750df60a386db0ef61f2c380837d0a9617d45f3443f8bca188a21dc43b0afa10f221dc13708762b3a21ed54706c910ee2c88be4887315f437543ff8b222b421fbc34d10390fd6289932887bf1fdc9ff43bd843a1fa43b986bd0bb50ed6206811f26c109f625b849708fd09c613e8270875f0e14ab9439bab1a347c2088d4886f7060c1eb400f8972003a199c1b103ad0caeafa8176864b39b424b8e6a86074e947ee420d860608345c942cf80aa52b42164097812e3adc7cf82cf1f7501061c4838514a900de01b803f0082387a190c01b005a04f218fc0c129b10c760d892a0860f00c494d8428841b0834181840f17090c0ea2b820c85f353c417c8125025228da17cca8f0246319a17bd28b0df90bce1d683b719b50bbe0d3804d03490ace977942a85630ab4a9b42af822252aa14cc62b25e60e4a149c0f1009a029a144c353029d0a1e967844485071914325834084f709ec3018609170909f613a906e84f72e1c3078bb084ef18143068bb284e341bc13982671c5109ae01882698c920b0a12dc651281909560168019048d0826308866328aa51820fec5cd0bd907ee270869683eb109429b41bd8f5e11d20d9c31707c61e4c34c4191805e007409d416b82d604940938aea82d72ca40918c6a8017002c78b8eef05923c220a4c1491e92059c6f9414982ae057c6ee4117886a17fa089cfa108c639e2084c651044903be30185c32c6503b6b3e8e12815f0d2c10e96a1055a24140c8836081271974304869680fb0ab4b4a4073865a0fba038c6490cae2c5202fcddf02c605cc0b5405d861a4dc2008cd1507660edc51f400b80164344166907a80170b3c1659072800b12949a6801d2989000e99a8e9d25d23a54002800300165bcc74f937f052a4962005cea1000a0bac74f82ed22d23a72002c00500223aa40058fb51d4d00462608eae801713147574005a66a3a7400282630006030412f4005a5d23a540058dad02be017400293351d3a017c00180d9001636b402c91d30076004202fc08b01123a7c74b8205073e2714325948480bb4ba474a81bb1d5d004674d81fd0006001e0608260800b3a8c97496e48007044c08480110c2e002c6d680030e560014174830b1d660c0c74f83091d46001c755805f1d4e115c02e8e9b06225b7ca2e405f800e3aac00283091d460c0c74f830b1d660ba406a80030e56002c6d6805f23063a947da803d08c63aa403980ee80bf00141858eb30006001c75583091d460c0c74f82e90e56002c6d68eb108de017474d8fb500bd01760458059007609ec16481f900e21c2c38992190eda4d04157805d06360ebc33087e4800f00141818e9f06163acc001872b001636b40038eb105121a4403e8e9b2422017431286270ed23aa4387882b25da3a9203ec003000a001c758805f001636b414483091d460c2c759872b1f6a3a9c951845d0eda5b8202fc1fd0006002c6d6800506063a7c1858eb305d20354063806502263aa431383b525da3a9402b803307f20ffc753864308ba17bc6994007800a0c0c74f83091d460c2c7598003000e3a9c7da8ea90c4e017c148945c80bf3a7c395800b1b5a3a6c13d83db0ea9001e00283031d3e022c1848ea306163acc17480030e56002c6d68059098e017c0038ea910560fec25086250c8e10ac93280570e4a3a6c3ac9340800f00141848ea306063a7c1858eb300061cac1888627000e098c14883db2cb5001e00283031d3e0c2c7598627098e0c2475180d500061cac188800b1b5a))) (q (q (ReplayFast.packedGroup 6 0x23bc496c01500461944123492b855a46d248bc4631be12436033806300c2250c2da959691e74c6c0cb48ef832e02f403283370c42527246dc65d2aa5068e05481a2919f074c2d948ada41a220a3eec7dd1fa9224e1a7959490ab141c36b85c3082647820cbc19710aa22b43108892915b033406588ad07aa065c46d8387019e1a2443e819707660e1c43b8065119d236e4568197070e220a467c663275e2642465c5c3086a176447493fe915b21544568621032e0e1c43e8855115a187c0cb838710e2463c42a88ad0c3e065c1c3885d00ce01940318025002a232c9cb857d282e10b443384131fc5232e0cb8855070e21741bf86dd0c02032c1b784e305ee4c5432d869710261fa443b884b2ab255ba461c57d0a16244a456c19711270e1c4614855819a032c42883d5032e019c032806310aa224c46788ad08ba22c64d78fcc915b019403180611c5e0ddc6f6489380ce01940318061121a0dd41b98de708ba3ec242ac85512c20dfc1c288f30ce222c242ac855070e217242ac855070e21da42ac605121a233a0cbc19728fe23ba0cbc197115918be1368e368ae709b470d41979256232c06680cb017a01940318061126a08e4119893f06820a9c42a8917032e03b40f58137126242bc2b984131fc2057c7374197926a245c11c8855125a232c05e80cd04660d0446d893f125601840128015098218bc4a18413126204dc44980a5032e251c0af8e091b660b2c7038649260d251e033806300c237942288f90832f018c030816d02b6065c6d7494380c6018449ccf7f1bde243e0ad8e0c8c5f009449a8239122e130442a892d1196252c495893f0c1e08cc46d80cb017a48540f591d1026e12cc49884790c92251c04f890f0c5d245e49a823910aa24b4465894b125624fc3078211019a032c999891706ce0f3432486c50dfa251c4a786d5076e561a49ac06500c20a8433888cb017a03341a088550cae24b649f892b1196252c06780bd00ce018c0308025002a24b427f842b0822137c9cc9596921f0ab448b490d80ca018c485c37506e63ee2484c5c90531233e03280630f531ea485848cb819a032c033806500c624ac4679397126a232c36e83d5128610d446cc9af1f9a0dcc7d848cfa152232e3728621115b22b41c48854918f197434b489b8fba3f4a3b1c5c30c061762057c7e70fe21e043b18779015d1bde37b8e871352453a417c6cb0a6520ae06a880e8def508c37b8e7c904f5904a414825a256447431390de90470244a45482181ee0fba40fc76305a1206604c8002901f1be41eb480d889e5b2a3fec647056d1fee89f91530896457a147c28f243d1fae043808d1db10f4e062933b07a51f960458087011a3c02337c0890cdd1f763ee85470a8244523eed1170a8644921eec3dd07c23f1a3eac6cd0f97146c28c803286074e941818ec3093a3fca3e3cfd91f9a3ef44108fce896f12e425e84b722911f1613f944a8f87418c82e85f7207517fe37e85b90bfe16da24cc7e910024f2c24c93be8f833224abd8cfc8f7f56cc74845498a9237f40d88de28f73057c0ab8dd68f6f3d0c0b38dec8f5b08cc1b544c7a6963672178c089247504660e3839d02310166072805905e2131c8e947499a1a35142098d588d671acc08092c1099e089238ec71d0e922bda3d5c37720cd06d60da81bb1f311ea61bb8fd68f4b165c2c98b068f47165c53d4793a6660f3a3c8c16b13da04a451d478f8d8e18dc2c4478d820214023c5c08b010e3bfa25fc4bf24ae50aa3bdc3e92bfe0fba3b9c6cb0a1e1444ac8931c8edf14fc2a08fcc8ed718142e196848ecf187c372475b876632b23acc1c302ed1d4e0e182f68e9f119c2268dda8e9b0c341e945718ae23e3c595812318d91d2e013813a8e3b1d2438e4229845208d40194749875a0edc581471581b64e122bbc5770e2a41d23a2d4df16551cfe8b893748e7b04648db81888e6f2bec2ca858d15f91cbe14a948505cd1cb6191832f19dd171e2e38cf516660734551472b954a29940e889ec8e4f277457c81d316111c969ed85828e474f24390d2e3113d1c7e6508cc68e3303ec1504715a966227a389c6c50d9606b2382c3b7244d1c0eac484728bff03fc2ff44ef8c0613ba13bc60904ed0ebe1c083ae87971b4c1e546f788aa5b3a35ec4872d7d1aa606f9676897f12fc6e742598202096234ac4b9105d1a4606d966a8d1f134c4af429383420a4a33ac6e1259519ce043965c8ce3187cb1d466f898a570a335c01924ed199e07892f68cc3014c8e245f5827604fc02a933c8373132c0dc411382263e8422d8453089a39b2089c1130bea119c22f8e768beb44b42368e688227044c89742878d821b2414345cd8612097a2e3c5c7039e074c58045c793d6298a2d6d58922cd169e36f952e825754e43424121824231fc2d38c750b9a048463f95351472169c63a85c7192a048463f85990b5a324c0a3812b0a0a160c2c284852416312c2718ff70a0203ec07f93a28257169c63a8147024231fc2e38c950b3204ac1db8c250b2201c457445c78bea16b4649812118fe16342c88c6915d2312c27185c700e2309433088130f06520ca2783ab1fe1198636e85ad19261a5c31fc65b0df1186e19a95ea8b4f47242d345f58bea316a30cd6850822557230bc6630a05169e2d38c688beb04842c78c7e8b9b15a462545ad8242) (ReplayFast.packedGroup 6 0x54e4afc485d8dba1bf41e3938d262a16542c98b05109700548ee94ef0ea1211e36e9545271a58344258d07108e1e92425d60d271a1b742ca8593160a211e17b8841802a034cb348924907b1b0ca5c481f994e247441e8593194a207c08dc0150dba5834a4193d7078e57dc0c295390b0e477408d483d94820e1c64c481f8b1a32a23e5c6dd29061d4ca6a42c5858a5a2418286fa8ef70e1c535463da71e207c3f845a5870630fa2a2c67d2629142e00a95f7066a1dea1e1c5ff23ed0dbe0798340864b00543e591d70065092636386c10b0618f437c4243a8c618ec99341fd8c9210aa067c6dd0afa033a0cbc015228d033e00a938d0bfe1be2066c01528d1032e44f95cf279102f636e95bb05ed019e00a81fc80cb06fc0cd81ea80c71074298406183fe5a3a012c015026656e2011ce0d02ca056c6ec92ad1bdd00861928dbe802b008c0cb802106d6090c21e857d002a4ad40f385bb032e0084011836b048610f42be899106ca1b1437286af002a4ad49959195019e033406580bd10c613fa010c243272e090c01286c3002a00840cb80652d5604ec272806300c2017c433888b00ce23f446894170aca3dea032c02300ca018437182a5114d0096121802300ca018401080150dca1b9c2be8141049200944a9884b10d6219c84c836f078621044a58de106be389a1e1c023032e019c03280610542187c196941710e2211c10e909086df212c011819700ce01940318061114e0a8430f832d10e2211c10e9614804b005412180210afa05040cb802503ce16d4445900512d10926121857d11a22572121c1970486008c1b2836f07d6092421e836b0afe04dc08c944e86df090c0118365049210f41b580cb017a501c2bf95c703d9090e49d86e50486008c06780bd00ca018c0128021002a229c31085011226142c0a0842d0a8a25a448b815710ce212c438841306be41a2121c93b218a1b92011c211032e008c1e18243272e21ac4ae88b30712267445c8671132e264c30493bb13421b748c7857d11dd090e1e180230b4a0dbc41e90af04862172431d43f101d217603380610afe4e84089436f907a0dbc06580bd00c6018428593a110d60e2451c88b903da188409b899d09c6052241ec0cb017a555c372850b27421b1443583671bee28e22d2c36f0046257428590c88a8b3ff442e43c3804623f4121c0670dbe018c2a242258c064eea011c225004602f40658063048601841e180ed00be04dc0f68af70dcd0f0e1218197044a008c29d80cb017a15f41b7883d27420f0c999813703da28e4a8f89a48787008c11283c32b8e458475a43c3819600844d44243832e0894011853b01960084121857d06de20f4480948307863ad4a2791612b8e0622121c6eb0c021b9c361918f0046084429885e911065a0c4964225804614ec0cb8021002a244c46186e715d21b0c0f3813b0a65008e1088197004200541218225004621742d283eb12a60eac09e8ad510a224d44b689632be219c44b5920d12c116964ac8897032d089629d857f231e1692011c0230c9a24c2011c24310ee1b9485788ef0a76033c05e80150046179c1238225122e504c56a8917032e008400a81e7027a251c4b48657121a055c43e84df10c523be0cb86e501960a6c3a8899106ce233636588ada5ba161243bc2430a7608440cb80cf019602f401080150d8a1b0436e8367027a26440f3932b1f6e0b844bb893515aa23cc1d5956304c62334456894309fe156e324809e848714ec2ad806700c60184010801512260504468898d1116090c45388ef10ee26f402f94171ef526f62da8fb712d121de0338ae912a61b8c43b941710fa18247be498d832e00540f387512bce50744db42438dca42bc37380150042050406780bd0046222c4b489c5048623cc30f82250495234600a8021028214ec489819710ba25644a9889783ce225a45fc451216d169641e836f0b32019c03289a52742263433889c711a222fc21a84e30b4a18744e7498d931a019c0328025002a10b44de89170826584a2adcaf50ac2156a57ac19715ea15840108ae903ce005437386c506ce04f457bc6c30a62400c10941b78b9206da441c19710ee220c43893bb10f92bd60cb856115d2079c37386c32686018c0308021002a04ec272805f10ce21ac2b2885c95d31bac56ac19707de0a6c49a4ad19bf205b47cc4a8b95ea37c23d5c7ab1f3a3e8a51cc06300c203b44a9852f1287250c0338061281e245c225846315e927b60af815b1c2927ae7608eb89313128c2c1441787e6105a44bc595112d233646682391311271606580bd0b6a07b2456c871115a21da48bc06700c60184a189597122e3fa24d4c189289d20be41783669323065c01080150ea204f24b4c06700c237447bc8f6f08a23772486c90d00ca018484e82731ca5257e09b882f263924d60cb80cd017a00540118934929f25dc1f5494b84fe09cc836493587de0b8449a833e928f033405e801505c20cfc32692d68493019c0319426848700540118249048524fe3228b14849300540118248926b1934123490d80ca0184317c2850c5d22fe033806511a2271c4d093a104a210d485d48b380ce01940128015272e23bc327864d085622cc4388863082224d2459c389117215b4459941300c6009400a842b117e10444868fe0926b505c85090b4921b0e24a09890c9263)) (q (ReplayFast.packedGroup 6 0x28725eac59315052c6e2c98b1a9673165459c4b0d8b2a2c325e5c58d0b1e35122efd4a30bbd2f06018801d048d2be657c8d8e9727164c6b44b7f83ba05f49e14b7b8a2656ea5b2c58d0b262e42599c50d0d992c2609c8b08965f2c3ca374b11a642035a587d6970a652c2e93a931a95c716545714b09826200ca57dc5832bf64774245848d29892be62c68d729473163c2c68d42939f5af42ca8b2e938f31042c68c44932307a44c6c33507dd222e1a78365046e469499987a5821a04f235fc6bf0f49054e479891c820b054c082488391061654445488391062c1a433c9dd0b2a29aa3adc1c3239a07b239eca6f0b1a29aa198c1e70ea24cac9878977038e4774a6a81a705de4d32051c0a3034d0c76156948e85e700ec18e4245848a0bcc64c4245875a1d6a08dc3310236193c8c782450afa2ba2122c73d0662194432291b90662046c39e86450c9e1b748e486511642219c122850d15e228e40a8837d041626444e38219139e0e0460c8c43131a28aa4e7c3810241271e5b28b5113f22e045c4821d1319264608d86dd0662194439e86450a1a082c590864f10ce091451c837d23922bc40a88cab170a29c46988d25138e26360a382ad1f3d082e10582c290cf04dc4e795c68e7b2bec433873d1326219e36e89910236263457d85a125ca219c0208af895f753441984af98b222e0a4dec99313792bc6a4181c7289d219e4338af88dd31b7437493150d4e084a567c651127d2636328833182360cc44c68afb0dba5a7c8c7857d15d22bc432b8649069a1bf41d58acf0b2234bc5f28d2d055a171414c865d1a552b3e1a68b11159e2c3c15685c5053219745864b05812e05846da4b03866a0c9c06b4b01ad161bea57ec7e70ffe561257dc11b161616440678d28931b26348c74af78a1a4cfca598584931b0cc408d857d15ee046c2be833110ce16444c64af795f216446694af58b2229ba578caf10b2232a2574cae90b2e16446844ae99612163c582432f86460cbc06b4ad58b7659a417b4a418186034c0f5405180a226da4e3c2170432311a198c11b0662192409549a18966252ea9c89308b4b0f9437e449596a20e0c4fc43318236252c24a8f4f07de4c544e38eb5066218cc32c4495a31e252c0f384fb0dba046c8e48a4125be480414981e3026e14bc9c389a1126254e42d283038606057c010c0211d02125424e8dc29483252c08d850d147314dc4e7c9cf03560144a9549cfaa46078c4e3c6dd126254e475a49c5a71a245a4d4c6850dfd25ae08087509297046c4a5896b14aa54c44d4496b9296264403889c506fe25aa4e2c94b2a62046a4cec13712be14e42998057279d252e4a5899d137b29544d4c38318552696156865d2a6e52a4aa949a194de163c534412ba62a58340958eb4933b252c4c9c37f1325265eb2b842a928f1b7498a960d128e0bda4c9c38714552646067811a8bff1b742ff93149297046c09b894a931b0e1c537494b8dba520c4a582f692db540475a496b988a163c61f4969854a4acc151404b854a0a8c02592b292c7482ca8d496180ae4b5a4aed27f2d6d2566492886b24c6035a4a9c0c501a2034c0e381c310825684492494b838e54b24a3c0d30d09208e28d94d689e70c841b4432b8cea0caa08dc11b2d3e13ca3d2c7a51a0d005600a88228fab00543ea45ff802a17fa330c0150cc11dce00a877284530054114472d802a1cb2157c015055d249600a8924865700541954943802a47ea49dc0152c4124d600a94ee80bb005402e4931802a57da496c0152d21247600a953e922f0054afa4913802a57fa0bfc01502fd243600a95cc92030054ade48fd802a2dea479c015256d04be00a812e91df0054adb4185802a06121f6c01507d9234600a94d291870054ac84357802a0d5a1d2c015074922e600a93c69167005492a4871802a4dca435c0152645217600a9290903f00548bb47cb802a45e206bc01501ad00ce00a80328ef700548b7473d96da0e0461546779eda3dcc2a38f448ab720043fa44f38ef613cc08d88710792217228dc129024a28aa279c4f310d50f0e00a86dd0af60f0a279c11b04860f24279450b882a29a2279d4632a72569a1e4c6570ab5046e1e4850b09e6207c9cd938d262a19dc36e92cb02361bf428d88a689e713cc1e48b070a16191439e888a89e70f2428584f311061cf636e92cb0dfa146c3e588a68a37071c0c4851b0e79229e2c295a50b0d13ce322850a8793142c27983c90c9e5512279c64f09e6225e423939a8793005436e92cb271a191437e83c92c1a071cadd89250f96161c28c94c49117164468b44f3802a4e348ee86b109f213ccafa922890bb164c666481f8dc21c8a35fc5950b262c12285c50b0d7e21f432486dd231e1bf41e2888b0afd1afe35f877b8ef6333a35fc50b10ba192443e86570dba207c2c68d2917ca34b437e85c5055a0eac1e2888b069a348c1c985070db61afa445d3dd0d0a47da43ed38d0235217642e887d110716542c68b0890fb217443e80bd0b1a348a05ec513017921f642e853b273521de244858690bb217443588718b2a2be2435c59510cf0e1c4ee485d8a161b74b0680150dfa4e3417b80d3038e249425185868a17142caa248478a26520c1e393150dba56a496d814b0c6653042af450b908e1b749c693150dfa0f1c42e8a6b10960e245bf850b10c7) (q (ReplayFast.packedGroup 6 0x380e718844b1c6537ee7288e590c4e39026e4c5e70c4519be6e48dfb1c063a2473f8e9301c219ba759c273117f22fc2318457216922fe45f90ba9d6336fc6e2844b1b813abe84a93b121353ab6726844b1c9d2c5e37286c506ca08dc1b3813d021a2c5a69ad24d1a6938d6b618e34962f2c5c3724eab854e4bf41f44c9586d6011c95a473b9c8a0b3470f41d9871e1df43bf873b0e221c540ec8ee908ba3b8a0ecc0e303b11bde64a86f69d534b642c24ea78d96161274cc15b1d313a964d78ea182be37a4acb49af9d423a9422589af1be13a96acb83751cb5243e487959681cf0e3c3bf871100da1c540738f2f08a23ca2750ce3706e6398274dc1190b0937a623184511fd115262a48e9b1d4203740ec4dd388fa0fa2088c13d06a604448db4dafac3e1612354cdaf1ba6055c6f486a91bd53a8e0b3815f2cc1375602a805706d5374e6e986a91ba936be6d78157000512e622584b92b2e4fa47384ea19b5e0ddc6db4e9fa1ca43fc3548dc495f318243078af89d3b3b9c22b8ee29d37379474cc3771c093a5ea1094149d2b040496a4e91a342464409c836a8a07197c2814e818a5e368620e8da09cf314442988533083a04c4684cd09019939ae90d921f06d538a606a80c323324e72713c659090e160a70dc6c90815384e9b79314999333246094e09ac821bf269ec609155134d669a8d3c9c0f1e34a5083ee9bfb035490941f386ca0d9c02981f29bef0c043424def9af648346c1482b8a023a2c4154de38826141c8f04de19b3a16346c04ddf88a240b26ecc055098200bc09e4d3ba332528263fcc7f06d534e669c8d3a975b0fbc1f5897705fe2eb25c8caed0b2a31b2563cb910b2e2b1a3a1d6630e85374608d8c4e817b4d8c05e43db87b61a626e7c21105a9372e8e880a509ee16fa6a9c30b0df5351e6a385930b1a354a676d2dd19d9338e2e486692ae9333e2c98411199d337e66f8cdd0b1e338a66fc58d0b26337a5f7c59317dd2f165e2858d179132be2c78cae983b30742c68c208833197c9d342c9859210626d9c34726a11c06a8887009b5b17148f04da19a120d9a68bcd1706cd25866bf89609b3f23bc1b24d7fab8e550421088fc9aef0204911921b2af12586972813712c2571a6a3cd470b1e35b23c8d1b3297505ae3c8816b152135a65ff88db1afd357e5eb8ceb19ce0ac464d48c789c6231a6aac59314ad208e5fc942d196d146e28d882315b5348608d8d209aa3066c2c24c8d8b2a32320d1c1512416591405f81c1034521060688840823b053c0a881150239353e6d483171821087e22284030a61024e32e821f012534263658d0890fb5a7c43e400f81c6003a650c6c51941207eaa0881e8f8b00ec3e24773aa821dca370c6e126b51fae04487ea8e53021c90341db81c6076a183c01b060d1066072841882d305a4394491daa5224720dbc6d7036d23f647e8b2a98ff015495a4713ac8a580c0a740a78f5a04e4afe832d0cae1c4c053948518fd33a667a858d19d1352688c8e6508a2443a053c32d0f5a08cc97281390e261cbc8f680a68e27581c11982a1244646449d980c10e2505560aa8010828b3ad424880d3028a513a650c6cb194216126a2c413082229ea3acc177240a1d64b3485ba98ff08cc63f93b29a87104c2088cae9a67165c53e4d2fabae0a8a03ecc0b1b3a368403e8cc287a7031c1e94d2d8d7a1962694d58f1b3d34966bc858d1b29348ea938cd29a2f1b2cac98d089a2b2c24461836a9a130d4458481f511dd341e32f8813106258ac34c47538ea61bf2288c6cb0a22341628780cc972f22cc1d04b8f951a16544f34b7f817e2dfa5b2cb65172e163c5c74cff98fa16346334cfb98b2164c63349cb9b0236145fe807d197126ee4e592ff13753396571834585be0d12652c14f2c8a14442994ca382a259040e083ea991b164c4ef4b31991a16342ca8b30991b35ac2c88b24963733ecb638b1a963b2c746464b35899e203a594cb35165216446b74b358b1a165459a48d19f2a328a33acebd054d0cae33a832b017e078c4684b9399ca33c2591cca5164528e651c8b931a9d2c8ea678b2299f75b1c5924179a33205e2677c33705520a9c341830907d1046608c81c719db05141b34cdbaa9a552a669cb2b046e08ac0124cc799f216346764cad96f6144cad491388aaf14542ab4cab8d96155a595c36506d604cc477402591de00941b34b1f99562cac2c98b1e995716542cb8d4a9953165452c4ac38b22163c5614ca58b2a533223ac34f232a329423a91a4994b0d3c8ca93070741321e1b2836704aa33ea279c35109e5273eb5e89cf1ad12b166438ac5172d1b1e36086c6903f04dcaed895f0a66144440f4ca182321bf21e8c3d1193310841a88b08992b403c95d8e6908c239da649c8ef16120d9a646cd490b2e2ca258ec5950b262c72643c5950b1a2b1a59bc5950b1a2cda63fd223055131d66bb858d1b251c962c78c2c8b7b29042de46c78d8e1c9437c4c6986020a9a631c10f02792b8e027805303552b7e57194e115bd316e06180a498970cb43a84bcb979635442c98d6a987330e46b7858f1a9130e62c68d54984b34bc2c68d1e97d308ec1168032975b02fc19f4b9f975a16345cf4abf8b2a2afa5f2c9f906062df25f1c1e10b75074657f81cd03a22a823a6c1c70e992f76603858d17f102664f38a810132) (ReplayFast.packedGroup 6 0x3c1b286cb0d92008c1a8836b0272029c9c68c9302220fc4389851d07b20d6c71482870cb202ac2ea844704ba2ba408c803d1c3e3ac413381f7006e089c3a387a106ee565c6f9849d08350a1e007802306ca0d441b58139271a1af4649423182b605e6a178df0822313ec70384a3099a102a007c111001e054e3108cee801f04440538023001e1bac373861d0d861b145e0864f06ce04e4a37400f8222029c01182310dca2144362871328ba193c1b381390a5e02ac3268bc1048e51440148287001e0fbc1f481790d69003e222864f06721a940a2815323321bdc00789f9170e06be45f81af03a9003e1f9800e8973343c1818a74850f1ac41f7919923e908c608880a70c3a008c37185a0807b04647508eb30079044608880231e1208e49c68e7912d904460538023022208e411b822b271a08c2120d6870946102a118cd2d1925044608885eb022209041188023014e38a42238e070bce1b9442886f70d861b04367828708f2102c9c68c92850f076425c8389170e2e0c5c08b89050e2e3225cca6f14ea29e45368a73050f16649e241118046029c7148e070422188c08886e510a21b141b38139048e00c422286f715ea0e24143438f846210846494305823209b47598e4f21fe112c726411180ae14bc96b40a78046029c08886511d6d04463288023022208fc05382f18c4610e2088c23d045e08fc1088023014e19443118111012a110464983fb10a2195c170945d09f6395c37b8287970a2e345c382251715076669a8d3882233ad401140e789ba138c54240238046325476c802382221914011406194d6164c53440238046372403084f31ba5037e08d81d880c304446e482391ca6018432486be80c304446e48023046e08cc03084bd01be044a030c441088a111c9b78287005e0354321813d00c20fa206fcdc90456008c75583e90dc6037c7018445069e4b3a06fc02307de3724119823707d204442bf8649015608ac75586e303864bf49c6899104721c4c13183d90f3a04641c782e9060a0c341df80e719da3a843398eb11c6a1d2406f95f90c6e318c35481490eca1db425d82f127d212e47c2438f89ae18dc3198c632666203a073c3d906b60e3c3be876905d20c1418683bf19da00f43a48e9f260219ba01ec38f0efe1c4407387150079135e06b84d70c6219f4631933307ad12f66e484bd0222008c1f78649132213fc2da883d0dcd1526719844d1c6112f60118d3b07dd008e6e4871304c604441ec835b066e0cd41968327004613cc63f8365232a0dac36286c92baa4ad400e8035009a0f04130843d0afe192425e85490d7e3a9407389ae8a932f8c4e2867d078e203a25ec5b509fe59a459a83ea87831104a8786428047372414d82370472044437286eb2aae1b143248367084e04f40178445004616d476e41d99a26344468682251a1507562f88e330bde38fa0d7c8bf02da057c7c885f31f15008e6e4829b2aae1b943628367046e04f4086811107d60cd419b832710a219240178be30782111411c84270b520a34901871304c60f641ad86bf035e075445f8023089e2a2a0eacf7f08d222fa0d7c1af071e2bbc2a441af83aa12f422e81d9035e409a0eac46903a92f8e6fe83d709fe2f8a729c649084d0756228905d205e07547994e51a6de190a71bce511c6e119c85b4e5188da117c7184dc9822219146e481111c835844a3b40b7816e4dda71ace71287a39ea01ec03d06ee3afa6e4cdc902221b94362836700a604f4325864704a938ae4e9859513f92336900836a8223233408894769c0b418474681591ffd36de89f913708de39ba466c111087a0444702857f03c223341b24b0b9c4a424c22b908e8e530154216411182221ca4585921e8e5336dc71a81110dca1b1467787289b6f36dc0888e352d0638aa71ac651022136de6db81110afe188430e81e10ca223346434e2b8c3a1b9c3628c869b6f36dc1b386c50dca381671a81109b6f044498d930f06c61ca63268c86897b415c8158f2b03aa39ca007ce4104e6431c86090cd20763ee42a3800e87e70a2c13a8e051c6638c471f8db71bce38ac71b83f3097a17bc17a81b10e51390671e83771bf117c62f88f529c7338e485c8463218538d635783ee9c07384c6fe84468e9339347298e4f1cb236ec24e85f70e9137ee13682731bf52eae71a82851d5d2c5e58b826d04e6395258bce39050a427a568c6ad022527b67738e3892cb25941bb83731fa525964b290ac8223044458b8e50917f27b45684119917e380a088c11106ca46541b586cb1d5204448ca83650d963a6c1f541119ca208dc08886e70d8a39041b341119ca20a6c11c823311160fa411b81190dc604447534b9d975616345ce4f099b921baa728ce5106ca46541b586cb1e1232847548bac9e13394475bc3650d8a1b9432a86229ca339446e486e50d861b14643836704823ada728ce5105c20fa2728c23d1ca20d3cb4f933307820efc09e810d05b646aa728c1191ca23a9e753836697332e648e583e89ddf00bc00e813c9dd34ad41b54af595ea2772773d0b908a242f20f6c0c101a207b23ead33b069e1f5276ec6f70d7d3b6693a93829d830b5ca8c4eb9899a1e3275bc13d021a161249dc93b07f608c42164e95850a09fc13990649d273a542da83ee9c3f3884711844b1c3d380e7018e369ca308f4720d6930279)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c75a45158d7a4e3401944b98cc6365a241c3e907d60c9c0f080d687af2c8c58e8b1b241a2c7a195c6d10c2d0c0e156866905310abe2e78642847b120c2054201a3424644023836a835b0b9c32581ac801f17cc007918d014e0fba0eecfe508963fba007c00f272e07743288655271a0802117c095011e218418189568403003c0ee89810402188a012cb2b045e08f401242018b42334c119832d0062374a0eec1dd0c9a07749c685a111fa172c00787cb04020d3c36f86cc8403077400789810402179c1b5420183ba19c42d08653001e12e400785a1108e2eb20eec6b504020fa4007938d0b420cac1f781dd127e0f5c18481e31bfa017445c846523821b7c3278b21084e13f4322851506d64b5c5e0804f055d14561f785a1001e12e60cd889e855f110c0bc84b884031ad49c685a1001e17bc1b38365025a04cc28a8b15032e04cc36f83ef0d9a066c10082ae8a2b003c4c085a10bde0d9c099813706ca1ad49c6800f0dbe4d0c1f783e9255607740f181a11056145442e86228a2b14549f286cd0966173c32c45ef801e26043a38622897312445f285ef09711d1e35a938d0b42003c66983ef03ba119436594270802160a352c6a5082635b46b58d710db2561a391c4e30b651ad600789810d5e17cc2d0800f0d6a0d9c0998723048e1b7c28982028e47003c14d89808d6b17cc36286b527711c566908d1d2726329a389ccbf1b2230149c98d948e230e6c33784110826138c0a48a7a8d6b1b1414d86e48d5335d42078d5a8be71684007938d165617cc20092da8d4b364c2098d6e8cdf10442098d408be70d94362800f06d61b2c2f9927b0abd18de6c984c71986302c4958d9c8be70fac943855e83ef3a840fb45a18b424e5c00745a18b42193c00786df0dca47242d086530c92195c311888b0e4517c64a783ee8bdf37ec5d545a1801e47243bb447188a24232235ce371c71119693d960302950d16556841315210cde1a2833708e211942358e6c893b5704a1094251d2d008e24e802308a2118c889449da216396c22b9106831f38646e68451031a000c24e818f1ea1144671d8f6f08a23de2279c4c5097639da26bc46308ae43f225ec9671bb912767ac84511eb510be36a8502868b0cdc1a2846708be3a1a1a2ce7308da44ea06fc4631bbd029e93a88cc801f003c0538ed906d5003e053800f0266480490d898d2321029e007842f014e0d142bf81e70ea24cac06f9333093a069206fc00f01be10bc05383450afe04cc25e836326561d4417f864909ae067c16f80f3283e0cfc14d885112a60f5a26bc00f085e029c1a2857f0ea24cac17f938b03ce069c0e381850b7512f6995875103ce465424e81a7236216ea24ec1c710fa25da1a2d5411d02571a053c00f014e0d143a881e706d63394af64345801e04cc21780a726561d4417f81e701be12741a281a7038e12f4428837a897b1d4414d875103ce0b8474985ba893b4cac3a8938b03ce46544db81a7038e25dc4259314814f003c217857f2b8e35fc94c80a71d6910be375843d0bce003c37386c506ce1b0c21e86eb01be188c14d8d5107dd10867fa93531be90e3eaa081371b410cde6db833708c2118c74643379d0611a48af40df8c9a0e3c00783370842550406f92e51d021884328919a866f0e3c007864d085e04dc4af83370a6510be326838f0843193c213438f871e003cae3857f0837079c3a883f38d6216ea1c7c6eb0c8a003cb5586510d5e2c541f48e03071d0f062018582871f193c356800f2b8e5aac19cc1132a890cde2878057054f193c215403d94ee29a42708a6e804739742258e60801f008c0078e911cd60cd4410400f801e191401e40a79baa02541fd8c92807b029c01e800f004651dc37280df046e08ac9d595c502620c92143c90d1d69029e0538dd5007a19c4011800f0c92596421785112532089e486858281cf039c55284df14fd029e01e800f004619240538365232a10f438986c906a215f427d8dd30c960a54aea820902f22ba2104c4411ca1029e011800f0c9200f4338823704560a4414d938d0ef60fbc1f487131926173c298857d0dc613ec8cc86cd088e0d3c3ad8179023500f60078645007a3904007403d801e19140078023014e015c01e938d071e082206fc6e50dd61b142978366814f0a1c007864700461c4c10884390dca19244288b9909f61b1436083670272192ca288bc101560f0437b80a701be0e241138b431d922b02113c389044e2e042cc8b8c850f5844007422787122e0a104c6492335029e53b8a7114f227e45398209142500f6325800f801e0dac011803d0a5e10f2007c00f014e0cdc11382318c420a9a113d4e304564bf2053c0a7271a003c011803d00ae0e3c327919a82f304641bb8111ab2e37a40bc400f804600f402b938d071e029c9c68023001e00f402b811105e239e432c41118a5e0d9c9c688ef1d02108432c403d80464cf4007857d0045003e011800f06ca0dac1a8938d0272324c01e83fb1d6900f600783650222029c8ca83510586008c1b5813906ca193c0558351232a1c4c1ec835b2c6251dc32686ad04ba1abc1f783e91c061d6c08d8305007a36d45a2858f16910446011800f06ca0d441b58139014e4e3464981111932107432c41118046003c1b2835106d604e4053938d192604443388d2c83ef50cc118890e8223) (ReplayFast.packedGroup 6 0x4f6c00f809519a60f4c1fd837c87a7007c04a8cd3003a1b1422c8cab03460fecae384d3001e0f3c26483d3048a3f4cb41957f0d12157441d904887a70f4c27d84fd0d4e03ec24e43d382260f4c14b896488b3007c04a8cd307f6571c3d0848f0d0110761db83b3193910266c294911b050f5e1eb845308da39fa1ebce8908b645421e9c3d708b20f4c89d845322650f5e3fd880d226e115489743d388be11348a7437d8dbe4c92147ce652242115c88c418f818a4e3c3f387e90f021ffc40989cb1abe561c6b440c59bde3602055ccbb076656ba04cc68103b20df484190e1059a3c8a03bc2a92cca0a92023c48f0a32102a019c66b029d007e023801f014e080407d85bf003e080403b80ab1dd208cc00f8201017e003c03b80ab01323ba4147829d0472084407d80c32ae2030407c80a7008e00cc9cb86e5088e1b141b38eef0982063c062801111620f4c53b8a7914e2483453943d3847a5b34143c44b221d08f622a844f2215063e3229070818b111c34480c5048a063c32481d920a6056c7ec418f848a0f5a062c23d0ed22344b6687c302b6077204cc34f26661e943dd40338cd6052a00fc047001e007c1a79195266608ac11b80332d06026409e810d0f760e8c0e185b881331b9c361933326762c2403185b9148249bc2db4033808e007c1a79333232a08dcb03857d027a04348d28645003e0d3c0079333232a08dc023857d027a04343dd960701a20e9c8d287650cea1b8c31c810e803f003c1e78033017603140f5801e806700cc3bf818f1dde00cc21e9693118500ce0c780332c0e1eb43658ea90f5a08cc95a801d18fe581c3658651001e011c9cb9645088a195c35f81f72cd22182019c03301320d9c36583531b5d08c60e08464813300cc0c786711bb20c84007831f008e098433885b523a2026432786490966462420482a10cea08dc3718c628133011c9cb85b5001e49ec52084470d7e0f3c0118375022100ce007818f008e02641b58367045608e411b86c506a600cc9cb8b21029e3cfc00886bd04220f5a04cc18f0ce2376402380990b76128c35e85832d2608c204cc047272e5914338800f031e0a1c59086210d8a0d9411b94cb027a00bc22286bf079e212c6a487cb07a22aa404c8a97086a3c621e8c60517aa2a3a143c6710cb2063c19080470b7659a4b49832519da00742c282318d9603320f9c5c30bb21dac2098d43075a33720c7c0ab105e02ac09881f30a62063c1e8896c82e705cc7e9815f1cc505ce0b181731bd907ce3658d04831f107468440ab8afa011e00781ef008e02ec99d83d30402007e00f9381011e024479f80111da620fa023c0470156195c3bb40ab808e581c36583510f5a2c24055872100c625b2055c0470f5a581c1a88b0904661b2c1a786c5035a003c1a981ef0a5e15e40a7883d10561944052c65709f5011e2d080a5111602942d080ab0efe011cb41800f079e07bc0f980ed002219c4340843d046e04f48d9810f0dbe132482791292c92171c32f872a815702942d0823106d60d9c388823706a608ac28a86710f4215fc00783cf084e02ac0c785f31105063e27d800f079e07bcae785550296063c34382451da607643939052846302941188047808e1c4495a4231814a168411882370ce204f42bf86df2366318a118c00f0f4207cc441857f0dbe07bc1b28c7f256a1b2c00e804d0eee08c4966855e8463003c41041f38642003c0f991e506c6034405f8616814b16840528287001e0d3c23a919501823a44194822b0ac608c2143c0a52d0602942e5828706cd172e2e5822b046e1dec052885d0c9e55ac430cced0b0921762e5822b046e324c05285a110ba08048c6829d20e12176297800f03de1d1c415883c909700443b488be8b9710ec05242878d8a2c8211ec5cb044e11542309106844f3f440ad904c814b16840078227232a4ccc23a822b047208dc58480c101aa1dec0528501047a018c32c423d8a5e08f42438658847b12cc32c4227844e080405f8ced047a08ac11b877b0b09089e11e822b046e324c113802f045608dc3bd82870a61089e11e822b046e324c017877b1096089c99c484b801e08f411c822b046e1d1c41e8c930ef616840f7852f10961b042bc8659048207dc4108c5b088d212e11e8363045608dc64993e31d6908f61b286c5047a1b9a390c6cb193214c211ec365047a080436580bf115908f61b28351278234541b5800f0e4208f441ec3cf03de09143e58af4847b003c1b583650e4214bc1a881ef047a0a84130857901820354280844703ed08f600786cb0e4214bc364883d09f63ae411e878c907b14bc0f7882b83ee100475a47218e425912410c4b31f6a07da20ac4fb079e09143e58a6914d600f4538841522151f2e3e5816d02b637b23e5cf8d02be382a0d6c201244603e406081ac8f4315fc36f8b208b4319242d087768eff551c1b3477d8c1e18141c38d028ed32344302871e83ef0f3c01181f700211c4614e95568be713ec0f78f3f0022039c8858f1d0e2202622d0c5f3045608dc2d0476581a202fc1a0475bab9e4a1c1d1474993ca163c4ef4747ab9e513a0c7c3cf031e1c7401145a18b42324a35ac1d114c11a4e7318451222917ce2f986438c921dda30bc3412d5117ce1b2836b06a2168458445efa08a414c349904c8b973f5c0ad90508413111cae582088b43)) (q (ReplayFast.packedGroup 6 0xa7410080d900da016c03e80990666025c81a40998e721ecc33d8fb2812f17bc822903d26aa412a02dcfd922464384829805b096e42940d891e880db089c25b806d00fa025c23d87970f7a13b40ad85ee812f056c825407d9f9e3ef47c680970c4e0f745ef406d83ee414a01dd397088e19c432c802b0d0216a40c582630f9600ec1b2829b05220c3c0c2810301ad00ee24986810d920d8c1048099007641fc83e84571c3900ee03e803b1c86397c7058e611b7a0bd431380eb248d00ee01d80e301b63b7a01dc03b00da1c2c38687970e2e1f1c04e82f31d3907e61188db303f108f63dc87b6841312ac12041f981561c7c468841d10aa09120fbc15b02da3f64733922303f1011e00f804719a602443c79390808f007c0fb8367026e00e41b282390c92109c9cb822b2c0e173c1048046846302ac38f824508260df2111c881110a21e4906887483f3573c11881a683ef07dc00f86c92722334c1a886cb007207e4119823906c6192424784e50412109c20541f983ee007c364939119a60d44972864b0ce219241048427091e102a0fbc01f0d8a1b2c0fb400780ee25a4003820083e74cec0f98cd283ef57cc96d8cd3080232b201cc01f00724cec1a78cd32c0e2c540f9c1830a32123c2c441a381aa52da01cc01f001e00e4691418f9aae2f2c3348d468073007c23a803881c344ac88d845d1ccd01f688d912308ae399a01cc1a3001e007c0f986490cae09ac01c865300fa10341c783fd01c200fc1e7912b21c20ce41e7818f055e3094301858d1a550386468871f047a1814122407d834607cc00f803900fa003c1e786530c92195cae3826b0672571c324865704d6003c1e780e103b20c0c209910f21a6063e302860f199236a2070c00f079e571c895911101c2104c302877d151d0386612860319ae0e1c539407d803e571c0d181f30c9200e4329800f00fa0912062c5c30bf223a42ed407d8e3e02ac2098769007e450a01cc1f3003e068c324865704d6003c1e7807d018a0e3c20f8339034607cc324801f018a0e3c03e800f079e00fc01c857f099244a201fc3030b1a131c9a584b91a5100e600e841f001e0f3c1fd86df255614ec1fc865704d6098c870911f223600fc14d829d06c643ec7338f6b00720394159840d0c02192432b841f001e0f3c13590e1007e08442f087e910260a7473383f92236063c22b869703ed00fe249818b06b6098c84181f9096212ac791912301c200fc04e82cd0445063e00783cf0c92195c13590e1003a107c36f92ab068e1804143839b04220a440c7837921650e6e84184b109563c8c89182cd09c62fd219ccc750e26163465a8d791aea26ac5fb40c5818a100c00f8095812a160a157c2af1a3d0c0e204949529310a1e6c08d7d1b0a32e45fe85c50605031600783cf003e571c0f981a30c92195c03e826b0ce21804249802f0672101c1b2821105360a7414882870dbe155c1cd80c518ea1c4c68c802309c647cc90a814b0f962aac2178aae8737444488390d3221243c485386270bee353c6804287829e15fc22c40c5879e14ecaf185c10bb603140ec911b097e447a062c7e910261f9c3c084130d4a272c06288c7050d0ce624381f2855f1c545f0407d8c02007c0f98649001e19c403e840d071e0ff411e407d801e007c0f98649048a19c438f86012b8e01f40558403082608f6055871f11a249243f387ff0b1a0ce41d9874319e907de2c6863680fb003c00f81a303e61924338871f11a2170c12286012b8e02ac20984870cae101c1b29249053a1f9c3c087f30b1a0ce403e866327fe134422b8e7483e707dc20283f9047a558c00f95c7001e0254201803103460abc0f983d3079e0b0caa2841507362be463a439b89f6183c3028d5d0736366426e910a882b443c89588250d5253d4a4c840883e7003c122876903e50abe0fb823d003e025401881a3055e192c15e95d522d20304a4e423d803e07dc1fc95c7001e08f43388601080610cc0f98d5718722f2c6a385c927fe58a4a4641f38e3e091446881f30fce1ffc6ab87431a8d0df6055841d0022159c1be4287818a208c67341f7847a007c33881f7084e04dc3d6865883ef07dc2039607050d101e3658e1a83ef19c4203823d006207dc32c83d3ac0e08cc36281ad00ed07de27d81a30ce2007c1fd95c7080e08f400783cf050e581c11987ad0d8a06b40fb84c90afe044c12281d9225107de27d83fb09162dec8f2872d05421cbc0d081f708290a1e3388659047b0074017802b00620c920f8c1f1047a441c230911283e3446414391208347068c324864f0d01068e00f800f1a46068c26a8031251207c43228b210c421b141b395b50d1620a463441f1834600c4944801f0d02007426a800f08ca1a242ae844701a2192c36f80a9040207c496783d30541025604a840119a5068e0d1864f0346145632486808347007c0d18475ad062c843628367026e1e821bec71f0156234420e85070b86177c2934339998a0eb467c41a38ce2068c00f8339084e1dcc2c1433988ca080427d81a3003e571c1be833888cb0304061868886fb1a04ae3857f081611949c8837d19a51196318868088171b2c364840b2722334a1e9c3630355068e0d186510c961a020d1c01f012a334c1fd95c7003a134c00783cf07a6068c2bf96830d120c2c22cc4c912c9107620e8cbc87a7) (ReplayFast.packedGroup 6 0x11041e084448c5729b453b955514e5156e2ad862a8c731b4ca79962929c9143e304850e8c6f198c93346319a7a29c2313cb3b191604a46bc46178ca2188a104c20919cd0ffe1ff8bf50b2a2b4a2f9cb6f08262db21bed1c906f913765048a01141627e426e8a068bdf40e40b28f5c8ae716545aa44d789ae3a542b98e168bbf3e9484544d784f2099c13f8e2c8437135c4f8821b1419176e2ca83028ba34ab44b142378cba08da26ec60f09b9173e20884d0897b144425e45cbab7e46cc0a645c794d6164c3248a688b83087406245ad8b86598ca4f45a1a79a23a40db4567a416513a28bc5170ec50e2e61f8a690716333229cc6d70c0a4f3447494e4818b181406244258cbe1bcc307959e826b10442d6876a825f018c0978425026a14e2057c21d015d0f6e3f387e922e2204c1ed45178a2e1fba2afc64f084e1bda2aed3952aa5155e10e82248a1f143c46345558b3213ba28bc7c90a4d0f6e33183da8a1f55440db43db87b65232285c413082219bc6a58d3f09c61664416422f845e2fbc5fa44eda10a421c22b8e1e89bb138cb1b44db93aa165450b44d7843a55f2264d6bb145d131e2c78a42871f0e3c51943ff8b1a0ffa25fcba1175d12e6606858d17fd0ef63f483bd29fe270a25bd58b1905123e55f8b6e87bf0f7c40a448b8b2627f2243d22305cd120e2c88ae688ff0ad4aa1447b8b1a31aa23accf70b1a33aa22cc1a312490c6e26181aa8577105c18d876d0f3d05fe15d817e88772644afd88f3090510beb598a2e85770aec48e442b928a1cfc3f340af815e4e3a1aac053252604ea107c355041d0b5610c82d4883f171432f963518891056a61929e881f170ca85440b991a1e8c4f0440995022a342078a7080c33514030440798ae3192202c0fb09fd100e2998b0f09b614c2113c5c3044d06ce30381b2841f17441074401800e39aa033c01b00cd018e287806287f7024458842af855e4a3a1f6c67907d907461ec81d087f3207c4ce4325a71a0c92033c02900cd0fc6148872e87bb0d3460d4097a7162bec04b43d38cc64e9a1e8c6f925ce16ea126d06b049a38821cdc1e727850e6633383ee871f163c516437d8b1a2d521bccc5d0b2631aa1b1c4df2a7631121a3c3ab253d0ce6635858d19010cce26785b6864727141f342f5883a091421a88d085e70bfc1a142c3981616345fe42b3969216345a34203a47a080a157c007252d0a76ae8836a850f133c37f424da0d638cc1328e4e8483001c6434239800e59c211bcafd271d080e10192d2846719fc33e80d684630d341cc422f8b1e16345f6422b800e2582113c6d904a2181c45d94608447001c12e945d247d07ce28491a881b72b0c56340cd81a2034c1e389a8800f07cc9999195069e581c99d80070dba036c8d2810d019a4f8cb5f42098b1a33ca0f9c00f01b6001ca688946827343fc26b8eac81b7192406d41318cba242206dc139069e581c8ca80db045604c423f41398272001a0d6c30d03e504e609880db001e04e411996070ca21b2c3628351035a07e415082e306462c041e693652bd104e6098813882e35834342413182e2036e00380db232a08dc11586dd0d8e1f5206dc0db000d031621a80c481b7534409887772392036a098c0db001e1d6206dc0db001e082433894d1231e1b74098857f0a1a051475a80312a724f8c0fc83630cb206b41508df70df10826007867129a2463c36e81310afe4ce4578965f289d04e6338954881b7328400780db29a2463c36e857f02631d4c56a40db841204c409c86dd01b50826338850d23ae0da499c82370855080628b8790831b0634b40800283f3098497e8d5283ef45d412686fa81cf0f34580403d81ce00f20f9d4af0b09036e9c380da8383170c2fd4197966e1d120b8d38d2b52334c018801d0649058e2c68cbe82b7330c2c68cb88207327c2c68c9a81d7164c65940db832e2cca063c0d1057e5b4204ec7570d310266ae787bb03920e8a04bd5bb01ad02561d096d107a9023e732910f08c64482036c06d1a9101f603e8dd702da3d5a03ec16702ca382a036c06d1cb61174883406d88d2113c72e406194d6142c538405b83820f8a01dc03b02ca056c7a1403b9eae055c7c6403982e2058c7c64033807200cc3494039a20e396c22d910c8067119c2268e5c80571c7c20980aa803f11e498c4007803e001c01586450ca255b2015c0070c9e00e400f80070c8a00ac11c8233007600cc108800f079e188459084390d861b141b3811f046202546a884270b761a8ca2c87cb00c2352407083d115522aac3348aae808f11a4237910a80774e5c01c402b8876001e003834f232a08ac00f960708fe001c0f9801e8047355452c4007803e00e40038cd32a46047c0148017011e24049c09541019202ec023800f079e110c1008671272e10b402d802b0cae0424011822e8057031c05d80290c2e196410893ad044616d40b94007808e19c428c80070f5a389a003c5190ce2007401880470056001c1198e268057011c338801f026e146404a95bb0076581c11986570d8a109c0d6802a80b71c7c46882450c0a07e2015c5190056101c245832f05421cbc0cf85848077003c023867100724e5c08f801f026e18040fc802f0a3256ec0a683f1003a00c434083cf0b52062c13182c30cb2124c24395fb0b12111c0cf819b0fca00ec14f829722fa))) (q (q (ReplayFast.packedGroup 6 0x15ac56287570c221cb22b5c7770b8e273c2b587370a36065c32b83ff0c9e2ca40038adf0aae2cc218ec6d5076e0c722e3c6530eed15ae2b585c68a3717bc56f851b070a003c39b45ef8702146e3bb851b0ca6273a28dcac5000e2b7c28d8b290eee1b743248b270cae17141ff821d0bde1cdc9da8b312a2e200c1588af28bdf2b1400385c786fe2b7a2b5c007070a2b1228dc64f0eed048e28d8a6b160e048c62041cf839e1ad204ec795106a1c24a479587013a140a118c2ad04624c34482450985ce0e1c1c4800f16e1139e4ff82e7070a003c52d41b9894206e427d9299084e59649f0934889c3038c8f444b5952e2a6453e8a891536120620984df09a110de9b388cc882f0d3c25a43bd8e22226a192ca3b06fe2992173c2e707020e2451842e796ae0e0c4ff42bb8a5e57920eec2bb05ce07747fc42e7889e11547ef42bb9fde3fa42308fda84af1a4ca9e84452d0e00bc0a7842084a732043018c7a840f095c1038094847708ec6248603188d08ee3078609190908566338c6b0c1231020fdc60f0c0a323a0e9cc37146e074c63e41f38a5210b2054c01b2cf5010e48587a88027191c125400b8eda003c054800b071a004c5a883891455004e00786010c3e046c623800f0ede3124331877110221a6418887e70ec61034a3e8a2b03e61d140a38013188a1d4456d859528ce3102009c043001e312433186970b8623d42b581fb2a7616342cc95550aaa105c3788833086e19243cc85090fee004c2fd41f3a72e47244e340a981521d149cb91c907061cf20e0c383070227e2054c38d0eda002c1c1860106920e0405481c114e627e4537861f0afa046c5388a6b14f2170c283877283830e0c539838107060f640e081f30c3e27e20f9c11b14f107061c08601038227e430f8a708383170c36d838106921664aaa86630ee215543b9882d10661f9c408850709c2139c3fb876328fa1a640e0821d0442094c15d40a98152463c1c6800b07020d241c1853b0c02216c5398a7910be27e4331862b0c3e20c441a8a710fd21c242e185550ec651f40fd8773086e0854110850703e502a637386c3231e0e340058381070618040548a7314f227e430f853114e21034116c7710fce1d8a054c38314d61db40548d2b2d562c32054c38d00160e0c1a48381231e141c53c85930c021dcc2e185c90152187c5be8649171102a668586491a61002e1c6800b015220c41c186e50dbe1d1436786c314e60d24116843914de163c534865314e2195c30183bd142508b65358507103a17242e38a748153002c3b686e50dbe21441c6838314e629e4315948d14de0eac995843910cd002e3b686e50dbe1d1436086c50d861bac428800f071a313c6248a2b0cc60e240a38b510016311c1738481047608b405491710ffe52341db8c19298e27041928120815308b411d800f0caa21446278c490cc620442f78adb0c36194c8d080a9187e3aac188869b06c6079c21c95e68bdf16442ca8c4508723102240c6470bda1a043298fa90902175c2f742e78eda003c515838916a219545e18745028e0e346278c490cc6084432385ed00961a043299169090216149058f4d1f8a05949de819d1f35002e0078a2b07122d444288c4f1892198c30187710fce2044a3e869904220c4415496232446002c1738bc28edb1db44de47718cc61b548b887f30ee252323b9c6630daa202492e88332c491dc61b981c08edf313ca868dd08edb001c3b68387070a27e23b6c00700822db211fc23f08791da609b8d168eb34b6c25185b68e03171410e836126c21c043b843b58afa4d241da933c871b29dc1c18c4d000e003c5c5838d19b110ae334842a8e8b1d643a28c428ecb0edc14c4759870629b23abc6112ac11d160038b81001e0e1466842f3aae20bca33cc6790e89114e58592f508da114c710475393e60e14514474599fa2dd418a8bda8beb143499f8af7298e4c7c2fa473f9b723bfc22b8f02851709d41458e2e80ff072c03f921b007507460d581a7021a59320e7caff03a2073c679407f810201fc05f801902950b060a8814f017e4b120b0cb15058105760ae81611c291ce685383771f951cbe19b92cd09391b26364844f08d2383a125c1ff0496001ca2842d1855a0b4499795848e5b4edcb4e472b843a4afa23cc4790b111c9e10e834b0b8a05d428696a10eea1e12123c04f05ca091a389c0c1017e0f3218cc71306322842390c1c329050d0e068834286330c641898a228e2f1c5c18c831517ad1c5e5fe831319d51c5603295dc8e270c541898a648e231dbc3ee4343817e0d0a047c017004e04f2023c08f008e39842308e5a8e1b2d8c5b5470b895e16fa37dc00726fe0254184930a8d93415422e8e0c8d8f11bc22a8e5c8c270e1c5a045bd888e5a1c2de44b5812a0bfc985427b896a0344363427784f6185413b86131b4917ce2f98b7484f709dc13d8bb88d8f03f41a146bf810203ecb0b46bd81824af2354ca910aca2a6a353c5cd2c8646f2352c14716e11a4e223844501865802345ca79156a10d454e425984b24c52343d36f0df119fe26786888cfb5744697467b82d615c433182f88cf319e41898c0e8cf32d2c18b8bb28ce328244f8831713ed05c60b893148cd73a1471a845708c644c2114c22905cd18e62cc86388bf71b5c2fd85fd086a493224dc6d10935199e2cc95128783) (ReplayFast.packedGroup 6 0x409404d9343058e48d495640b7a406540c84082c7016e1f12159d27b06ee3f4a13fc23901062c5c13f82ab867a0b8421e427f8d5e1baa13cd343029d08e60b18083045f48ac4b241c9a4f625920e2d33302c6516c0e28163010625920e2c1c526864ab20b1d18f2ae20f3c0b1919500ea4ccc029834f03460eac04191ef0e2a4a1c0768b17141608bc11c8a0914164a545028663039108e610886eb140a180430e8a03056e10ac503422f82c6463c1e791952666014cab891ef250e0d3c38a80ed010601d458b8a0b012a0c340e4822f1412281433482378c8a281a117c663140907268658377200101d603a841682c7463cab880810106058c17f8b17169d058e8c783d5288608ba041d18f010655c4b468309046e0f5400d91ef0391020ea2e843d28ba517c041937f231e56ac13c90db0472590c894864b02c619445de42798106463c386825d26fe550a11ccb3f06fe2d02041d45f01060a1413f945d20f1020e0418e5504f251747124237879e472c8ca41c9839208be0e180ed043354843a941978b9219a40cb4217ab9e55a42c24209943a28d410b8a0283af582c4354197855a0d343b2418f87de0fac17f833e82c7198c32f8bb6827b0e7cae44131895e04249a6406f80de485c93e41038c8245d2075c13f027a014c8ca40bd88b6150c930869081271d040eb403f8aa65bf200fc0eb0c9e065c00f82c704322c5405e803f06fe307419c8121285a1e1c40282b119fd00fe05e8197003e0b1c10c8b15007e040c23a8131031e024c1c082ad10a2440c300861f1726082410e8236817b065c00f82c704322c54075803f000e02f40818475031e440c0b18653172502f60038197003e0b1c10c8b15007e0e141618b9d173e0d341d682ad045e12fc05e939a81270d340cb801f058e086458a803f198e063c2858092843319240754209807e08220c7c03f19d104c601f96b481d700fc66f80eb070a2d92075c00719b600fc1bf8cde81270ab4117403f807e0aac049864f0c9200fc007812106720d340758093003e0ab41c98787100a00fca9b8cfe81d7024c01f83ab076e0fac1f484b70dba1692049c03f032e007c16380930a26003c60e4093832e007c1638b7f01d6336c58a969f0306224c1a783bf0c8e08e48d5403f832e007c163803f0126194c3238b1501d5024e01f80930696193400f86530c8e30e46ab8d47055a0aca049c34b007e007c32986471a8e0ab436e864d18721bf45e583ab026100fe0cb801f058e00fc51c851301260d2c0c78197003e0b1c51c85130126192410c82ad0c9e31d469282b3876e08be32f839305321e2435b88390f29063e0cb801f058e28e428980930c92086415686dd031e0d1c37e42199b2216346ba418f832e007c51c82c70a26024c3278c750c921e1c402954f0b1a35d415695371ae5056e1a5821d271e0ab431e87e706221e04b4d83e8807f065c00f82c70432162c01f8b7f0692056c61c8645136603ac0c783ab076e355c1f691bc831f351c2e2801f043a0ab494f82990f0a4ed436e818e82b7180c5e5403f803e087416381970a261924327815b069608bc2e282ad05660eac94f82990f0a4ed436e803e8567193c324960f056508be6f08603045d056e0ad8603196e163466042c396d216345b342b3803e0874168865b237a00fa10cc2190c92191461c81970c92007c10e938d07022d9430d8bcb044a355c36e824fa58e24c210cc01f043a0b1c0cb8b150432351c075938f055a18f43f383110f02105210cc01f043a0864117938f0fe21de41278383151d093e2c6834906c2049c550422f9af616346cb42198c9e0acc00f821d128a1f9c2e1864f032e0b1c58a861b043237841128d290dba21449cf89312bf61414a734219803e08744a287e70f0208640ad834b055a18f4b1383928433007c10e89450fe21de43f387ff0b860ac41a494e707060d842908a4482c70c5410c86110c79024e0b18cb4803f065c117801f00e2093c1ff849b000e2f141a5861b0ca646fc2b582c317ba180c9c686d90126089446284b90a0a1b74afd89308127065c117801f00e2093c1ff849b000e2f141a58bdd0ca646fc2b582c30c92146c110809309720fd49cd40938db2197430185c5076e341c8ed86f30a061fa440e8833106a17643fb87090126121a24dc24f045e194c2b582b2890f147c3da42b38c46555a127c657045f007c0cb822f112e355c1278b6507020aae0078cda849f194461c864b1a8e197c36a8655147217141ec826321560cb45e583ab0c0610ac24d809d0bde084412782ab090e0a8200fc2b3003e001c5e2837f17b10ace00f8bd9070a0aca1fac3f527ba05c2289c6491629007e2e38657003e2d941c28cde81d7144c0758cb08a271634657401f8cae30e432b801f2a89142e1db83b30205007e32b864b0c561a0401f80071a8e336c6ab8bcb09f61b541a485c90c12142c2898655147216b427192db0cde007a285cbcb0caa182451c84270a1658d489e84e30bf518ae3258007032e195c05e8d471872336c5e5865506921b6432e85c91472180c08d96350bf616342878d3e8bf735046f18d4c8bdf1714a4786b90531171e328856b8c9e08ba28dcc090b1a2fea1ffcbd10b1a2f4a0cbc777032e193c594419787fe146c0cb87770cbe192459343ff8b8e273c3bb8643164e195c1ff864f1652)) (q (ReplayFast.packedGroup 6 0x320c5198387186631f464086630dca1b7c6378147001610d43048ca31fde4dbc803417b838607b4b16867482af00ac003815714020e140078a5c82af001c01583870712003c5b940e189c618da023c4e30c1e568a015c02b008e01b437289e901c2279c2e189dd0c0a4bc44f184350d9e10e44f08de3042e0f041b88fee81c3194c036802b0872102a023c06d005610e42058657087201b4023864f0b2a2a42023c04700da038421c86e50d9e4bc40bd81570b2a2a3a0bdc5951511055e346800b10a2165450b8a930cc617043298a8c81c310e4036802b085d011e37286c508724bc4428806d0056001c00786490c9e002c0ab83cf002205ec200804701c105eeb28968701c1055e8ca9333234a043407540e18d02176c0704131896a2a72036d2f100d902466528ec680db00ac21c806d001e04fc1c183890122002c0918b5115b61944677864f1786488c40c8c3e81230e0c015843900da003c0488ae10b2a3182048c43900da003c1c181470122319c21a806d001e10e4633802b027e0f0410b8f471fde181410a864d11f102461c1802b00da003c04884350147165457340918a0e051c015843900da003c37585610dca1b3c04883830d8621442a587cd0f0616542c98aed15ba223c2c2843b02ea488456b409187120e0c2b98abc80db00ac21c804b000e0e1c1c4848e80970e0c1c38ad90b2a30ba015c0a30eda028c03680c10096468497880d102a20ba40ab84470dd600ac2da8439031616a404881311e7e05ec0038223070e0e245bb8609035e1a8c5bc417bab5248ca098c5a90316028c978815700561bac2da844700da0ba406881510182012c8d0809108722144098835b0472182419284f50ca25a64af3413181824684068815103f604c45308a37070a001c50241318f3a0ba40c585a90c121834302813103aa10d40da905b1cf63fb40d8817b06ee19b485f830b22b107ee27380071461075651e8007141506d630682e90b3e16740bd8e0f23d203a4727830105fa07520bdc55109c21b24b3f8ee2826321fc326887281231e7442888bf02f60e141bf8131000e139c5058a05108602420bdc79d14ce296c42b809114c104c63ce8a31147a28dc4268091886a1efc8ab905d036a1674270404b81461b94362836500960ebc5a7404b8dca1b141b281570dd600ac2da843900960914154404b81461b94362836525e201b406881510d820bfc19482fd0016012c2f6804303f608ba036c1570146214497886eb087200ac372825b088e1b1436185b5026202440bd80bf020203ec27c89590cea0a8c75e800b021a04cc1b28e5704f21c342c1893b00d905ee0ab80a300561bac2da86e50262573c048885125e210e412d84470d8a035c084817b050606aca2c828f001621041a08653095619d413b806d117e0042147c8510d620a3c33a8ebd1cae0774386806c8507488c0cf84af06ce13fc35882a28263069c17780f50261096e2da83d5079e55c40bd825b12a5028e8ee828326561d4417f938b03ce055c080891711e6035c1988bad038e028c27f4283a6561d449c581e702ae186c6258b03038e47740d384af073509fe40780978d86025a13cc09505b651440ff8647057d055e0ab84cb13321b920abc0c301aa214413f86e526561b140ab809522d209e48c880810036527416c8283057d09e6372827f2656214406a86c502ae02548b480c304f20a0ca228ec1054909e6372827f2656214406a86c502ae0a8c99995df0b75055e13f932b01a64bc40a888510186035413c81571d7a19d472b870d03ba07c4023d53d008d07765b6838713f1055e37286c1265610e497888510d2620a44ae840102ae0772151cebd0cea56b213cc6e501aa09fc99580d30b76511c00386c125e2054421c88510186077415183c102af4cac37b8279234220a42f681568547030c06a828f06821954218428f8c9e193421341dd8016193c326842703b909fe42891dd0345091691181d0805721440158245079e0cc43a8895312ed091601586e50d8a214486782450ea2079c47980f32bb10916867845901a25662015c6e50d8a5654995802b25e2111c13f8851048a00440f8804113f22954003899284ff175c2dd4245a65600ac978844710a209fc0a4823d083a234412284351d463ebc6ed427f8dca21b42dd41f1851e1b1c889845d1cc100ae21c92230056480490d800703a100ae91186e50d8a2144af681f1079e2574015423986fe29820f8c27f1aed07764c9838b048a55fc66a8ccf1f95055e0ee81f102ae234438f8605047100ae91195ed25e24a9c3728439088e1b0436188510356464c93a801d0bda160c4dc800b03ba07c413c841d0056055c33b427fa4464b0c0d581a9037e03dc8c992750036158c1518871172d09e61e7801103e108e67c18f7d089625747ba41fb8c0a07ec307837f1a0508be3e08609199508060a5811504010726026810d033e04ea0e2c64f1475058e15685ee825b1324517887d2d5d02de32a8a3481370cec91a88b2810707140b18083231e09fc38690ad0566463c0e2827f0e1a058c11c8e630106413c0b6809b025a09e44b2409b82c6020c8c781c504fe1c3404d822f1cc5026e0b18083231e071413f870d215a026c159904913ed026e0b18083039209fc8c781c50e1a058c1ad8083215a413c05b8965231e1c340b18f1f25c6) (q (ReplayFast.packedGroup 6 0x7c0db91c918dd08be6378c7d0cba3114304843522b63ed475a801e83af075c310815683d7181ca3088e919c5075e5ac81bb871228ca09cd3890fda574a08cc3190ce10446921919481b3187c0ab40cd81b2033461040d9800e2da400780d8820f14c400f40f18ec61fa440987e722e2198ca4684d1293650a41dc869881b30e1464f40cd8706292205cd6452375025ea49869880f705f40cd85f0806f36fc2278dc0804700dc2dd93150d46033c01b960d0b764e34a41960502e203340c2809700f60f0c05c80d701f6191c36e95bf10a23cfc3118007013e0dfc01140cd838e21dcb3440b9806e16ecb0286c10492033203dc0370b764c5426780370b76025c05c86450c9201eca41871309fd01ee03d969301b2143407540d98172092403d8ca10dba1b3205cc0370b7602e4a6a84f1019a1b0c4c440cdac161a1437c40b9806e16ec36e86f9099e229c01b86fd2c161be40e383fb0d0901ee36e86fd012e01ec0e3818305ed01ee01b85bb0df2133cb0586fd012e01ec1e882430e26161c37c80372c1616ec267807b07a212244c2407b8c8a53544534037a71a00dc03d819b0b0a161c361914d03ad01ee01b9693012e1b74067872101d60bda01bd38d045e00dc2ff80cf10360f0c98a94831c2616d402e811b01ee1a842af4037a90608bc0668097271a1bb42d481c303d6030c06c81e501fe03dc07887131942531c0a586dd019e0f0c98a8e1302e2046c3ce86250c92092432584270d9a1bdc09c81110cd6188c9998263006e0e7c3208586806f06ec01b85810ce601ec05c84f30976144479790e505962b3205cc6730b461f5c3ed873101720bac80b873f020e3d8a03dc1bb098a151c2d192d10fb20bac3d390e50d2a115c72240378fca45142d187d90fae1f6c38787b301720bb417581190e7e4394b1f827d006e43a403d8e4883d7070c04b938d262a017418684d3049a0f32066c097271a03f40669365038621c412886f927b207aa128c1c3012e134c126d46303d5033607e86fd0dfe1b0c180858309a60332117c21b012e08bc2c38583037e1b0c17b960b0df2060c3238a410d0908be98a821b09a65834988421987122d3a066d38d002a0174a754097a71a086404b89132905025e98a80972d3e033405f95f9018208642dd84f9262103360668219064503362dd8219271a1aac08089350f62033204bc5bb045e48a437e86ff0602040404b422f8b7608644b589c484335a7c06a80c301a608642dd84cb050e133c13f95f88433034cb4f81e710c5071682e905708a238520bbcab90cba2ad204fc12d1456027c3298a34813f06cc09681c50c1e027a096c1b310a205dc51a81b3025a180404f8a3b0c4208620bbc1771476086c1c74177836621440bb81b32d3e187c10c41778bce28b451584df0c3e06cc1178177043209342cb884713ad09360d986a7078e0f1451b8a2b13e61b745188e13086a203c85d96510d6609320bbca2d045e28ac26f8a370c3e27cc30081b3237a196c0bb8a310dae045c3fb88150d3a0c5432a8a0c82ef05dc0d9422f8c3e27cc1288a36836728dc12d91c9147a1b44515822f147606cc51984e32c9e18da0d9ca2b04b608bc51d8a3d0afa06cc51a8a3705061b0c36f85311462103413b428391e2096a13cc60f0cc6103caa886968367096c11781b31475096e517825b2d5d09de30788ca84b7096c5178a310a0e28ac5188649146e28f41178a3b0da604840da81b70b921fd41b6881c84b7007c2bd8758845f193cb58864f145a28ac51e858f1466086c51a8a370da2170c3b586050afa47243f38a310fe610d4b4185fd04a227ca0d9c57d036614347cb41b38d1a02de2cd850d2971027e09680b70c9228a409081b3146628ac2c889d70cae027c5068a272a3a50b43c08810836704845148a370cae28344d28a27079206ca05bca37145628a43028a2d0ed61fa440980b7147628b42c7859314661ba451740b789be45b405b8a0c825b28ac0968a3683ab1924090412d8dba181412d812d145a10443b586e70fde15843d7858f22ca28cc9cb8a30825b07540968a0c83ab096c117864914660b1c302812103aa289c2c88b1513ad08be12d884f078628c43248121036e1fd43f49487045d04b609686571459096e0e2812d145908be0678a2e8367033c217412d825a163c0678a3281df06cc4749248816f02dc51e8a370dba137c32a8a35082218fc07740b7845e183c05b422f89be195451a841109d208563258120817b44747eb8e651e42446405e912681d31b44334821481c7038c70780e91c9d038e07280e3208d048e09182f9086a5a8a10dc61d005508562e4855b0bf1082610d820883f7197c04e41f5855a0d3436c85c90cba0ac4a7d829883ab0ac4a5488c68363464c90081f4835f5914ab48536823b5914ab4811c82af00ac428815723c60e0c1c086e5154e280455086c514de06bc1d583b714920e841d194e322d2573c5528609008506be0158157070621445538aa1035e29bc37286df152a1b3c0d88aa3036a2a943288a1b0b82193454f41b5a91a58a40db41b182ae0e0c0158aa114de21445538645154a523430488350e120f4c3248a7e835f198c3348aa50c8a2a8a0abc157005628cc1c38c3307122d640d78cef0dca1b7c637814718fa31149538693086a3fbc302864d18f506be015885102ae) (ReplayFast.packedGroup 6 0x463c28e96ab1721048e37386c5023e0d9c0de8123024a0364b5586e70d8a047c1b385951579049609182bf037a5aac37386c5023e0d9c37596830c3e04945758adb15ca104c13b4123857e141c0de96ab0a3a1b9c362811f06ce1bac30086cf231e4d0c1a48129024e0e0406796830c3e279c33d81230b86497a15fc1bd2d564d0c15f8129024e278a15fc1bd2d561b9c362811f06ce4d0c5708125824a027a15bc38104850aceb55801e8563047c99f40db8046036a154c1dd071a0c54ab342a387120e1453240db90a20a2c00380db0c4509ce151826d04e637aa151cde7050a3eaa075c10d25b2066c07540db81b635fc00f40db801e214400386a70516100406d85e7000e135c32a833c81b7001c32980da85331b84b7e428f80ae0aba145c8510d424c52143c533003d08de16f92d6845f003c10ac381013d03865268215148603843278a50842b08542c780cc81c308dc10a80cd045e294c0708599148e09fe2bc801e81c308bc5298215019a010436880e0846f08dc04f8349042a033400f858f1486195c286933d267e3e5c3248a0f081a047c5259361149d085613f8653046e027c13f8287149e0a2c5228041045e294c10a8a4b0b8a104c9e687ef0f920a3c2b0857b148e1b4c6f1850706ba149a147c22f14a61d64523853914990a2e1178a530afa4cf49a485770846047c5238a4b0da606bc1a48700850f192413fca4304fe164c522857d12d909fe0208647148608bc5298215149e0a1c525821b14a210644098593100209fc5224287845e294c10a84112796164c3f38a450ffe09fe2868743149908be1178023019908de003800f046e033a117c22f0b22276211bc385147d08be1178a4f0c92131a117ca4d0dba08bc52392db1f6a32b2117c22f1496194c263422f845e0104327850f14a108be52181350081085610a8a4b00822934304864d14a108565268605008108262c7859113bd070600380ce8377055c1c0861f019d06be32b813882eb183c0d7948c827304e49cb8a188273010409c8a230c1e05d450b84130a0e164c2ca8a1513aa0f240118a0f144a0d2c3698dad0c9228820bac0410272288c307857d143e05d43f39249081a4cf20bac60f0fe6103c0118a24827300ac3108381019d0106117838d0082191453a40418272010400781c1013d010609c8041019d04e6003809f001606ec10a8b212d0618840a48a7914e61b0c36f834902ae00ac32885c50cd21d142bf8a13079608743ba8832819f058c0ad8a0b0506033c4fd858f140215f42fa40cf82b6282c14180cf02b6282c14186dd02c6027c05b8a03140216444e980710cae14344fa89f1041219241a58a070b8a1dd43c288030271056e0b180b71406056c325820902ea090c4838a0482eb19140adc0b71406281c0ba89f502b609fc11b8a0482b702dc0b186ed02b6281c143820913e2027c1a48a03076a1372143c0b71406171432b865113f6090c8fc963503b905d605b8a030b8a1b5437683b7050e27c4328824323f21e54418878310020fdc1ca86290a0a05d423c4287832e28120adc163013e02dc50189fd1c56007c2c989fb079227d432b89f1169e00ac324860102b6281a141c023003d058e0b18283051621143b4801e82c7008c143828f001e27dc14580b714060a0c1e489f5140e282c8fc86570762058c4f8428f8c920a2e4fd95e113f60a2c1414287850e0a0c32789fb0517164c4fe857d2c710a1e500864f050d0a0e71589d3050602dc2c882f1140102de05b865313f502de245828b092615f4145821b016d0a2e5008653050f163c4fd42378c9e27ec2c9859713fa274c286857d267a58e4011840d013e194450589f10e561f9c3ff8743046d0a0e4e985970c9e27ea13fcacf0c9e036a0e2c6c9038909f61b985fc83e70ff40f941358c0a04d2033c02d00cd096e2b086ea84a7001c5b84251809a372a126c60922c909260af8e9884872824121838716f1090e5048383001e2d7a117c68d001507760ee800f09290856a74811a83af0a2c7328273216106f628e801e8377193400541498376052462341bb800e003c5c2838519a905261c18a70813b02740a486511901052604e8215013a052432a8c7a82931a342ea85c502ce31bc0dd81bd18aa075c64186dd013e38240a38c4506c613ec208856d0c323fd47ef8069098605220ebc1bd083e31520dec657013906ee2ea868d04a631f20d7c5c30cc620c441988350fd21fdc384876327fe112c34b409d83762d640ab861f013a059e8e4801e813b055c6228c7b035e1b8c2b0809f18fa170c0eb8c810c1231bc21a814704861a1c413809d081a130c2ec8f470fde059c0de409d813a3f6c208822e8487311463e8c7b0b86075c640809d1906198cb1a822f8c9231520d7c09f18fa075c640918f2686320c6378277086a007c2b68147081a095c0d78fea81b30e2404f409d83ae320404e8b5918fa182c06c81211792125c3fb88152ac103660eb8c810242197463e409d81b231ec13181d719022f240908c7d0cba094c36c824319061a0418e801f0a1a31142d68249186602748e483ab07d231bc1e0822f053e10d413b84631cfd09261d9855c8487075c06c8c7d04a632040908c7b1792090c61988db1026205424c87f718aa0fd463781b71889090e36e81d7190204845e49517188a033415888030fee))))) (q (q (q (ReplayFast.packedGroup 6 0x10d42b4914b09f612842c14033895613ea013c0272d564d0c017953d06b603148c7805700aa591409d802d00663fac1ba8377222a4bf485e40579ef600ce1c1868a804f5aac017835b0dce1b0c375918f2686009c2f480571a4e1394201813b0cae00b4b3a40278dce1b0c375868d06b600bc01986232d564d0ca9e918f1a4e02e42728b0f0806195c12885b92d560d6c09d810d004e00b40c886012402028c8b4829525fa0e9432480af160a300c2b68bea815f27bc0708a25155e02bc55c40a383c21a341508b0309e20ccc324800b07ae0e0c0bb40338bca1baa017c6e70d8600bc2d48106805f1b9c361810706b61bac373805907020e0c019802f018a1b0c8c793432d5614c405140a586ee1aec2a740a387061a34005835b027e033c95381bb0d260a5c0518435152e04c4483821d035d028e7af83771e8d00ce01780c50dce1b0c8c793430a62007cb55813f0d26349c3458f7a805f1a340058059018a1b9c36186eb231e4d0c05280a30cca198c32e8033088a5a1c2238091005e0074069846b029a0ddc21093f30a6a349a019c00b01460494071812306e617dc01996b902163db43a78f7a81c70f648b481b105220a54072868b1c42393c7238ddb0eaa4b7c07140e5852a0a4409c910108b6114407290e70eaa42220d8c6230c8e2efa09cc291052a4404072813908ce438c3aa9084827343b43aa908e824b002c1ec8125024645a434581cb036243b47f583750066173414882950272423a0e5c00b1be2376c1ba803325fa006c01693f2836345a4233845b21c63f6c1ba80330b9a0a4414a908502730b24880412586ee17dc7f58df108ce3f6a091c9ed0a92119c22d90b4814b002c06286e70d86463c9a1936f08ca044c33f84cf061a0c04185850107ce00ccb55853106ea0dcc09f85d71e81028e05180a522aa45042288e8e814b029489a845b1ce9029622684671cfd028e2229687088e024401780d308d605341bb8fe72002117c7fd4091888a111c018934480b31b9c36180a3020e024437580a500b2188409286eb00b21874310840d01220314300812307020242092c3811699048e0918bb080b31bac21f80a5081a028c04880c50dd6180437386cf231e4d0c131861f024a01646c38da51b4e05242cc84e30b1e568c6ac86491b45016602c89c3279630442c7864917e1016624f87e70fde1fa48b887af1026049c10e82211826300460a8be70ad2489c1e584e308ee0e0c1dd869f00b211ca093c7f10ef251aa092cd8f180e048e1a4821d2ca9029620680a30dce1b3c375918f26860494b41861f00e642ac0e583ab027202946cd8d991a5610943258d96814b1b9c05181252d0602949a1918f00e642ac1d58127018a1b0c14381b109c63e042b4856f024506c669b81b10e890a1e6c58dab036316349138599106e1f8c0d8933f1af906c60e581b10a66346a0d8c5690e4504e66c78d871b4a369c0a492270b3215a441b87e30e45049e092807321560eac19686eb0c3e5a0c20680a30c021b9c36786c3231e4d0c90086572532192c6e98211027206c46a881268363366c6cc8d8f2b0e365a09ccd8d1b0e1d146c484251b15049e58c85e10fce45c491394fc824b195430b86ea80f7060c03d40a381220d6c37386c32d56028c09286570caa100a092c1250dce1b0c05184e50a620154b55809106b61bac9a1813b005a59d4093861f2a7a100c2dc81b1050e04e41c18aa882730acc1c1813885670874229800a850f028c37386c30dd6049cb55809106b6187c2018193895614c2093c6e70d86028c29886eb087e049637386c301465aac048835b0dd61874327840281475aac04886eb0146187c0938595050d028eb55809106b61b9c3679343024a2ce458d85950146195c5968b3d0e0e1492092d6ab01221bac300819301225aac37386c5219e1b0c58d843b0249064e5928d73196e028c6bd80af17f2195c58d40a38c922c6a048c00f0146319c05c8091189102e69a18ca4812302e415982c30146319c37386c309ca14c402a96ab15ce4d0c04f813b0806051c2b6810d0cae3e241288193012102e616180a318ce1b9c36184e505661bac9a1861f18922d7435f80b9013d0b0e007809d05860b2e2c78c58858f163c04e42c3801e0274159918f192216640518c670dce1b3c3618f9718923214324864f0242011c64742b3a68631cc158c007174a0e2454c40a3801e028cb55858d01390a1e1c08ac8824f0e045cd40c58562031437386c5023e0d9c15982f8824714cc6b140c58dce1b1408f83670dd64d0c09180c5024e18841588b9507023182093d343018a048c37386c5023e0d9c37586c3231e14cc6308d67024e187c1c08b94824f35943a286231ac205d41d590ab0aae2fca062c123023e1bac09396830c3e031400586e70d8a0d9c8c7933f18da31ac632950904f2532404e40c5823e1b9c361828706be0e0c09396830dd6002c08f86e70d8614ccb55861f02461b141b386cf231e278433d80c527a904a6a84800a824f048c37386c5023e0d9c3618533024a03645aa412587060e044fe4123a31e048c0928129037a5aac09383811595049e08f8123024a04a409382c3037a5aac1a4851d0dce1b141b386eb0c021b3c8c7861f1626189c2e18de28587463c9a18a9c824b1474092801e857f188c375412582461b9c362811f06ce) (ReplayFast.packedGroup 6 0x10d41568fbf20ee19f204bcc7318f22f1c0cb8c1e80b3194458a931b2c5e538a02bc057005e0e0c023858f0c9e316202bc02f0b32051c1c180470246191409086510c42096c59086cf0b5253cc41987cf0a9a164421a8bc315b6065c4d98c188097048c1c180470c42096c59086dd0dbe1b3c0178387186e30c461e81470b3230ac21a858f0a9a30b43e887d30ca61fe441b8c350dea18142e1827c808f002c025802f07060e1c0238c3b0b1a30bc8e48c31186e143c0ea404b805e0e0c1c38725008f048c0178383008e187c3b388510dbe194c025800b00ae025ca84805918b1025e09c8647024101662c7802e80af163c629404b805e0e0ca994047870600bc0238c89191e002c0258c5d026a164c63b91c918d5012e1c1804b0dba002c0239517184e323c01786490242015c63b8e131c12051c21a8657179a07dc02c4057a39211ea025c00b005e0e0c0238c8f00ae049463b8c890c0a04d431c81d518b9011e1c18047190a012c645809718e21b7c0654097825200ba025c383008e321401786dd001604947098e0918e2051c04b4047805e16a40b3802f02460e0c02386dd001621443009517004e16a42bf8e131c12012c30d80a511fe31cc49885450b86307c090865d03ea58d45e3865718a502961c1800b005e051c04b8383005e04ac32482ca812f138c2d484350a1e3fa4090864909f5012e1c1802f0016025c0258ae7026a143c0ea8adc812f00bc1c1859115c1011e0988047001600bc1c184e30b1a02948e48097192231e409c81350242192462f4097812e120a052cc6718da025e33187712abd011e0988383005e0294090800b0b1a011c8e48c67012e31b2023c1390daa025c023859918e504e6648850f18f104c61c1823a814b0e0c324802f0b52002ca9d84fb0b1a04c409c858f014904e66398c790b9e314a098c3830c9200bc2d4853b028e04741e08fe9086a0b1c62c412387060e24091824303ba00bc271812516ae04c45ae8b5b03ba09e4311885116c104c63238b5d0a1e0482092c02f0b52059a091c389070600bc3268b5b02460df4284412396ba077409a864f16a501661568fbe80971644017c383071200bc5ae8383013a4e5c1c4802f16ae0864013857d16aa141c0ee85610db6051c21a854b0fa21fe42c98b530c92048432781b7048500be0ab8601070602749cb83870c42187c0058059005e30d4618856d086a051c0918c2f0096164c42a8c2d069a0f2460b41238afa329412b8fea805f00bc3248383013a009c2be81570dc60164310800b0c3e4e5c20383790246545c0928c6118a6120463c4125826231440928c6c8263104c2c9827718bd048e1c1809d0afa158402c81570c42002c300939706f2048c630859318a5048e098812318a104c642a859307b900be1c1809d004e15f40ab80590c42002c30f8601272e008c09085c90db200bc0988c8b191231c463281b5086a141c1b6925e826304c402b8c6b0a7231da098c09718f21684636409782ea1dc41d5881107d20c4404b405982ae0e0c310800b0c3e180404e9397070e0e2461b8c73191e321402c86db0dc615f463384130a0e04e41c89517192204c409081fb06da36b2098c0590afa04c209cc1570706308c1c38c3700b20274300939718e61b6c30f8c850c42002c2be8c670826141c1a68dad024204c63248cfa824b104413b412388221dacac4824c822f0a846e9801b03e6471a02ac05503f9041e2768e1f08c611c205cce0502ba02e2072c47f1629038e1f4962f07dd03662eb85b8818b030491b40b99bf205bc7cc40af8bd24d7a052d1c918a1028e405953d066d01ee568849c805f1974a40402780b21bac017800f004e18749a1807b18e218845ab918f18f219445e381eb0c8a048203dc6eb005e003c310802700b203149a180a303ba01ec04f40a3801e009c06c402f801e009c04f802700b203148c79343005e31e403d8c4e805f4d0c0628059005e028c052807b0015029602c86630b86009c37386c5268623fc3a281752c6a0eac1db8c53183e0f241d083a307d20fac17d81bf24a206142db40a3804e016406286eb2686028c30f8c7100f60522051c00b05ce01ee0a3807a805f003c017802700b203149a1809f028e0e3403dc4350ada095c7f596451ef5015e0078c96805f009c9a1800f18ed009e01786e70d8614c40138057071a4d0c03d83830d5101ee01380570dd6028c1c6861f005e0d6c06286e70d86463c03d8f7107060d1203dc13f00f61612051c0a300af1bac310838100ad00be37580a50c3a00bc31083830702280a052c02f004e1bac051861f07062ab2051c027056d00be3758383070200bc31080ce805f0d2402c85c3081a03143758601005e174c2ee402f804e0e0412183830baa084410e8a230cae0cb403986e70d86109c94c8dd3240214ca013c0590dd61804017840d004e08b43759343014a187c057802f01461bac052861f0d1a009c37386c30b320e0c54f85b70372160a052c0a3004e1a343758623014a16641c181ba814b4d0c1ad82e68147028c05286eb2686187c057c383152d029602c8027293620cc3fb87cf0cc61a3437586010dce1b3c0058117086a02949ff40a381461bac2f2802e81471a3415f40578706033a013d18f004e54949a1918f0d1a00bca9e80270016016437386c309c6015c1c18a9c80af)) (q (ReplayFast.packedGroup 6 0x234045893d135a26c44da862d100e1e2499b8183019900362c78089011a022c497897b12fa25e431688070f12060c99b891e8007015c044808d0116000c00682dd008a406401b8128808b1944022919726920482022d6ad0b75003632586570ca21954043808b001a19cc3f294c10f16008c0c18581294a3c1c9058ebb0a8e24dc4ca89231346267c4cd83b10cbe17ba006c00d006f15f4090400d806e1fac04680870c960b6c77682d91e26195c32880851e6e3ce42dc85b7201a17fc0ef892d1e764dac796853f001a3bd4102813d1e36048437791c91345003604680871e5a02b405a80b101660994975800c806f00dc3258657008a531428c8584806f060c01b40458426048201bc64b0cae53043288655290a008c0be85810d1e4be4a52920b008a4b642dc85bb0afa132c01b404589ca048201bd4c1010e545424f8009006e01144f58eca808b021c2a38f251e6a3c6418181d90dde104c4df403792e6164c4bf40099dee3cf42fb8f308007062c02b8059000e01ac00486530c920f2401b829d000612a425792810962028406f93e70b7d000e0c580870356000c05387e5094e046201bc0db079e001c043808b0af635dc08e836b25ae57440278db91d763bec0aa8002801301ac02c8007010e022c004857d0af635dc091836b06ce1b2c36283510dca179c96b824715c616d42c184410e7e18eca36400980d601640c5808901160fe4091806f0012011409480df28f6407480a84671bfd002602c806b000e036c1fc8123025601bc0c58087011606ac00181e5014e0464004809b0cb2049403d8037093e10cc46988c111921814074412b87f201bc06d821b0c8e04ac7da8131025206ac0539347022504c60d281a9014e0014089412b831604ac022812901bd04ae340808d010e000c7938f371e76148c1814129833a16e2037c06f084d00260568009011a021c08c863b1e4e3cdc0b48dc2823302b40048087011636e478281691df9037e0568009011202348198e011eaa05a4814406b80d6016409b8133011a021c045806f084e10b425384b11e020f24135406f8bca17aca3b406b80b204dc0038d7700de037c0cd819f024601ac01b812507e60cf2035c007116a164c45b4037810e0464094803700d6215c1898848806f0234043808b1d62370c6dc803709964c4c6e386ad09fd0466322864702321c5c33c806b082636fa094c08d010e022ca608f011b8641dc1378ef4824b0234043808b1e1e3c4c6dd8ef908a218eca608f108247256c2c9895481bf01bc02c80071aee0224043808b01be069c76787eb1daa36c40f2863b20ee530404d8ecd1dae3b44228826f03b9037e037805902660a4c9a685ba80df01640038d7701120234b0e864f00de15ec09180df034212a48088e01204205b408c40df800e022404381a70fd63b546d88ed10b6a110406f82a88247066c0cf920b0246128c2dd4123811a021c7728dc31e263b0c0ac811880df193cb0e85a90316023404381250246066c2df84a31e6e01bc79384671b8504960d0870a824702240438edb1daa36c47688467055101be00080b1011a021c79b8ee500de370a02cc75f272e01644818123024a23dc1e48087011625d44b888df12aa25ec209860f2b05049604480870926164c21388e11306256c10e84110306404ca3a8ed48247022410d86530c8e127c091859312fe256c4c589870046060c1e084350cba1a048184123810e022c46f892f12f625e498b932f2a6d016601780870116215c424885326121e1c3b08905262e21cc10d887e80af015c013857d001e0164090802f1091048632586550ca2195c090895b130e260c4c5897125fe104430794b482430234045859312aa25d44bd94bf12f10166013800f0afa0164017886880b3003c3af80a50b262194324865310f601644394097810e022c16a4059810e022c47d405780b202944378057001e009c00f85790ace025a052c00f005d025e3af85910b1e23dc052865700e2048202bc00f012e009c02b80cd1252163449085791246246ca84849e80af06f402b80970246163c324802f10c9048e013808d0116048c3af93090f0e201409289870c5a263a092d3090f0e163c3c48839100a15e409289cd12fa4bfc32989be824b0234045862d0e0a266a091c08d011602744da89ad26124bcc3164097812e19140078911070621fa065c5910b1e226204bc0971362249c007875f0b1e4c244bd87870ca620144dd40978c9a1944007875f012e23dc2c789ac812f1d7c00f88f70b1e513c06689a70e4e239202cc05901b61d7c04b80cb0b221b7409195171121048e043808b26121e1c3b08905113a1d9c1c088868243194c32490ea8197025c01380db0112021c2c7801f11ee15e43a380a50ca601c4324802f01c221cc118887a814b0234043808b12f621944b9895509f6138c0a38ff31d8a51ec7e14097804e02242c7801f0b2223dc2bc80970e8e029440387892612032c32a86570236247c4bd886512e613ec0c184e3028e3e1a065c8df00e2235a052c0a511be194c32488e725fe23aa052c6550cae192c4ba92ff12f1025e44c86571111016606d8057805e21ba025c951004624f2023c34f0df5005e00b874a805f0e0c02381230c42012c677865116421b7436f802f0b52191434992a70242016404b814700ae32445e78c4f1852) (ReplayFast.packedGroup 6 0x1122024c00b04460172012c64914c5002e1c48381013e003c02e800b01b60f3c8ca80490bce01ac131862280170e241c0809f004a1dfc012800b00c6098c03591fd055601d2012c00b00c6098c035944d00ea09ec2be8078801700940318389070a276c65483850712018c5308263008a299c03582a3001601a452e95092392296a034c06b00160094031806907120e149cb857d0b7a522446c402584c6018c0358389070a0ebc42c840100ea0cf4012801d00f235fc9728137046e06aa03cc26300d60cf41c4838514b2195c6aa407580d209cc1bb837500e901a602e800f00ba01a4131804500d60e241c282a32b9e052c0a7945b06864e5c0088a5d017e01ac131800b010247cc271862f21e901d67178285212d01a6085811507120e041b3809e809301241bb826704ea0e241c0826300d209c47d3922b06d6027a034c3890702027c031804906ee09b413a826301b601a403787931cae48ac7e4406980920dcc136827503ae463487c404987120e0404f800f009201a472b806b04c60d0c03a8851292d01d6024806920de395c131806b067a0e241c0804503ae021404f404987120e0404f80db00c6012471e838904c601d49159333079e0044858407581b6018c0248e3d04c6010c1e795710221012603d806b070a0e0403a808700ea214414082630092465485183cf01f21eac03c836a8093012455d407b84c641bc72b807b008a075c03a806b07120e141c08263067a0214043cc3b0c2a30aa042c2d7082e004203dce5700d6098c42882f300eb01ac1c0800b001e183430a8c8e80d70174007805d070a0e243268a5f14c2181c06d8a67008201d48e48a59082601ac3228a6280eb2984a4482270ca22842037c0db079e55c403a406b8cd203ba031c389045d0176017821480b31b7414c8e1280af15f4013405581b600ba027d4bd0921004e009930680970b6c125404581b600de0178215019d0036266803f2d0d0026300802a800b16a42f38156800712c40d381ab021a0aea000c00500ae00dc4998001011a022c006893d0afa000c4a680450eba1ffc2cb804b125e4cf4286933f0c5a3e5c03180551291000e0028057001222bc00188dd0436250424f80972b025182022c057000a0024457800311ba021c045831505a500de2ca80008013015c002800910ad0016002800306fe23540038385114900362c88000800b0dfc0024009800e00ba002c005000e00da002c001070a00140e68842800b0e140008089010e00142c88199117a165408f9349116d0016043808b0e6a1d846e7838501161ccc3c0916b11560dfc8ca88a88003015c0008895000a000402b837f1129000e00680030012245400388d300ae0e144a8400d8012036c3af400980020024001805706fe012a004c657019500164468007070a221a001c64b0002195c0018005001202340458058800b195c00240099142165c4bc4005800a19444bd4005800219442cb88a28007195c0008057112a165c497400180ae000c035800500020034046808701160f3c0048045019a235c49483b321ae3c6c0278927062e43cc17d836e809f193c2c7891e808b0034000800500120224043808b008a23b41d683950f0e1d84402931713a2193432289bf25fe2732022c00d0002001400483cf0112023404383b120463c6c0ce904b0112022c99b878910721e1c3b0804511ca541c96d88e2808b021c04583e105a50026044891912a224f4910878910721c1496d8936800b022c00480050002013c0378044809f022c00480050002013c48c83cf07664372027c08b000a002400083cf076e4372022c3cf21b9001624f8009009e0014022805d009e01ec002819f00120674022800101160f3c81e8f6102ca215c1bf83850366001c0ad407b809e002400280450002021c045805d079e3bea02ec3b3076e2462022c001010e022c02e8045079e01ec77d405d833e4cc400f404592522544043808b1e161d341d68efa800b0024027800108820114002805d1346160404980850f15024e045819d00de024c0d685ab2085024e04590d5010b10d44b7405d8112022c2cc86d112460e5c49b4045888200240278001010a0674049807b0002022c81e804521b216bc4da805d0cd226b2049c001079d0216043808b0f1617dc778807b245e3bea004c04f000200340439173020652c431d816101a206042c0820b0dbe0534220849f28f60024042807b1de617dc78c40859e463cd4765854708390116265804480bb00040068089010e022c49e89b5019a239499b87870ec24c5c32289b0808b129407a84fc800b0224045893d136a03341cb86d1093d0006006818b015a02d405880850112022c37680db0dba0004a9c804529064c5404d8673203e1c4c02e90090c66001480d85af0b4602743ef83830125026e32081f6808b520cb0681c70799000636e800d031602b4000808d0116026ca418045033e06740e3801f0a3a4cc428685370ba259cc2568fc11eca02848204045a906003436e8089011a022c80c80452ce5028687785b10209026e046808701163c0404d86352379026e043808d01163c044e487ea80f71bbc037c951075a24a2006c00d00d7060c0274037805e027a006c657003e1944035944f0c96003401b406b8dba2bc417b40598cbe18b44028835294d013ea27801e808b143400f40378112))) (q (q (ReplayFast.packedGroup 6 0x11c024800f000e502a01fc093007e003408884ab0279024e0498089815e022204ccfef00b23fe2044c047009200fc006834f001e036c0038099080207040f7940b117e0224708804520b102be006802a8127011c006834f001e036c00383652666014c049843906421e941d387bb05b61ff40634093869e0d949998053001e036c27d86bd0c9a012c04a404780920704200834f01b6003c04c9531007e003402380eb117e024c49c812d025638cc1bb8df081270d3c1b280930dbe54c499d923d11fa4d7a049c049038210041a780db001e0264a98800d01d603b4015857e80df066c0f7403f801a26041a783652666014c00780db088e035404a82db002500360069333069e1d6a006d333001e0034041834f06ca014c02480db000e10040e080ed012603ac08d8119016e54c40df80650bd203e4ab8824b01d100361a7836526661b8c0578049001e011c06d8007013210040e08387023224e401f800d00de15f42f385f280df01240e0816d001e011c2008249069e036c04c8365000e502ca98806e8233003c06d80eb2a62519c0f7406f8092003c06d80071be637946f383731bda01bc0a38deb0c9a0f842f9403f8dc6007403d81191be2379c967803f06e6068c6f641198dc60ddc1ba8e331c5e4b3c0d1803e801b0d3c0078047001a09246f2400d80f604cc0af8f91001a3e4a057c52f015d02f60648a5d14ca155452f40b98172004405e40f98caa15f407c86e70afa1b0c32b840281f3001c375823f0c2d03ce0cd944e81e3122475a4035806a007a074c22b261633b206ed11306e642ea030d1c7054100d600380e90046015c079802b005e180430f809f01ba00d419680f100c100d606e8007005e027c02b802b0c3e1804079802301d200d4030cb8f00c2010409385e080c32a445478907152500d606e8035000e00bc04f80570056187c0798027004603a4078864b00e6195c34085b5084e2e3c0308f771ede2adc7b340f1971e087426d40dd829200d6015861f000e00bc07980570046098c1ec85a9027e52b4394818b03ce03c412287512656186c14d829501f2046432c9225021a07243128141006a0374030840881bb05546df8e451c1a38c439d80dd0e3505560ed903f206e57bc77040e9814e03a4079c621005503a607980a7000e009c2da802b0c3e03a2079c0a701e6015c01180070ae20be4368931b07de0fac33d816b06220eac3798097102d03ce08f841b02aa079c07995ec82ab047c0a4c1e7034a4cac0e38751064e008c1bd40f387de03cc171818e827b022482c905f008a3842044c08900b204d470a40899c1e015482e40098c0205242d3864d001213640aa8263000e49a46778089005e02b452f4089820a01a41458089156a0e0c6484089827a0224679413d824616640ac81cf0b661f848b891c314c20e0c09e41598b320a2c56788d1244e20dc3f185b303a60e0c11c41558c02169c14584d9009205640828ba900d22eec0918599014e05545bb41598b4e19341458ba717462ed40918159014e2dd20acc5a7174616640aad507106e1f8c46780ce829300240194147aae2068c280413d986e001c5bb4139aa8605fc15a8658803b112c00e413588aa0072099c451003904c6230801c825b113c00e412b88d20072094c44d0039049621a801c824715a400e4083800e020a090c205040d046e06d95dc815b00bc056406f800e01ba027c4cb009d011e06d8046823303c41cd409b86fe026a035c3e500d5045e017832480c31754030411589c60072089d129221a420487b90ad0f364452055c01d083a0bd405594370e3d04460e2801c8147028c00e410b964200da083d1c703f10416302801c82071cbc00e40f98c9e079c9c5932b0ea2254c2dd82ff030903c662580a681df159400e40e9805e008c0d9857d23ba03a2075c00f069e4ccc07595dc81d30be42b8816b11f20d7c11240df82d60d7c48340cd86fe297a065c1130039032652d804904a600ba05bc049019e0e1c5b940b5a9ee0aba059c0cf0e1a1f2a058c0490e1902b61bf809e814f003c01b40a1800e01240b1409b80920e1c0678007013d025e304801c812715d400e408d8c1e0072045c4df003902261bf809c810f116c00e408588ce0072040c46d003901ee231801c80b3115c00e405588de0072022c45d00390106209801d80920774003802f0081006636e951700aa006400e804529062144013944d2c1a097c98a8e8b26ca188c08d881b019e01641824045a906214400c944d2c1a097c02a93650bce135c05b401d90a2006498a85e50d42188a00cc02729064d9436e80db0ece006400e965728f2045a00ed48326ca4c5401388511d160114a68817109aa006436e876700aa5834390811b01b604b432c801d00f61a0c0bc407b8542041c1f8835f052612f200ec2010b95006602294d102e2030c06486dd0ece520c9b291912446006c00c801d058a08a432c4045808a009c040827e808b036c01788510c02011430f8621004e02042b0811b007a01ec5508a9f152a29fc21a808480f701ec104408588221c0c3b5407b83c601ea02cc0db00b20d6422140818dba07a49c6824e80f715149c6891712621bfc36195bb046501e602480ce80eb07c40eb81dc80d7070ca4b406995320ac401740638d961eea02ec04916de001c0178a5880030004078403f807e) (ReplayFast.packedGroup 6 0x1ee00081ee80f3000452b40778002297a03ac00114c901ce0008a5c80df0004533406d80022982035c17f01c9019e000806e80c7000493c406180020f3c0c185bb0b0a077c031405d800256641e740578a1a2cba02ac0010246027467b8cf1009633cc04684ef0daa198c1a485c30a7a497a012c0010016001401b80250c42055c056858f0c9e295a012c0050016027c1bf8001000a045c005809f00aa0144530802500ba0104268828314cd0096000800b000a298404f805500a2045c8e480c9024a00948c78047194a299c8a58fe90a8220b2012c001000a00940058a612392032409286d9013e015402885c3069218042be86e3017a299c70988271fd20ddc2fe90bb0fea566c08340258002002c002809f00aa014408b800110a200ac0ab8005015a299c36a800114ce163c00f8a572392032404685992b46009202ac001000a002c01b861f02ae02b42c7865314ad014600080cc809b0aec26186e30bc6043a022c0d301860354022404b800a0004a82809c808f4724a9e821e807f000402e837f18d6319c63281252852170c275403b8002017400293972b3900d60008005235d00ce0c68e1902663732013c02f0079006636886d300d10006000800e802f0c1c03340138cee0d7c2ef400f800a00da000c035001e0004009801709624ef200bc00f0026000432b82e30731003e01380130a5e000402b800f0c96195c0538073233251cc75a400f8026005c9348057001e00dc0a98032802f003c01b800f005e006400b402180422ab40828ab28043023431840198026129c75a4017804e0004009852900ae005c0f6927f00321b8c30f828f2532098402382a08033004c93f800100ae07b40238674802f009c00091c9002654f42978057263600f43a480170032049469940199542163c54140179ef23cbc0ca90588027004c00b94030002015c0714017a672003c01b80190076004c00780010152015c30f807306aa00fc12c8027001e00bc009801900e61b8c01d9517000202a48e480170c3e0d5401f95d52a060cd4b22852b020e0a2c0c8844500ae268401e93a9009654e4026802080970cd44e2804a803300ec0138013001e000429586e30b4a006432b8653006e0d5408382a08077009c009800f00020644295801701521b8c02b803b03da029ca27826124a24b640c38661054100ee007803700760faa025d4110266037201dc01300e6000400780a90c3e0d5401f83350c42005c01d88f300963ad2026c133283100862598dc50042392c71182cd1429012e24684850cb101164a18eb4807f11f41f34013808a0fbc0538335002620a499c40138dca1b0c29b80a7064e1b94362803f271a00040078191015201dc1aa805317d2004c3298647021a0e9c0a240458002015c0228047a4a2513a022c00100ae07b405380e30ce900fe0008057065a01cc0bd90aa803b007402a8131026a39a200ec03f1ce6007473e403f80f601648994001807e2144000403f814e009c371861b0002143475a95f312950006000933901e60fac481803b809a513a000d1c9004e000408e852f001e015c42886e50d8a54f4053861b288233bc019803b22d2011c1f4828d001e00bc04f803f0096011402a8f7906be4232025c09906ea448402c9118808f21441848ebd00d6011a01fc00f005e47241d080e100921a2c01f83b71cc901266f883751cb900fe3458135076e398201dc057004e029c000861b288233bc01991c92a7a1b943628851023a14bc294800f293a0a94023806b0bd653dc02583a1005e236407080430d160edc02281351cc10006013800f0dc6042c2f291c92a7a009c37186010a5e14a4206800f00ae10fc131861b2882328c3ce80a5013e00fc01d832d052a011c1f285a50f56000454f8aad15522a5c55781150da2199a000c21d1446287c0008a24808f06ac0018050807f009c29785e50dc614a400780b5046a0b9432586572156265c0d4839d040500ee0308dd2801700bc002c00502ce002c0368049008e001c0679645007600fa036c0070092033c0078049000e01b41c386a480db011c003806d00fe10dc7c6406d808e00140078173047a1f2c0f781370afd01360e392d90be1002e06d800f00150016023800f000900e601c804d1cba021488a404d825204cc7314039a21a396c0439106800b036c002800b801a0f3a002c00b000a00e201dc03b0582175c03e403980164e5c00380a100720d9c144803a807302840269397000e591401c857d0802195c218804900d901360059397000e09540a7804d00f200ee11e936700750136024800b000e2f049cb8255029e033c01c857d09821004026864f00db083472d815f1f95013600380cf0c4601b201cc007010605cc8fe8038807f053cb22835306d1002e8ca80db001e0f3c2009397000e002c2be8ca5007e05cc03c400b801e465406d80070162001c0078401232a036c1e7939700ea591402683650d96088c0058d51016501d600383690d961b141a99619029e002c11e80ce809b10f4003800f0802465406d83cf272e0c84777808f2c8a0974222800b016649cc03a8d9f009a022432a861681130c7c00380cf01b60f3ca6d82bd1dd6184a023c00d007f003c06d800701610036003933324364ccc1a7800f0112003408d80ff00c9003601f8093008e00341a78653015e10e432b8240815f)) (q (ReplayFast.packedGroup 6 0x42da8025272e1b9400e86c30051006e00085b5004a003c01180050c42005e01780b70022022c1e48a87076601e2006c00f000215f49cb80230b5200149118693005e055c0d986012346187c310805100120054020800d03a24804009400d8002488c002927f06350006007934301360014000802f00d9000601380252d06000404d80852d0e00cc00b918f000a025c092801b0cc600d401c80fb0a02133c0069154806b5a0c0138025000200d200dd18f0002009c012968323e6026c04296870096048c0a8801a800300042dc40398136021401980270002005c8c780ed00da01dc03781250b86198c1ef8696806b47cc1f1801e80670014b4180b6806300bc056806c805b001405b4027800a5a0c26c80010b7e001a006c0550109000601a8005231e5a0c00b86eb0c0200349cb8009004e000405380d301aa02940a8805d04c22592006c0010dd6180400b9683231e00148e480470062029c016803511e21b0c298840d0066003406483bc806b02340004033800200cc8c780a711e21b140618065074500ce29986c311e20232018c6eb006200cc04080470002463c053802d11b20a5c0244033800201140124031a31e011c00080d3003600b68e4805a80373fac1ba8377222a42f4184807c801300340048041007500360428069001a00243b183db0035009e0778015807e00d2004c08506fe31c2000d3430002007c01685b6800300b400085b700f5000600b800111e20794361933f0a6201942c484a727bd0006004918f016202f40168447002e5a0c2eb8015000203f407b82610542032c01980530a5a160c05d812f2cb2243200ac0bd002a513a004c02d2d06463c01885b70012023c0314009a31e024c0128005001204bc01340098012550c15c886a806300b4109807a805b5a0c93786e70d86064cb41926f01fe00c41e480c701fe5a0c93794a10062463c1e48099002a1b9c36280d9005a0ea48b4896501120ecc693402d80625a0c93783c90dd65a0c07f94a101b2111c1de918f24de00c428a804f0dce1b1400b80050132028400a83a922d200b493496c92c7a0a82016c0692d06463c01c918b005900c602796830dd603fca5080d924de111c00b918f000a020c018805d03be017c8c5922328820a7c14b8057015624b41de8eeb005e286202fd18f0106005c0028033059e02ac01c4057a31e020c961829f030a09a418740318dd65a0ca50918f010603fc06c8447000a0264018404f81fe0422018c689027e00cc14b918b006100ce8c7800500be01c2018c0172d06463ca20829f01560ef4034802d8226349c016911b02524442016c0050cc602da014c4410b05006e1bf8c78802f187c375400d810a0dfc63b4009806200a400d806a8003000407d802500ce16fc2008007805e02dc04f8115010d00060038001001a00243108036801300248c7808e801300c400d802900020d5c00481ff074100260008017000e188c004918f01660a8200bc0070002187c00680368013001c06180310886040406580090bca5b22004c0070d5e030c01884430202032c003843f0202019c2df80c3000e000405f802905360a54197820f162a000400680ce800f001c32680310206002421491c90146403427d40098ca6001e01881032d924a648e480a309423ad2000c031000e040c000864d0c9e4a62000c0072812030c01980a301ea00c408191cf0886019c05f802d029a005cb6481b90012000200bc0a3000a00c40819409006e005c0048647009e0002019d4dd000f00c4007861f0c4200cc02b800f0c4202fc06080070dba0252003c0bf00ce003c30f862100664724016814d000e030403f80c30062110c0768071813e00440664033818600c4221802d2d92032c019805d00e213ea019c0c30062110c06580f5017e030403f8039000e019c016801b0312050c019918f0139019e01880c300ce4d0c224406781ee03fc03380af2392028a057c3070195019e07f80f701960c1c033865301fe03dc06580c31d6a191ca8a406781fe03dc06580670062006c1538622812b19240574067812a001c03380cf81524cfa066c3bd06fe0212033c09503ca1b9c361853300ce513a04ac0ff01ee030c01880172d92110c065405d802e5b24018801b00461b9c36f80cf00ba020c0558039012a16fc0f29190812b006c373802300ba020c00b96c90062033c36f80ab007202540169683019a101204ac0c32321017637386c50046017404a95950046023c05388b90b71017601186e70d8a034415c805d2a85033e96685b6819b01c406681df0b710336362801700e213dc01892cd019a00a406b80cf0572060c1d340cf8dbe005c01196c90036020c0559191007101c601892cd002e0334b6491f30a02030407d807100fe00e437386dd0dbe02aa00bc61f002d033626684cf262a034c06180d5006200a400d96c9019a052c8c8807d0ab200e409c80aa819b13c400f40b98a021e3438c4001800202e2055c0010155032600082f4818f000495c40bd800220ea05bc001022d02ce00081208163000491840af8002039a053c001034502560008094814b000452040a180024622032c00100c90276000871c8133000418f401180020042049c0012869023e0009570811b00049f7408980023382043c00123c5021600080c8810700041e7407f80020f3203ec00107a9) (q (ReplayFast.packedGroup 4 0x2dc01280c5002a004400b850d289e3ad40228187037214dc054813b04c2014c05c40178016004c3768005000600840048007016e00541e48010802b472400c832b0a0603c455840138136002c037828b0006007c004807300ea04540128003001e0a2c36e850d008a041c05c8657016900360038024801313ec01e80248007000c000857d004616a4002802f006e055c00481b30c3e18842b882f901be0142004c5a9000a00dc0ab861f0c4218040044003800215f49cb8023000a003c00680132a7a00ac30f8621009a5b2421386572c7a000c2da8025275a006c00b80148037029c438847c802b008c002823d0366005402c8e1d06be375a00acf6906be41f2001c00f000215f4009802b0c3e109c0028002802700ac00280230026003400a8f3f0366003c30f8051001e188401680050046004c00680151e7e06cc00d80050046004c00680151e7e06cc00786010c3e1884004837f06be241c0374015801e180430f8621023e0026000857d272e008c2b080050011004e006800f000215f49cb80230ac2001400e86010c3e1884009811f001300bc05b80090366005402885070082145c00dc37f00d9004e9cb83c1001e188430f8601003600042da857d272e008c002802f001206cc00a80510082004c14880610e71006e006801b003b) (ReplayFast.packedGroup 2 0x2000c2bd81668007085c00380030c9a194c00284fb0019001e001801f000a002c04f91c900261bb40078003010e01440038621006202b408280850b3204948ab8091088e029c02140078016001400180130dda003c0108009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31597 : (runProg 6 (evenMask 217) (s31597,get4 s31597 0) p31597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h115 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s31597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7289,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4761 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5280 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6773,Z2666,Z2666⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4040 u76 76),Z7535,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R Z4853 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1897 u45 45),Z5400,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2872 u115 115),Z6869,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 Z370 71),Z4286,Z7708,(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z4987,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),(R Z5643 u115 115),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z632 109),Z4562,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5129 u100 100),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u109 Z2339 109),Z5783,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3589,Z7163,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,Z7347,(R u65 Z25 65)⟩,⟨Z884,(R Z4780 u76 76),Z884,Z884⟩,⟨Z1746,Z5333,Z1746,Z1746⟩,⟨(R u124 Z2710 124),Z6799,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z291,Z4107,(R Z7585 u111 111),Z291⟩,⟨(R Z1017 u92 92),(R (R Z4884 u76 76) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1951,Z5515,Z1951,Z1951⟩,⟨(R u118 Z2905 118),Z6890,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z444,Z4383,Z7789,Z444⟩,⟨Z1207,Z5014,Z1207,Z1207⟩,⟨(R u46 Z2143 46),(R Z5671 u100 100),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3385,Z7007,Z3385,Z3385⟩⟩,⟨⟨Z689,Z4618,Z689,Z689⟩,⟨(R (R Z1495 u94 94) u125 125),Z5156,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2423 u45 45),Z5851,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3641,Z7204,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u76 76),Z7428,(R u1 Z42 1)⟩,⟨Z910,(R (R Z4814 u76 76) u100 100),Z910,Z910⟩,⟨(R Z1813 u100 100),(R Z5353 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2761,Z6818,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),Z4167,Z7616,(R u71 Z321 71)⟩,⟨Z1073,(R Z4909 u100 100),Z1073,Z1073⟩,⟨(R u7 Z1992 7),(R Z5567 u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6910,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4447,Z7814,(R Z490 u76 76)⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨Z2196,Z5710,Z2196,Z2196⟩,⟨Z3475,Z7040,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z736 71),(R Z4695 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z5191,Z1582,Z1582⟩,⟨Z2507,Z6724,Z2507,Z2507⟩,⟨Z3691,Z7232,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4004 u76 76) u100 100),Z7484,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z4833 u76 76) u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1830,Z5373,Z1830,Z1830⟩,⟨Z2828,Z6851,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),Z4215,Z7659,(R u7 Z338 7)⟩,⟨(R u118 Z1115 118),Z4943,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨(R u121 Z3056 121),Z6938,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z555,(R Z4490 u100 100),(R Z7847 u111 111),Z555⟩,⟨(R (R Z1313 u30 30) u58 58),Z5087,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩,⟨⟨Z794,(R Z4741 u76 76),Z794,Z794⟩,⟨(R u28 Z1623 28),(R Z5248 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6745 u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3758,Z7268,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,Z7295,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4765 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2672,Z6782,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,Z7542,(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z4859 u76 76),Z989,Z989⟩,⟨(R u109 Z1905 109),Z5405,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2876 u115 115),Z6877,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u1 Z398 1),Z4297,Z7770,(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z4995 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z5656 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3335,Z6980,Z3335,Z3335⟩⟩,⟨⟨Z646,Z4578,Z646,Z646⟩,⟨(R u28 (R u27 Z1402 27) 28),(R Z5134 u100 100),(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5807 u115 115),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3596,Z7184,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7371,(R u65 Z29 65)⟩,⟨Z891,(R Z4786 u76 76),Z891,Z891⟩,⟨(R Z1760 u100 100),Z5339,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6804,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4127,Z7598,Z296⟩,⟨(R Z1022 u92 92),(R (R Z4889 u76 76) u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u118 Z1960 118),(R Z5525 u100 100),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2911,Z6895,Z2911,Z2911⟩⟩,⟨⟨Z459,Z4419,Z7793,Z459⟩,⟨Z1215,Z5018,Z1215,Z1215⟩,⟨Z2164,(R Z5687 u100 100),Z2164,Z2164⟩,⟨Z3413,Z7011,Z3413,Z3413⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4654 u115 115),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z5173 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R Z5863 u115 115),Z2454,Z2454⟩,⟨Z3647,Z7214,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u76 76),Z7440,(R u65 Z64 65)⟩,⟨Z914,(R Z4819 u76 76),Z914,Z914⟩,⟨(R Z1817 u115 115),(R (R Z5358 u100 100) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6823,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4175,(R Z7627 u111 111),(R u71 Z326 71)⟩,⟨Z1077,(R Z4916 u115 115),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5578 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6914 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,Z4455,Z7822,Z515⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5066,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2212,Z5714,Z2212,Z2212⟩,⟨Z3498,Z7048,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z4707 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1594,Z5201,Z1594,Z1594⟩,⟨(R u57 Z2518 57),Z6730,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7246,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4011 u76 76),Z7493,Z141⟩,⟨Z973,(R (R Z4838 u76 76) u100 100),Z973,Z973⟩,⟨Z1834,Z5378,Z1834,Z1834⟩,⟨Z2836,Z6856,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4235 u115 115),Z7667,(R u7 Z342 7)⟩,⟨Z1129,Z4948,Z1129,Z1129⟩,⟨Z2052,Z5613,Z2052,Z2052⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6944,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z561,(R Z4500 u100 100),Z561,Z561⟩,⟨(R (R Z1339 u94 94) u122 122),Z5108,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2247,Z5768,Z2247,Z2247⟩,⟨Z3547,Z7138,Z3547,Z3547⟩⟩,⟨⟨Z804,(R (R Z4746 u76 76) u115 115),Z804,Z804⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5255 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2602,Z6752,Z2602,Z2602⟩,⟨Z3776,Z7273,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7301,(R u1 Z17 1)⟩,⟨Z864,(R Z4771 u76 76),Z864,Z864⟩,⟨Z1724,(R Z5303 u115 115),Z1724,Z1724⟩,⟨Z2679,Z6788,Z2679,Z2679⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4067,(R Z7549 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1000,(R Z4865 u76 76),Z1000,Z1000⟩,⟨Z1920,(R Z5411 u115 115),Z1920,Z1920⟩,⟨Z2885,(R Z6881 u111 111),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4303,Z7775,(R u65 Z422 65)⟩,⟨Z1182,(R Z4999 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5660 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z6985,Z3355,Z3355⟩⟩,⟨⟨Z657,Z4594,Z657,Z657⟩,⟨Z1447,Z5141,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5839,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3615,Z7195,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7382,(R u65 Z33 65)⟩,⟨Z899,(R Z4790 u76 76),Z899,Z899⟩,⟨(R Z1764 u100 100),Z5343,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u118 Z2746 118),Z6810,(R u118 Z2746 118),(R u118 Z2746 118)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u100 100),Z7603,(R u7 Z308 7)⟩,⟨Z1046,(R (R Z4894 u76 76) u115 115),Z1046,Z1046⟩,⟨(R u118 Z1969 118),Z5535,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2920 118),Z6899,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨Z476,Z4430,(R Z7800 u111 111),Z476⟩,⟨Z1222,(R Z5037 u115 115),Z1222,Z1222⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5694 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3443,(R Z7019 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z4663,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1557,(R Z5178 u115 115),Z1557,Z1557⟩,⟨(R u46 Z2469 46),Z6715,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3661,Z7220,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u76 76),Z7459,(R u65 Z68 65)⟩,⟨(R u27 Z926 27),(R Z4823 u76 76),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1822,Z5363,Z1822,Z1822⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6833,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4186,Z7641,(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4927,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5589 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6921,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4467,Z7826,(R (R Z544 u76 76) u91 91)⟩,⟨(R u121 Z1270 121),(R Z5076 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z5733 u115 115),Z2217,Z2217⟩,⟨Z3505,Z7060,Z3505,Z3505⟩⟩,⟨⟨Z774,Z4727,Z774,Z774⟩,⟨(R Z1602 u91 91),Z5225,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2551 121),Z6735,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3721,Z7260,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z164,(R Z4026 u76 76),Z7503,Z164⟩,⟨Z977,(R (R Z4843 u76 76) u100 100),Z977,Z977⟩,⟨Z1838,Z5384,Z1838,Z1838⟩,⟨Z2849,(R Z6860 u111 111),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z362 71),Z4263,Z7697,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z4967 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z5632,Z2058,Z2058⟩,⟨(R (R Z3232 u61 61) u64 64),Z6959,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),Z4515,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5118,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2255,Z5773,Z2255,Z2255⟩,⟨Z3563,Z7148,Z3563,Z3563⟩⟩,⟨⟨(R Z809 u76 76),(R Z4751 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1659,(R Z5263 u115 115),Z1659,Z1659⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3783,Z7277,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7337,(R u65 Z21 65)⟩,⟨Z877,(R Z4775 u76 76),Z877,Z877⟩,⟨Z1735,(R Z5328 u100 100),Z1735,Z1735⟩,⟨(R Z2690 u60 60),Z6794,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z267,Z4079,Z7581,Z267⟩,⟨Z1008,(R (R Z4871 u76 76) u115 115),Z1008,Z1008⟩,⟨(R u46 Z1929 46),(R Z5509 u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6886,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4371,Z7780,(R u65 Z430 65)⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5666 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3375,Z7002,Z3375,Z3375⟩⟩,⟨⟨(R Z673 u30 30),(R Z4603 u115 115),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5151,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,(R Z5844 u115 115),Z2407,Z2407⟩,⟨Z3632,Z7200,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7410,(R u1 Z37 1)⟩,⟨Z905,(R Z4795 u76 76),Z905,Z905⟩,⟨Z1787,Z5348,Z1787,Z1787⟩,⟨(R u118 Z2752 118),Z6814,(R u118 Z2752 118),(R u118 Z2752 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4154,Z7608,(R u7 Z317 7)⟩,⟨Z1060,(R Z4900 u76 76),Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z5548,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6904,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,Z4441,(R Z7809 u111 111),Z486⟩,⟨Z1228,(R Z5042 u115 115),Z1228,Z1228⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5702 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3470,(R Z7024 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z4682,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u27 Z1571 27),(R Z5184 u115 115),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6719,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3670,Z7225,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4000 u76 76),Z7469,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u91 91),(R Z4828 u76 76),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1826,(R Z5368 u115 115),Z1826,Z1826⟩,⟨(R u118 Z2821 118),Z6838,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨Z334,Z4201,Z7655,Z334⟩,⟨(R u118 Z1106 118),Z4939,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2030,(R Z5595 u100 100),Z2030,Z2030⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6926,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z551,(R Z4474 u100 100),(R Z7831 u111 111),Z551⟩,⟨(R Z1282 u91 91),Z5081,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2237 u111 111),(R Z5738 u115 115),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩,⟨⟨Z783,(R Z4737 u76 76),Z783,Z783⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6740,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3753,Z7264,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4032 u76 76) u115 115),Z7518,(R Z188 u76 76)⟩,⟨(R u28 Z981 28),(R (R Z4848 u76 76) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨Z2859,Z6865,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z366 71),Z4274,Z7703,(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z4979 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z5637,Z2076,Z2076⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6971,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z626,Z4539,Z626,Z626⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5124,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R u124 Z2271 124),Z5778,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4756 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5272 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6762,Z2634,Z2634⟩,⟨Z3789,Z7285,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R Z7290 u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4762 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6778,Z2667,Z2667⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4046 u76 76),Z7538,(R (R Z193 u76 76) u100 100)⟩,⟨Z986,(R (R Z4854 u76 76) u115 115),Z986,Z986⟩,⟨Z1898,Z5402,Z1898,Z1898⟩,⟨(R Z2873 u115 115),Z6874,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z386,Z4287,Z7713,Z386⟩,⟨(R u71 Z1167 71),Z4990,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),(R Z5644 u115 115),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z635 109),Z4567,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5131 u100 100),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),Z5785,(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125)⟩,⟨Z3591,Z7165,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7364,(R u65 Z26 65)⟩,⟨Z885,(R Z4781 u76 76),Z885,Z885⟩,⟨Z1755,(R Z5335 u115 115),Z1755,Z1755⟩,⟨(R (R Z2715 u100 100) u115 115),Z6801,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩⟩,⟨⟨Z293,Z4111,Z7586,Z293⟩,⟨(R Z1018 u92 92),(R Z4885 u76 76),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u118 Z1953 118),(R Z5516 u115 115),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2907 118),Z6892,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z452,Z4387,Z7790,Z452⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z2151,(R Z5673 u100 100),Z2151,Z2151⟩,⟨Z3386,Z7008,Z3386,Z3386⟩⟩,⟨⟨(R Z699 u94 94),Z4619,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5159,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2425 u45 45),(R Z5853 u115 115),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3642,Z7206,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3979 u76 76),Z7433,(R u1 Z45 1)⟩,⟨Z911,(R Z4815 u76 76),Z911,Z911⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5354 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z2771 u125 125),Z6820,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4170 u115 115),Z7623,(R u71 Z322 71)⟩,⟨Z1074,Z4910,Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z5569,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6911,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,(R Z4450 u115 115),Z7817,Z491⟩,⟨Z1233,(R Z5061 u100 100),Z1233,Z1233⟩,⟨Z2198,Z5711,Z2198,Z2198⟩,⟨Z3491,Z7044,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z739 71),(R Z4698 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1583,(R Z5196 u100 100),Z1583,Z1583⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,Z7233,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u76 76),Z7488,(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,(R Z4834 u76 76),Z970,Z970⟩,⟨Z1831,Z5375,Z1831,Z1831⟩,⟨Z2830,Z6852,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4219,Z7660,(R u7 Z339 7)⟩,⟨(R u118 Z1118 118),Z4945,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2047,Z5610,Z2047,Z2047⟩,⟨(R u124 Z3105 124),Z6939,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4494 u100 100) u115 115),(R Z7850 u111 111),(R u28 Z556 28)⟩,⟨Z1322,Z5102,Z1322,Z1322⟩,⟨Z2243,(R Z5756 u115 115),Z2243,Z2243⟩,⟨Z3534,Z7111,Z3534,Z3534⟩⟩,⟨⟨Z798,(R Z4742 u76 76),Z798,Z798⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5249 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2589,Z6748,Z2589,Z2589⟩,⟨Z3762,(R Z7269 u111 111),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7298,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4767 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5295,Z1706,Z1706⟩,⟨Z2673,Z6784,Z2673,Z2673⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,(R Z7543 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z990 28),(R Z4861 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u109 Z1908 109),Z5407,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2877 u115 115),(R Z6878 u111 111),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u65 Z415 65),Z4298,Z7771,(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z4996 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z5657 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z6981,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4579,Z652,Z652⟩,⟨(R u28 Z1406 28),(R Z5135 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z5808 u115 115),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3610,Z7189,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7375,(R u65 Z30 65)⟩,⟨Z892,(R (R Z4787 u76 76) u100 100),Z892,Z892⟩,⟨(R Z1761 u100 100),(R Z5340 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6806,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4135,Z7599,Z298⟩,⟨Z1023,(R Z4890 u76 76),Z1023,Z1023⟩,⟨(R u118 Z1962 118),(R Z5526 u100 100),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2914,Z6896,Z2914,Z2914⟩⟩,⟨⟨Z462,(R Z4422 u100 100),Z7796,Z462⟩,⟨Z1217,Z5020,Z1217,Z1217⟩,⟨Z2166,(R (R Z5688 u100 100) u115 115),Z2166,Z2166⟩,⟨Z3422,Z7014,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4655 u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1553,Z5174,Z1553,Z1553⟩,⟨(R u46 Z2458 46),(R Z5867 u115 115),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u76 76),Z7455,(R u65 Z65 65)⟩,⟨Z915,(R Z4820 u76 76),Z915,Z915⟩,⟨Z1819,(R Z5359 u100 100),Z1819,Z1819⟩,⟨(R u126 (R u118 Z2807 118) 126),Z6824,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4177,Z7629,(R u71 Z327 71)⟩,⟨Z1079,Z4920,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5580 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6916,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4458,Z7823,(R (R Z540 u76 76) u91 91)⟩,⟨(R u57 Z1242 57),Z5067,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z5716,Z2213,Z2213⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩,⟨⟨Z758,Z4711,Z758,Z758⟩,⟨Z1595,Z5204,Z1595,Z1595⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7257,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,(R Z4014 u76 76),Z7494,Z161⟩,⟨Z974,(R (R Z4839 u76 76) u100 100),Z974,Z974⟩,⟨Z1835,Z5379,Z1835,Z1835⟩,⟨Z2837,Z6857,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z343 7),Z4239,Z7668,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z4949,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z5614,Z2053,Z2053⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6950,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4502 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5114,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2249,(R Z5769 u115 115),Z2249,Z2249⟩,⟨Z3548,Z7144,Z3548,Z3548⟩⟩,⟨⟨(R Z805 u76 76),(R Z4747 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5257 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u118 Z2605 118),Z6753,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3778,Z7274,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z7312,(R u1 Z18 1)⟩,⟨Z871,(R (R Z4772 u76 76) u100 100),Z871,Z871⟩,⟨Z1726,(R Z5304 u115 115),Z1726,Z1726⟩,⟨Z2682,Z6789,Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4070,Z7557,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1002,(R Z4867 u76 76),Z1002,Z1002⟩,⟨Z1924,Z5412,Z1924,Z1924⟩,⟨Z2888,(R Z6882 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4310,Z7777,(R u65 Z424 65)⟩,⟨Z1193,(R Z5001 u100 100),Z1193,Z1193⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5662 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3357,Z6986,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z661 46),Z4598,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5142,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5840,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3617,Z7197,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7384,(R u65 Z34 65)⟩,⟨Z901,(R Z4792 u76 76),Z901,Z901⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨(R u118 Z2748 118),Z6811,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u7 Z309 7),Z4146,Z7604,(R u7 Z309 7)⟩,⟨Z1049,(R (R Z4895 u76 76) u115 115),Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z5544,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2923,Z6900,Z2923,Z2923⟩⟩,⟨⟨Z483,Z4431,Z7801,Z483⟩,⟨Z1223,Z5038,Z1223,Z1223⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5698 u100 100) u115 115),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3451,Z7020,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4670,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u27 Z1560 27),Z5180,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2479 u64 64),Z6716,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3663,Z7221,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u76 76),Z7460,(R u65 Z69 65)⟩,⟨(R u27 Z935 27),(R Z4825 u76 76),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1823,Z5364,Z1823,Z1823⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6834,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4187,Z7652,(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4930,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5591 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6923,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z547,(R Z4470 u100 100),Z7828,Z547⟩,⟨(R u121 Z1271 121),Z5077,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z5734,Z2223,Z2223⟩,⟨Z3506,Z7061,Z3506,Z3506⟩⟩,⟨⟨Z777,(R Z4733 u76 76),Z777,Z777⟩,⟨Z1603,Z5228,Z1603,Z1603⟩,⟨(R Z2556 u115 115),Z6736,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3722,Z7261,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z165,(R Z4027 u76 76),Z7510,Z165⟩,⟨(R u28 Z978 28),(R (R (R Z4844 u76 76) u100 100) u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1839,(R Z5385 u115 115),Z1839,Z1839⟩,⟨Z2850,Z6861,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u100 100),Z7699,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z4969,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5633 u115 115),Z2064,Z2064⟩,⟨(R (R Z3233 u61 61) u64 64),Z6962,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4519,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5120,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2257,(R Z5774 u115 115),Z2257,Z2257⟩,⟨Z3564,(R Z7149 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R Z810 u76 76),(R Z4752 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1663 1),Z5268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6759,Z2623,Z2623⟩,⟨Z3784,Z7278,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7338,(R u65 Z22 65)⟩,⟨Z879,(R Z4777 u76 76),Z879,Z879⟩,⟨Z1737,Z5329,Z1737,Z1737⟩,⟨(R Z2691 u60 60),Z6795,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z268,Z4082,Z7582,Z268⟩,⟨Z1009,(R Z4873 u76 76),Z1009,Z1009⟩,⟨Z1931,Z5511,Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),Z6887,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4375 u100 100),Z7781,(R u65 Z431 65)⟩,⟨Z1203,(R Z5007 u115 115),Z1203,Z1203⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5667 u100 100) u115 115),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩,⟨⟨Z679,Z4607,Z679,Z679⟩,⟨Z1484,(R Z5152 u115 115),Z1484,Z1484⟩,⟨Z2411,(R Z5846 u115 115),Z2411,Z2411⟩,⟨Z3633,Z7201,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3955 u115 115),Z7421,(R u1 Z38 1)⟩,⟨Z906,(R Z4796 u76 76),Z906,Z906⟩,⟨Z1788,Z5349,Z1788,Z1788⟩,⟨(R u118 Z2755 118),(R Z6815 u111 111),(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4162,Z7613,(R u71 Z318 71)⟩,⟨Z1067,(R Z4902 u76 76),Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z5550,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6905,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4442,Z7810,(R Z487 u76 76)⟩,⟨Z1229,Z5046,Z1229,Z1229⟩,⟨Z2189,(R Z5704 u100 100),Z2189,Z2189⟩,⟨Z3471,Z7026,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4683,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u27 Z1572 27),(R Z5186 u115 115),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6720,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3671,Z7227,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4001 u76 76) u100 100),(R Z7471 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u115 115),(R Z4829 u76 76),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1827,Z5369,Z1827,Z1827⟩,⟨Z2825,Z6848,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4202,Z7656,(R u7 Z335 7)⟩,⟨(R u118 Z1109 118),(R Z4940 u100 100),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2036,(R Z5597 u100 100),Z2036,Z2036⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6928,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4475 u100 100),Z7832,(R u28 Z552 28)⟩,⟨Z1288,Z5082,Z1288,Z1288⟩,⟨Z2239,Z5739,Z2239,Z2239⟩,⟨Z3525,Z7075,Z3525,Z3525⟩⟩,⟨⟨Z784,(R Z4738 u76 76),Z784,Z784⟩,⟨(R u28 Z1611 28),Z5241,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6741,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3754,Z7265,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4035 u76 76),Z7520,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z4849 u76 76),Z982,Z982⟩,⟨(R Z1893 u45 45),Z5397,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2860,(R Z6866 u111 111),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z367 71),Z4275,Z7704,(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4981,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),(R Z5638 u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6973,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4543,Z628,Z628⟩,⟨(R u27 Z1358 27),Z5126,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u124 Z2274 124),(R Z5779 u115 115),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3572,Z7154,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R Z4757 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6763,Z2635,Z2635⟩,⟨Z3795,Z7286,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R Z7291 u111 111),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4763 u76 76) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,Z6780,Z2669,Z2669⟩⟩,⟨⟨Z194,(R Z4048 u76 76),Z7539,Z194⟩,⟨(R u28 Z987 28),(R Z4856 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1899 109),(R Z5403 u115 115),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2874 u115 115),(R Z6875 u111 111),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u1 Z389 1),Z4291,Z7714,(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z4991 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5646 u115 115),Z2083,Z2083⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z641 109),(R Z4571 u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5132 u100 100),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z5787,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125)⟩,⟨Z3593,Z7181,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7366,(R u65 Z27 65)⟩,⟨Z887,(R Z4783 u76 76),Z887,Z887⟩,⟨Z1756,Z5336,Z1756,Z1756⟩,⟨Z2719,Z6802,Z2719,Z2719⟩⟩,⟨⟨Z294,Z4123,Z7587,Z294⟩,⟨(R Z1020 u92 92),(R Z4886 u76 76),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1954,(R Z5521 u100 100),Z1954,Z1954⟩,⟨(R u118 Z2908 118),Z6893,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z453,(R Z4403 u115 115),(R Z7791 u111 111),Z453⟩,⟨Z1210,(R Z5016 u115 115),Z1210,Z1210⟩,⟨(R u46 Z2154 46),(R Z5674 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3388,Z7009,Z3388,Z3388⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4650,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5160 u115 115),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2426,(R Z5854 u115 115),Z2426,Z2426⟩,⟨Z3644,Z7207,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u76 76),Z7435,(R u65 Z62 65)⟩,⟨Z912,(R Z4816 u76 76),Z912,Z912⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5356 u100 100),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6821,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4171 u115 115),(R Z7624 u111 111),(R u71 Z324 71)⟩,⟨Z1075,Z4911,Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z5571,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6912,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4451 u115 115),Z7818,(R Z492 u76 76)⟩,⟨Z1234,Z5062,Z1234,Z1234⟩,⟨Z2200,(R Z5712 u115 115),Z2200,Z2200⟩,⟨Z3495,Z7045,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z742 71),(R Z4699 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1588,Z5198,Z1588,Z1588⟩,⟨(R u57 Z2512 57),Z6726,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7237,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u76 76),Z7490,(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z4835 u76 76),Z971,Z971⟩,⟨Z1832,Z5376,Z1832,Z1832⟩,⟨Z2832,Z6854,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),Z4227,Z7662,(R u7 Z340 7)⟩,⟨(R u118 Z1121 118),Z4946,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2049,Z5611,Z2049,Z2049⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6940,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4495 u100 100) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5103 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2244,Z5758,Z2244,Z2244⟩,⟨Z3545,Z7112,Z3545,Z3545⟩⟩,⟨⟨Z799,(R Z4744 u76 76),Z799,Z799⟩,⟨Z1640,(R Z5251 u100 100),Z1640,Z1640⟩,⟨(R u118 Z2598 118),Z6749,(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3763,Z7270,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7299,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4768 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨Z2676,Z6785,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,Z7547,(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,(R Z4862 u76 76),Z997,Z997⟩,⟨(R u109 Z1911 109),(R Z5408 u115 115),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4299,Z7772,(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z4997 u100 100) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5658 u100 100) u115 115),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4586,Z653,Z653⟩,⟨(R u28 Z1411 28),(R Z5137 u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5810 u115 115),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3613,Z7193,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7378,(R u65 Z31 65)⟩,⟨Z894,(R Z4788 u76 76),Z894,Z894⟩,⟨(R Z1762 u100 100),Z5341,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6807,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4138,Z7601,(R u7 Z302 7)⟩,⟨Z1032,(R Z4891 u76 76),Z1032,Z1032⟩,⟨Z1963,(R Z5531 u100 100),Z1963,Z1963⟩,⟨(R u118 Z2916 118),Z6897,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨Z472,Z4426,Z7798,Z472⟩,⟨Z1219,(R Z5024 u115 115),Z1219,Z1219⟩,⟨Z2171,(R Z5689 u100 100),Z2171,Z2171⟩,⟨Z3425,Z7016,Z3425,Z3425⟩⟩,⟨⟨Z705,Z4659,Z705,Z705⟩,⟨(R u27 Z1554 27),Z5175,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2459,Z6713,Z2459,Z2459⟩,⟨Z3651,Z7218,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3987 u76 76),Z7456,(R u65 Z66 65)⟩,⟨Z916,(R (R Z4821 u76 76) u115 115),Z916,Z916⟩,⟨Z1820,(R Z5360 u100 100),Z1820,Z1820⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6831,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4178,(R Z7630 u111 111),(R u71 Z328 71)⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5587 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6919,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4459,(R Z7824 u111 111),(R Z541 u76 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5068 u115 115),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2214,Z5718,Z2214,Z2214⟩,⟨Z3501,Z7052,Z3501,Z3501⟩⟩,⟨⟨Z770,Z4719,Z770,Z770⟩,⟨(R Z1600 u91 91),Z5205,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),Z6732,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7258,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z162,(R Z4022 u76 76),(R Z7498 u111 111),Z162⟩,⟨(R u28 Z975 28),(R (R Z4840 u76 76) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,Z5381,Z1836,Z1836⟩,⟨Z2842,Z6858,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4251,Z7669,(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z4951,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,Z5616,Z2054,Z2054⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u28 Z563 28),(R Z4510 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5115 u100 100),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2251,Z5770,Z2251,Z2251⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩,⟨⟨(R Z806 u76 76),(R Z4748 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5258,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2610 u122 122),Z6755,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3780,(R Z7275 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7335,(R u65 Z19 65)⟩,⟨Z873,(R Z4773 u76 76),Z873,Z873⟩,⟨Z1729,(R Z5306 u115 115),Z1729,Z1729⟩,⟨Z2685,Z6791,Z2685,Z2685⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4071,Z7567,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1003,(R Z4869 u76 76),Z1003,Z1003⟩,⟨Z1925,Z5414,Z1925,Z1925⟩,⟨Z2897,Z6884,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4311,Z7778,(R u65 Z427 65)⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5663 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩,⟨⟨Z663,Z4599,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5148,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5842,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3619,Z7198,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7402,Z35⟩,⟨Z902,(R Z4793 u76 76),Z902,Z902⟩,⟨Z1773,Z5346,Z1773,Z1773⟩,⟨(R u118 Z2749 118),Z6812,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u7 Z310 7),Z4147,Z7605,(R u7 Z310 7)⟩,⟨Z1054,(R (R Z4897 u76 76) u115 115),Z1054,Z1054⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨(R Z2929 u128 128),Z6901,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z484,Z4434,Z7802,Z484⟩,⟨Z1225,Z5039,Z1225,Z1225⟩,⟨(R Z2186 u122 122),(R (R Z5699 u100 100) u115 115),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3455,Z7021,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z714 7),Z4671,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,Z5182,Z1563,Z1563⟩,⟨Z2498,Z6717,Z2498,Z2498⟩,⟨Z3665,Z7223,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),Z7461,(R u65 Z70 65)⟩,⟨Z940,(R (R Z4826 u76 76) u100 100),Z940,Z940⟩,⟨Z1824,Z5366,Z1824,Z1824⟩,⟨(R u126 (R u118 Z2816 118) 126),Z6835,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4191,Z7653,(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4932 u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5592 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6924,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z548,(R Z4471 u100 100),Z7829,Z548⟩,⟨(R u121 Z1279 121),Z5078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5735,Z2224,Z2224⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩,⟨⟨Z779,(R Z4734 u76 76),Z779,Z779⟩,⟨(R Z1604 u91 91),(R Z5235 u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,⟨Z3750,(R Z7262 u111 111),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z166,(R Z4028 u76 76),Z7513,Z166⟩,⟨(R u28 Z979 28),(R (R Z4845 u76 76) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1842,Z5386,Z1842,Z1842⟩,⟨Z2851,Z6862,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z364 71),(R Z4267 u100 100),Z7700,(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z4972,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z5634,Z2070,Z2070⟩,⟨(R (R Z3234 u61 61) u64 64),Z6965,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5121,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2260,Z5775,Z2260,Z2260⟩,⟨Z3566,Z7150,Z3566,Z3566⟩⟩,⟨⟨Z811,(R Z4754 u76 76),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5270,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z6760,Z2629,Z2629⟩,⟨Z3786,Z7283,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z7339,(R u65 Z23 65)⟩,⟨Z882,(R Z4778 u76 76),Z882,Z882⟩,⟨Z1743,Z5330,Z1743,Z1743⟩,⟨(R u124 Z2703 124),Z6797,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z269,Z4099,Z7583,Z269⟩,⟨Z1012,(R Z4875 u76 76),Z1012,Z1012⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨(R Z2903 u64 64),Z6888,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z436,(R Z4376 u100 100),Z7785,Z436⟩,⟨Z1205,Z5009,Z1205,Z1205⟩,⟨Z2136,(R Z5668 u100 100),Z2136,Z2136⟩,⟨Z3382,Z7004,Z3382,Z3382⟩⟩,⟨⟨Z680,Z4610,Z680,Z680⟩,⟨Z1485,Z5153,Z1485,Z1485⟩,⟨Z2418,Z5847,Z2418,Z2418⟩,⟨Z3635,Z7202,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u76 76),Z7425,(R u1 Z39 1)⟩,⟨Z907,(R Z4798 u76 76),Z907,Z907⟩,⟨Z1790,Z5351,Z1790,Z1790⟩,⟨Z2757,Z6816,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4163,Z7614,(R u71 Z319 71)⟩,⟨Z1070,Z4905,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5558,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6906,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4443,Z7811,(R Z488 u76 76)⟩,⟨Z1230,(R Z5047 u115 115),Z1230,Z1230⟩,⟨Z2190,(R Z5706 u100 100),Z2190,Z2190⟩,⟨Z3472,(R Z7035 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),Z4690,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1577,Z5187,Z1577,Z1577⟩,⟨(R (R Z2505 u111 111) u128 128),Z6722,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3689,Z7229,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4002 u76 76) u100 100),Z7472,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4831 u76 76),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1828,Z5370,Z1828,Z1828⟩,⟨Z2826,Z6849,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4203,(R Z7657 u111 111),(R u7 Z336 7)⟩,⟨(R u118 Z1112 118),Z4941,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z6929 u111 111),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z553,(R Z4478 u100 100),(R Z7834 u111 111),Z553⟩,⟨(R u28 Z1291 28),(R Z5083 u115 115),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2240 u111 111),(R Z5744 u115 115),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3527,Z7094,Z3527,Z3527⟩⟩,⟨⟨Z787,(R (R Z4739 u76 76) u100 100),Z787,Z787⟩,⟨(R u28 Z1612 28),(R Z5242 u115 115),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2584 u58 58),Z6743,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3756,Z7266,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4038 u76 76),Z7532,(R Z190 u100 100)⟩,⟨Z983,(R Z4850 u76 76),Z983,Z983⟩,⟨Z1894,(R Z5398 u115 115),Z1894,Z1894⟩,⟨Z2865,Z6867,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z368 71),Z4278,Z7705,(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z5640,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6974,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z629 109),Z4551,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u27 Z1367 27),(R Z5127 u100 100),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 Z2280 124),(R Z5780 u115 115),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3583,Z7156,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z840 65),(R Z4758 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,Z6764,Z2637,Z2637⟩,⟨Z3799,(R Z7287 u111 111),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,Z7292,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4764 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5293 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6781,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4051,Z7541,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),(R Z4858 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1902 109),Z5404,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2875,Z6876,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),(R Z4295 u115 115),Z7769,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z4992 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5653 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,(R Z6979 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u109 Z644 109),Z4575,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 (R u27 Z1400 27) 28),(R (R Z5133 u100 100) u115 115),(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R Z5802 u115 115),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125)⟩,⟨Z3594,Z7183,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7370,(R u65 Z28 65)⟩,⟨Z888,(R Z4785 u76 76),Z888,Z888⟩,⟨(R Z1759 u100 100),Z5337,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,(R Z6803 u111 111),Z2735,Z2735⟩⟩,⟨⟨Z295,Z4126,Z7597,Z295⟩,⟨(R Z1021 u92 92),(R Z4888 u76 76),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u118 Z1956 118),(R Z5522 u100 100),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2910,Z6894,Z2910,Z2910⟩⟩,⟨⟨Z456,Z4411,Z7792,Z456⟩,⟨Z1213,Z5017,Z1213,Z1213⟩,⟨(R Z2160 u58 58),(R Z5679 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3390,Z7010,Z3390,Z3390⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4651,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5172,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2427 u45 45),(R Z5856 u115 115),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3645,Z7213,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u76 76),Z7437,(R u65 Z63 65)⟩,⟨Z913,(R Z4817 u76 76),Z913,Z913⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5357 u100 100),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6822,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u115 115),Z7625,(R u71 Z325 71)⟩,⟨Z1076,Z4914,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5576,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6913,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u27 Z503 27),Z4454,(R Z7820 u111 111),(R u27 Z503 27)⟩,⟨Z1235,Z5063,Z1235,Z1235⟩,⟨Z2207,Z5713,Z2207,Z2207⟩,⟨Z3496,Z7046,Z3496,Z3496⟩⟩,⟨⟨(R u71 Z745 71),(R Z4706 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1589,Z5199,Z1589,Z1589⟩,⟨(R u57 Z2515 57),Z6729,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,Z7239,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u76 76),Z7492,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),(R Z4837 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1833,(R Z5377 u115 115),Z1833,Z1833⟩,⟨Z2834,Z6855,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),Z4231,Z7663,(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R Z4947 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2050,(R Z5612 u115 115),Z2050,Z2050⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6941,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4498 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5105,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2246,Z5760,Z2246,Z2246⟩,⟨Z3546,Z7120,Z3546,Z3546⟩⟩,⟨⟨Z800,(R Z4745 u76 76),Z800,Z800⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5253 u100 100) u115 115),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u118 Z2599 118),Z6751,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3775,Z7271,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,Z7300,(R u1 Z16 1)⟩,⟨Z859,(R Z4770 u76 76),Z859,Z859⟩,⟨Z1723,Z5300,Z1723,Z1723⟩,⟨Z2678,Z6786,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4060,Z7548,(R u71 (R u65 Z221 65) 71)⟩,⟨Z999,(R (R Z4863 u76 76) u115 115),Z999,Z999⟩,⟨(R u109 Z1914 109),(R Z5409 u115 115),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2884,Z6880,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z4300,Z7774,(R u65 Z421 65)⟩,⟨Z1177,(R Z4998 u100 100),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z5659 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6984,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4587,Z654,Z654⟩,⟨(R (R u28 Z1420 28) u60 60),Z5138,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5838 u115 115),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3614,Z7194,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7381,(R u65 Z32 65)⟩,⟨Z895,(R Z4789 u76 76),Z895,Z895⟩,⟨Z1763,Z5342,Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z6809,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4139,(R Z7602 u111 111),(R u7 Z306 7)⟩,⟨Z1044,(R Z4893 u76 76),Z1044,Z1044⟩,⟨(R u118 Z1966 118),Z5532,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2917 118),(R Z6898 u111 111),(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨Z473,Z4427,Z7799,Z473⟩,⟨Z1220,Z5036,Z1220,Z1220⟩,⟨Z2177,(R Z5690 u100 100),Z2177,Z2177⟩,⟨Z3427,Z7017,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4662,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,Z5177,Z1556,Z1556⟩,⟨Z2463,Z6714,Z2463,Z2463⟩,⟨Z3658,Z7219,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3988 u76 76),Z7457,(R u65 Z67 65)⟩,⟨Z917,(R Z4822 u76 76),Z917,Z917⟩,⟨Z1821,(R Z5362 u100 100),Z1821,Z1821⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6832,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4179,Z7634,(R u71 Z329 71)⟩,⟨Z1088,(R Z4925 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5588 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4466,Z7825,(R (R Z543 u76 76) u91 91)⟩,⟨(R u121 Z1268 121),Z5075,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z5732,Z2215,Z2215⟩,⟨Z3503,Z7059,Z3503,Z3503⟩⟩,⟨⟨Z771,Z4726,Z771,Z771⟩,⟨(R Z1601 u91 91),Z5207,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2550 121),Z6733,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,Z7259,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,(R Z4023 u76 76),Z7499,Z163⟩,⟨Z976,(R (R Z4842 u76 76) u100 100),Z976,Z976⟩,⟨Z1837,Z5383,Z1837,Z1837⟩,⟨Z2848,Z6859,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4262,Z7673,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z4966,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z5624,Z2055,Z2055⟩,⟨Z3231,Z6957,Z3231,Z3231⟩⟩,⟨⟨Z564,(R Z4511 u100 100),Z564,Z564⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5117,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2253,Z5771,Z2253,Z2253⟩,⟨Z3551,Z7147,Z3551,Z3551⟩⟩,⟨⟨(R Z807 u76 76),(R Z4750 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5261,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,⟨Z3782,Z7276,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7336,(R u65 Z20 65)⟩,⟨Z875,(R Z4774 u76 76),Z875,Z875⟩,⟨Z1734,Z5327,Z1734,Z1734⟩,⟨Z2689,Z6793,Z2689,Z2689⟩⟩,⟨⟨Z247,(R Z4074 u100 100),Z7579,Z247⟩,⟨Z1006,(R Z4870 u76 76),Z1006,Z1006⟩,⟨Z1928,Z5416,Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),Z6885,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4370,(R Z7779 u111 111),(R u65 Z428 65)⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨(R u121 Z2125 121),(R Z5665 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,Z6990,Z3373,Z3373⟩⟩,⟨⟨(R u46 Z667 46),(R Z4602 u115 115),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5150,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5843 u115 115),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3620,(R Z7199 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7403,(R u1 Z36 1)⟩,⟨Z904,(R (R Z4794 u76 76) u115 115),Z904,Z904⟩,⟨Z1779,(R Z5347 u115 115),Z1779,Z1779⟩,⟨(R u118 Z2751 118),Z6813,(R u118 Z2751 118),(R u118 Z2751 118)⟩⟩,⟨⟨(R u7 Z314 7),Z4151,Z7607,(R u7 Z314 7)⟩,⟨Z1058,(R Z4898 u76 76),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R Z5546 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6903,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,Z4435,Z7808,Z485⟩,⟨Z1226,Z5041,Z1226,Z1226⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5701 u100 100) u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z4675 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1566 27),(R Z5183 u115 115),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6718,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3668,(R Z7224 u111 111),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u76 76),Z7466,(R u65 Z71 65)⟩,⟨Z944,(R Z4827 u76 76),Z944,Z944⟩,⟨Z1825,Z5367,Z1825,Z1825⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6837,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4199,Z7654,(R u71 Z333 71)⟩,⟨Z1103,Z4938,Z1103,Z1103⟩,⟨(R Z2024 u111 111),(R (R Z5593 u100 100) u115 115),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4472 u100 100),(R Z7830 u111 111),(R u28 Z549 28)⟩,⟨(R u121 Z1280 121),Z5079,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z5737,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3519,Z7073,Z3519,Z3519⟩⟩,⟨⟨Z780,(R Z4735 u76 76),Z780,Z780⟩,⟨(R Z1605 u91 91),Z5237,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z6739,Z2576,Z2576⟩,⟨Z3752,Z7263,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4030 u76 76) u115 115),Z7515,Z179⟩,⟨Z980,(R (R Z4846 u76 76) u100 100),Z980,Z980⟩,⟨Z1844,Z5387,Z1844,Z1844⟩,⟨Z2853,Z6864,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z365 71),Z4271,Z7701,(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z4978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z5635,Z2071,Z2071⟩,⟨Z3255,(R Z6968 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R Z621 u45 45),(R Z4535 u115 115),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5122 u115 115),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2269,Z5776,Z2269,Z2269⟩,⟨Z3568,Z7151,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z4755 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6761 u111 111),Z2632,Z2632⟩,⟨Z3787,(R Z7284 u111 111),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R Z7340 u111 111),(R u65 Z24 65)⟩,⟨Z883,(R (R Z4779 u76 76) u115 115),Z883,Z883⟩,⟨Z1744,Z5331,Z1744,Z1744⟩,⟨(R u124 Z2707 124),Z6798,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z288,(R Z4103 u115 115),Z7584,Z288⟩,⟨Z1015,(R Z4883 u76 76),Z1015,Z1015⟩,⟨(R Z1947 u54 54),Z5514,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6889,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4379,Z7786,Z440⟩,⟨Z1206,Z5011,Z1206,Z1206⟩,⟨(R u46 Z2141 46),(R Z5669 u100 100),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨Z683,Z4611,Z683,Z683⟩,⟨Z1487,Z5154,Z1487,Z1487⟩,⟨Z2420,Z5849,Z2420,Z2420⟩,⟨Z3639,Z7203,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),Z7426,(R u1 Z41 1)⟩,⟨Z908,(R Z4813 u76 76),Z908,Z908⟩,⟨Z1791,(R Z5352 u100 100),Z1791,Z1791⟩,⟨Z2758,Z6817,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z4166,(R Z7615 u111 111),(R u71 Z320 71)⟩,⟨Z1072,Z4908,Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z5566,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6909,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z489 u76 76),Z4446,Z7813,(R Z489 u76 76)⟩,⟨Z1231,Z5057,Z1231,Z1231⟩,⟨Z2194,Z5708,Z2194,Z2194⟩,⟨Z3473,Z7038,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z733 71),Z4691,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1581,Z5189,Z1581,Z1581⟩,⟨(R (R Z2506 u110 110) u128 128),Z6723,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3690,Z7231,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4003 u76 76) u100 100),Z7481,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z4832 u76 76),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1829,Z5372,Z1829,Z1829⟩,⟨Z2827,Z6850,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),Z4211,Z7658,(R u7 Z337 7)⟩,⟨Z1114,Z4942,Z1114,Z1114⟩,⟨Z2042,Z5601,Z2042,Z2042⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6937,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4486 u100 100),Z7844,(R u28 Z554 28)⟩,⟨(R u28 Z1302 28),Z5085,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u111 111),Z5754,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3530,Z7100,Z3530,Z3530⟩⟩,⟨⟨Z788,(R Z4740 u76 76),Z788,Z788⟩,⟨Z1614,Z5243,Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z6744,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3757,Z7267,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4039 u76 76),Z7534,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z984 28),(R Z4852 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1895 u45 45),Z5399,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2866,Z6868,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z369 71),Z4280,Z7707,(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z4986 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z5642,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6975,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z631,Z4555,Z631,Z631⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5128 u100 100),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5782 u115 115),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3585,Z7158,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R Z4759 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2638,Z6767,Z2638,Z2638⟩,⟨Z3801,Z7288,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31597 ok31597)
