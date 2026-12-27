import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32006 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754091852234763) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 8265096202707324796972) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 855780694075883568) (lf 125907840311491) (lf 125907840311491)) (lf 131407411765419)) (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 1026919679140855860) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 1044916486805815308) (lf 114912724033677) (lf 114912724033677)) (lf 958517)) (node (node (lf 1220629) (lf 8486466127796380549144) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 9371954898024021098554) (lf 7449468971) (lf 7449468971)) (node (lf 5839052823) (lf 1044925284241145888) (lf 5839052823) (lf 5839052823)) (lf 3309863)) (node (node (lf 120407194837147) (lf 7822230227550390878248) (lf 120407194837147) (lf 120407194837147)) (node (lf 991285) (lf 1008923972329013334) (lf 991285) (lf 991285)) (node (lf 140202699612319) (lf 8191246185913173721150) (lf 140202699612319) (lf 140202699612319)) (lf 3359083))) (node (node (node (lf 1335431) (lf 981884783385329718) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1080958476622889004) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 5534689829625983565832) (lf 118211393151171) (lf 118211393151171)) (lf 110621361578709332299202606)) (node (node (lf 385031) (lf 6715389545532692463640) (lf 385031) (lf 385031)) (node (lf 8560081976655523119240) (lf 837769594302578742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448523) (lf 7305703363693911605260) (lf 14027448523) (lf 14027448523)) (lf 1720444884832075838)) (node (node (lf 6641530511650192507012) (lf 1143997876692516888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688749) (lf 9371900864724097204300) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885273) (lf 7305703376888051138596) (lf 8120885273) (lf 8120885273)) (lf 3309881)) (node (node (lf 1279039888305635340) (lf 8855256902879259574312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 1008926171352268890) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 8781650087062056714310) (lf 123709957996704) (lf 123709957996704)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 112159515148364) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 7896125296833490157620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663561) (lf 6494019600652427411464) (lf 663561) (lf 663561)) (lf 9372026984762366017710)) (node (node (lf 1695903) (lf 9371756720948718764056) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8265105215404137693238) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965201) (lf 1044939577087213588) (lf 7583965201) (lf 7583965201)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 810733702887145500) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328744) (lf 8412679184486756958292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12765696389844703002650) (lf 7305793449980110340134) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3342663)) (node (node (lf 2080595991) (lf 8043744278822639026216) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1053967665184194660) (lf 105015911309487) (lf 105015911309487)) (lf 127558718357668) (lf 702645114081869848))) (node (node (node (lf 1630343) (lf 123154362990688) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 8412679166894570913844) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768067) (lf 1044943974328483848) (lf 129207314768067) (lf 129207314768067)) (lf 132507124957360)) (node (node (lf 11879456909) (lf 837753101628162072) (lf 11879456909) (lf 11879456909)) (node (lf 11879686315) (lf 7822338323837052616762) (lf 11879686315) (lf 11879686315)) (node (lf 6107603027) (lf 7453340372176197894166) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 88520954929301) (lf 8412724189696705167388) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309015) (lf 9371972926716181774420) (lf 4228309015) (lf 4228309015)) (node (lf 105785658228184424664121374) (lf 8191210149419573297200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490139)) (node (node (lf 8191210140627843104918) (lf 7896017206044386557996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 792710508083281932) (lf 1597507) (lf 1597507)) (lf 1071984270166769830) (lf 819740903148535836)))) (node (node (node (node (lf 286731) (lf 963869285632622644) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 9371900847131911159852) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 127555160989744) (lf 125907840311429) (lf 125907840311429)) (lf 15772237994)) (node (node (lf 81000834017446539126980612) (lf 702645112806801432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 1053941276905127988) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968211596) (lf 6493929530858903093260) (lf 114362968211596) (lf 114362968211596)) (lf 1892567)) (node (node (lf 46732801187861) (lf 9371909843336049639448) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 9371981919621785370682) (lf 11879702699) (lf 11879702699)) (node (lf 14967038103) (lf 7231979448788838760480) (lf 14967038103) (lf 14967038103)) (lf 3309867)) (node (node (lf 120409073901723) (lf 8412526037910170271784) (lf 120409073901723) (lf 120409073901723)) (node (lf 991257) (lf 1026938370838528086) (lf 991257) (lf 991257)) (node (lf 9371954918371161129118) (lf 8191291221909447508030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3285391))) (node (node (node (lf 1597579) (lf 100063611633671) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 7822239241346715402292) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 7010483398720960593928) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192090831)) (node (node (lf 1187979) (lf 8043555118842196099096) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 8633995060882726027318) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7674701295563557027852) (lf 13893198023) (lf 13893198023)) (lf 17114718399)) (node (node (lf 30238650343447) (lf 8264898035527627112476) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703085) (lf 1008918474770874444) (lf 7583703085) (lf 7583703085)) (node (lf 991317) (lf 1044957170347261988) (lf 991317) (lf 991317)) (lf 3473723)) (node (node (lf 10805813403) (lf 7896044225443127574568) (lf 10805813403) (lf 10805813403)) (node (lf 1532061) (lf 1053962167626055770) (lf 1532061) (lf 1532061)) (lf 7181475939) (lf 3416479))) (node (node (node (lf 11074117765) (lf 1008922874092453972) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8855355988668131672116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 7674638242969750470664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372022478413690945710)) (node (node (lf 1140957193) (lf 7896026202248525037592) (lf 1140957193) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 981884782378696758) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353743) (lf 7010483406417541988374) (lf 132506252353743) (lf 132506252353743)) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 8633895967397272535068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961228892078224) (lf 963886876543598676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14899962058) (lf 7010555475006696325162) (lf 14899962058) (lf 14899962058)) (lf 3391821)) (node (node (lf 6375596055) (lf 8634040089182418419752) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 1053968764695822438) (lf 140200551866527) (lf 140200551866527)) (lf 1612349146651181094) (lf 810731505138958360))) (node (node (node (lf 684626317392527492) (lf 1053968765970890854) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6715398561535624495238) (lf 963869284357554228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058123378647646346) (lf 5682263784414951669772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958563)) (node (node (lf 14026940553) (lf 8855355973274968883224) (lf 14026940553) (lf 14026940553)) (node (lf 11879686309) (lf 8265096210403906191418) (lf 11879686309) (lf 11879686309)) (node (lf 5704933445) (lf 1044943975268007958) (lf 5704933445) (lf 5704933445)) (lf 3440925)) (node (node (lf 720660063086346376) (lf 9371954881531346681884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292327) (lf 9371981933915436531796) (lf 12819292327) (lf 12819292327)) (node (lf 123710025195727) (lf 1044942877501194288) (lf 123710025195727) (lf 123710025195727)) (lf 3408225)) (node (node (lf 6509830169) (lf 810742498980167724) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 891789700288266252) (lf 13356277955) (lf 13356277955)) (lf 132506789388457) (lf 774711504212951080)))) (node (node (node (node (lf 548899) (lf 98965107179572) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8486484153190006341676) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 891820486613844036) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826572574827)) (node (node (lf 6346382602072256233604) (lf 6715371531134182948888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104984289447) (lf 7527109351664846848054) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 7010501415318493364236) (lf 6376005711) (lf 6376005711)) (lf 1040507)) (node (node (lf 117110136283283) (lf 8486511163792654336024) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1080966173204283450) (lf 11745452199) (lf 11745452199)) (node (lf 712789) (lf 1044939577892519968) (lf 712789) (lf 712789)) (lf 3522861)) (node (node (lf 8043618172539944263818) (lf 9371756729744811786280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 9371981935014948159574) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 7674737355146901635140) (lf 6510338129) (lf 6510338129)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1144014369970962486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 8412535051706494795828) (lf 95119098552453) (lf 95119098552453)) (node (lf 581701) (lf 1044925282630533128) (lf 581701) (lf 581701)) (lf 140203907735759)) (node (node (lf 1695889) (lf 6862999526919656341528) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 8043735279319965663286) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 8191246158425383026700) (lf 16040714439) (lf 16040714439)) (lf 3227907)) (node (node (lf 84023517546408279848181766) (lf 8412490002516081475612) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 8855473095452583051340) (lf 97318524526761) (lf 97318524526761)) (node (lf 794649) (lf 7453277330577507614758) (lf 794649) (lf 794649)) (lf 3350935)) (node (node (lf 10805813389) (lf 7896125290236420390952) (lf 10805813389) (lf 10805813389)) (node (lf 102266662387868) (lf 1144034160576233562) (lf 102266662387868) (lf 102266662387868)) (lf 1603345245797105732) (lf 3539325))) (node (node (node (lf 13221798021) (lf 1008923973604081750) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 8265096207105371308084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 7305766411889671651336) (lf 120410416455883) (lf 120410416455883)) (lf 202317723713584)) (node (node (lf 2214731785) (lf 8486322012608304431128) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 8634103147273783115830) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 6493992586751244533782) (lf 132506252353681) (lf 132506252353681)) (lf 3326223)) (node (node (lf 1677910025) (lf 7822338307344378200092) (lf 1677910025) (lf 1677910025)) (node (lf 1482805) (lf 8412724220483030745172) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 7674701312056231444522) (lf 122060489179290) (lf 122060489179290)) (lf 3342673)) (node (node (lf 12819112095) (lf 981877085797302312) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196232862) (lf 9372026982006338224234) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 131407277777063) (lf 954846692946640920))) (node (node (node (lf 106507) (lf 1144040758518464614) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 981883682867068980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 6272559594774731063308) (lf 44535388921869) (lf 44535388921869)) (lf 1007667)) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 8265105217603160948794) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745044) (lf 7010510430214329516058) (lf 1745044) (lf 1745044)) (lf 3178785)) (node (node (lf 87971199107208) (lf 1080949680529866780) (lf 87971199107208) (lf 87971199107208)) (node (lf 450613) (lf 1080980466855444564) (lf 450613) (lf 450613)) (node (lf 140202833862871) (lf 1071984266475061296) (lf 140202833862871) (lf 140202833862871)) (lf 3424613)) (node (node (lf 123705863954585) (lf 8633895976193365557292) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 855768599447978010) (lf 1613893) (lf 1613893)) (lf 131957033582760) (lf 1026913083346157608)))) (node (node (node (node (lf 1204357) (lf 837769595577647158) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1026915281094344748) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 6051162634893771505672) (lf 1630279) (lf 1630279)) (lf 69826572574767)) (node (node (lf 7527046286980775231620) (lf 8264898033328603856920) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 128104447385737) (lf 8264979114614571089974) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 7010528436916257636364) (lf 7449731147) (lf 7449731147)) (lf 25502367860)) (node (node (lf 99516071190661) (lf 1026904285978066968) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 8043735291414593568844) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 1044926384021225508) (lf 8120967255) (lf 8120967255)) (lf 3391797)) (node (node (lf 18143888236557) (lf 7896026211044618059816) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104749883086422042) (lf 1080981566367072342) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457250336) (lf 1044946177512521798) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 102263642062906) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 819754096281436212) (lf 125905424130181) (lf 125905424130181)) (node (lf 581641) (lf 7453232278088559411208) (lf 581641) (lf 581641)) (lf 131407411994799)) (node (node (lf 1302663) (lf 8412526029114077249560) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 8634031089679745056822) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223437) (lf 8781397857995132813332) (lf 6510223437) (lf 6510223437)) (lf 3178761)) (node (node (lf 118207768879251) (lf 8264952078723155656732) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 9372026965513663807564) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232909905947) (lf 7305766428382346068006) (lf 52232909905947) (lf 52232909905947)) (lf 3211591)) (node (node (lf 2214846491) (lf 8265096200508301541416) (lf 2214846491) (lf 2214846491)) (node (lf 8523341883) (lf 9371999954911015813216) (lf 8523341883) (lf 8523341883)) (lf 128108474179749) (lf 3441023))) (node (node (node (lf 581639) (lf 1035947770391609434) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 954862085102796852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 7305793433487435923464) (lf 129207314784459) (lf 129207314784459)) (lf 132507192074417)) (node (node (lf 5436088337) (lf 9371765728147973521432) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458380) (lf 9371981917422762115126) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8855446076609906966672) (lf 6494019608349008805910) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3277079)) (node (node (lf 204821) (lf 954848890963263516) (lf 204821) (lf 204821)) (node (lf 12148056213) (lf 9371954912317672259668) (lf 12148056213) (lf 12148056213)) (node (lf 53332690034719) (lf 1044943976610185258) (lf 53332690034719) (lf 53332690034719)) (lf 3490133)) (node (node (lf 14966579355) (lf 1053934679835361320) (lf 14966579355) (lf 14966579355)) (node (lf 516129) (lf 666609718919331852) (lf 516129) (lf 516129)) (lf 16040911047) (lf 1008889888743620632))) (node (node (node (lf 1155211) (lf 139647037456504) (lf 1155211) (lf 1155211)) (node (lf 22542605918217) (lf 1008905280631341108) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 7305577262904345001996) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13651140117477859147826)) (node (node (lf 10134659219) (lf 954846691940007960) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8634058113476532584506) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 8191210137324945391642) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 50031738724379) (lf 7895981175048344272936) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 981902374564741206) (lf 991287) (lf 991287)) (node (lf 122610245099727) (lf 8191237178713918963774) (lf 122610245099727) (lf 122610245099727)) (lf 3359079)) (node (node (lf 123705863905425) (lf 837764096744439852) (lf 123705863905425) (lf 123705863905425)) (node (lf 6778691653) (lf 855771898385514528) (lf 6778691653) (lf 6778691653)) (lf 13355992209000575549514) (lf 819749699509993516))))) (node (node (node (node (node (lf 155653) (lf 819754097556504628) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 8412670155297269645356) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377182403) (lf 936845487368699952) (lf 125908377182403) (lf 125908377182403)) (lf 15973834954)) (node (node (lf 24740957921293) (lf 7822122132363240767512) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786647049) (lf 9371972909123995729972) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260804) (lf 8781316788803793485836) (lf 114362968260804) (lf 114362968260804)) (lf 2089191)) (node (node (lf 29139004497941) (lf 8634040080386325397528) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 1026922977675739194) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 7010510433512864399392) (lf 52232641372183) (lf 52232641372183)) (lf 3326247)) (node (node (lf 102814874558611) (lf 7896017203845363302440) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120606745) (lf 9371954913417183887446) (lf 8120606745) (lf 8120606745)) (node (lf 9371954918371161194702) (lf 1044943977952362558) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391851))) (node (node (node (lf 1597575) (lf 981884783653765174) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1144008871808794668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 5903633718300100444168) (lf 127007486173379) (lf 127007486173379)) (lf 110621361574202983892762670)) (node (node (lf 385055) (lf 6862963498122637312024) (lf 385055) (lf 385055)) (node (lf 1044928033423917192) (lf 7822338321638029361206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448519) (lf 1044931879968833548) (lf 14027448519) (lf 14027448519)) (lf 1720444884831944766)) (node (node (lf 7822122132367603810436) (lf 6715371533333206204444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 963882478497087564) (lf 7583703087) (lf 7583703087)) (node (lf 794709) (lf 1044931881579446308) (lf 794709) (lf 794709)) (lf 3359035)) (node (node (lf 1279038238836817932) (lf 819747499211669544) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 1026940569861783642) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709957996704) (lf 1071984267951456326) (lf 123709957996704) (lf 123709957996704)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 963886877550231636) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 8265060178308352278580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 7231916385199915925512) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 6863008534118911098904) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 8486466144289054965814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298487312) (lf 1044942875622146068) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195149)) (node (node (lf 7895918115861830975622) (lf 9371756723147742019612) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 8486466160781729382484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12765696389844702937114) (lf 7674728331454972461094) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195211)) (node (node (lf 4228112411) (lf 8265105207707556298792) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 9371999957110039068772) (lf 105015911309471) (lf 105015911309471)) (lf 1892455) (lf 756688309341978648))) (node (node (node (lf 79790579942186610048679940) (lf 123154631426144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 8486466143189543338036) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 1044949471886704648) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367650955440)) (node (node (lf 14026940557) (lf 9371783742546483036184) (lf 14026940557) (lf 14026940557)) (node (lf 11611234469) (lf 918836586618650682) (lf 11611234469) (lf 11611234469)) (node (lf 6107619411) (lf 7674701301061115166742) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 84122774184073) (lf 8486511165991677591580) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691307031) (lf 8634112170965712289876) (lf 3691307031) (lf 3691307031)) (node (lf 105785658228184424395685918) (lf 1044939578966261808) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277151)) (node (node (lf 1318945) (lf 8264952087519248678956) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 792710508485935116) (lf 4765294659) (lf 4765294659)) (lf 132506789404901) (lf 819740903416971292)))) (node (node (node (node (lf 548875) (lf 1008905281637974068) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8486466138791496826924) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 936853183950094398) (lf 125908377182341) (lf 125908377182341)) (lf 130857655943338)) (node (node (lf 112710479126669) (lf 9371648634557661675544) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919941079177) (lf 9371999930721760002100) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 1892535)) (node (node (lf 99516071190675) (lf 8265123213309972791320) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 8855491099955487916090) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 7305766425083811184672) (lf 14430036119) (lf 14430036119)) (lf 3375405)) (node (node (lf 120409073868947) (lf 8486313014205142695976) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120508441) (lf 9371972927815693402198) (lf 8120508441) (lf 8120508441)) (node (lf 9371954918370892693662) (lf 1044949475510583358) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309935))) (node (node (node (lf 1335443) (lf 100064618807350) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 7896026217641687826484) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575865442438) (lf 8191075019440519381000) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192090799)) (node (node (lf 1187975) (lf 774702706844860440) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 918834387595395126) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8191210129628363997196) (lf 14966972619) (lf 14966972619)) (lf 140203773386943)) (node (node (lf 84022336846697872777953286) (lf 756690507358601244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 8486529206778466173004) (lf 62125695672337) (lf 62125695672337)) (node (lf 696345) (lf 6494019617145101828134) (lf 696345) (lf 696345)) (lf 3506491)) (node (node (lf 10537361557) (lf 837761897721184296) (lf 10537361557) (lf 10537361557)) (node (lf 1482925) (lf 9371999951612480929882) (lf 1482925) (lf 1482925)) (lf 7181492323) (lf 3441021))) (node (node (node (lf 13221601413) (lf 116557293224020) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855876) (lf 918833288083767348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385855918090) (lf 1044931879700398088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1974385)) (node (node (lf 2214731789) (lf 8043600154838469885976) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 1008906380142968886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353741) (lf 8191075027137100775446) (lf 132506252353741) (lf 132506252353741)) (lf 3244303)) (node (node (lf 1253401) (lf 819740902141902876) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 9371909876321398472788) (lf 3691421747) (lf 3691421747)) (node (lf 14899962010) (lf 7305703380186586021930) (lf 14899962010) (lf 14899962010)) (lf 3440973)) (node (node (lf 6375858207) (lf 963862687287787560) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 1080990362460094566) (lf 860289795624386718) (lf 860289795624386718)) (lf 1612345298024710182) (lf 819738704125280280))) (node (node (node (lf 756683911430455428) (lf 1080990363735162982) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 9371909858729212428340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 5903624713299868942348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958547)) (node (node (lf 11879587985) (lf 918817894920978456) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704818709) (lf 1071984264730230806) (lf 5704818709) (lf 5704818709)) (lf 3473693)) (node (node (lf 720660063086346376) (lf 1026906485001322524) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292311) (lf 8855491114249139077204) (lf 12819292311) (lf 12819292311)) (node (lf 140202833862875) (lf 7674737344151785357360) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 87046200935750735069642768) (lf 7527091331768779194412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 936825696159399948) (lf 13624713411) (lf 13624713411)) (lf 131957033582820) (lf 810740301231980584)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964099989515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93469629776035) (lf 981879284820557868) (lf 93469629776035) (lf 93469629776035)) (node (lf 1026937276495052932) (lf 1071965570817966150) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826572574823)) (node (node (lf 7526974222789667537028) (lf 6862945483724127797272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447402121) (lf 7822257256844736544822) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 7305649320498383061004) (lf 7449747535) (lf 7449747535)) (lf 1007723)) (node (node (lf 86321931657349) (lf 8855446045267516456984) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 9372026955618059157562) (lf 12819226795) (lf 12819226795)) (node (lf 8120885333) (lf 8781505950983259668512) (lf 8120885333) (lf 8120885333)) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 6863008542915004121128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751532957909034) (lf 8855491115348650704982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338081) (lf 1044943978355015748) (lf 6510338081) (lf 6510338081)) (lf 3441009))) (node (node (node (lf 1089541) (lf 1144014370239397942) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 8486322028001467220020) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294601) (lf 6272640657369000624136) (lf 4765294601) (lf 4765294601)) (lf 140203907735727)) (node (node (lf 1302667) (lf 7527082313574408159256) (lf 1302667) (lf 1302667)) (node (lf 96218878664867) (lf 8265096208204882935862) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1044943974596919308) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 774704905868115996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 1035940072535146572) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967193) (lf 1044931881713664038) (lf 8120967193) (lf 8120967193)) (lf 3408193)) (node (node (lf 10537312397) (lf 8412634124301227360296) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1026943868396666976) (lf 1564735) (lf 1564735)) (lf 1603345245797105700) (lf 3359103))) (node (node (node (lf 73735) (lf 117656804851798) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8412670159695316156468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 7674701293364533772296) (lf 129206509478091) (lf 129206509478091)) (lf 1657386792661942320)) (node (node (lf 3288473609) (lf 8633895965198249279512) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1026920778652483638) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 7010501420816051503126) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3162391)) (node (node (lf 1677910025) (lf 918820093944234012) (lf 1677910025) (lf 1677910025)) (node (lf 3557187605) (lf 8634085149367948017748) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 1044939578563608618) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 14966595743) (lf 1008898683561574440) (lf 14966595743) (lf 14966595743)) (node (lf 1144019320927797406) (lf 1144042956669255786) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15638257863) (lf 963853892201398296))) (node (node (node (lf 221195) (lf 128652189565034) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 9371927873127721943092) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 6493920523659648335884) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8855401027962940342330) (lf 1433647) (lf 1433647)) (node (lf 14295793812) (lf 1044931880908357658) (lf 14295793812) (lf 14295793812)) (lf 3211553)) (node (node (lf 87971199090824) (lf 9372026939125384740892) (lf 87971199090824) (lf 87971199090824)) (node (lf 8120623157) (lf 9372026969911710318676) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162911) (lf 7305793463174249873470) (lf 123710025162911) (lf 123710025162911)) (lf 3457381)) (node (node (lf 88521223381137) (lf 819749698234925100) (lf 88521223381137) (lf 88521223381137)) (node (lf 6778560579) (lf 891797396467007514) (lf 6778560579) (lf 6778560579)) (lf 131957033566376) (lf 92368037412904)))) (node (node (node (node (lf 1335429) (lf 954863185621057590) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 8634112148975479734316) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912860231) (lf 6272523563778688778248) (lf 6912860231) (lf 6912860231)) (lf 69826438324327)) (node (node (lf 139275) (lf 8412471985918548705304) (lf 139275) (lf 139275)) (node (lf 128104984289417) (lf 8412553067204515938358) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 7305676342096147333132) (lf 6375989319) (lf 6375989319)) (lf 2089087)) (node (node (lf 117108257235077) (lf 1035911485232824344) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 8486457149184428113996) (lf 16040583343) (lf 16040583343)) (node (lf 6510272537) (lf 7010528450110397169700) (lf 6510272537) (lf 6510272537)) (lf 3424565)) (node (node (lf 15944730714125) (lf 8043600163634562908200) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325099) (lf 9372026971011221946454) (lf 12819325099) (lf 12819325099)) (node (lf 123710025113761) (lf 8781560015069509140550) (lf 123710025113761) (lf 123710025113761)) (lf 3539315))) (node (node (node (lf 1409392645) (lf 102263910498362) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 9371765743541136310324) (lf 125906229502117) (lf 125906229502117)) (node (lf 663621) (lf 7674593206973476683784) (lf 663621) (lf 663621)) (lf 140203773485263)) (node (node (lf 1433735) (lf 8486313005409049673752) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 8855392018564662329398) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965261) (lf 1044931880505704468) (lf 7583965261) (lf 7583965261)) (lf 3227913)) (node (node (lf 100615985504407) (lf 8412526031313100505116) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 1144026463994839116) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 7453340380972290916390) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 2214846487) (lf 8412670153098246389800) (lf 2214846487) (lf 2214846487)) (node (lf 8523341879) (lf 1080987063925211232) (lf 8523341879) (lf 8523341879)) (lf 15571132612) (lf 3473791))) (node (node (node (lf 1122439) (lf 119855828107354) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 9371900851529957670964) (lf 96218610196643) (lf 96218610196643)) (node (lf 120410416439491) (lf 7674728314962298044424) (lf 120410416439491) (lf 120410416439491)) (lf 132507191877809)) (node (node (lf 5436219409) (lf 7822257240352062128152) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 1053942376416755766) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898670224) (lf 7010555464011580047382) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293463)) (node (node (lf 2214797321) (lf 8634040082585348653084) (lf 2214797321) (lf 2214797321)) (node (lf 12148048020) (lf 8634103163766457532500) (lf 12148048020) (lf 12148048020)) (node (lf 69825498701911) (lf 1071984266072408106) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 12819095703) (lf 9371999924124690235432) (lf 12819095703) (lf 12819095703)) (node (lf 4228259873) (lf 720652914045222924) (lf 4228259873) (lf 4228259873)) (lf 16040911015) (lf 83571944390680))) (node (node (node (lf 1269899) (lf 139647305891960) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 8486529193584326639668) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920055308) (lf 7453151215494289850380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 991349)) (node (node (lf 10403094675) (lf 9371900836136794882072) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 981886981401952314) (lf 7449485359) (lf 7449485359)) (node (lf 6376054867) (lf 1044942876024799258) (lf 6376054867) (lf 6376054867)) (lf 3211559)) (node (node (lf 50031738740763) (lf 774711502937882664) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623129) (lf 8412724221582542372950) (lf 8120623129) (lf 8120623129)) (node (lf 140202699612375) (lf 1044942878440718398) (lf 140202699612375) (lf 140202699612375)) (lf 3408231)) (node (node (lf 725166411895472272) (lf 9371783753541599313964) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6778560517) (lf 792723702625468452) (lf 6778560517) (lf 6778560517)) (lf 13355992209000575549482) (lf 963864887586111532))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 936845487771353136) (lf 125908377247941) (lf 125908377247941)) (lf 15973834922)) (node (node (lf 42334217805837) (lf 8412417942723020161048) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751766537) (lf 8634112153373526245428) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 6051207673089068548108) (lf 114362968260748) (lf 114362968260748)) (lf 2089175)) (node (node (lf 46731190542357) (lf 8855401009271242670104) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 9371972912422530613306) (lf 7449468967) (lf 7449468967)) (node (lf 14967038151) (lf 8191147090228696973344) (lf 14967038151) (lf 14967038151)) (lf 3195179)) (node (node (lf 120409073885339) (lf 8043591156435308150824) (lf 120409073885339) (lf 120409073885339)) (node (lf 335897) (lf 8486529212276024311894) (lf 335897) (lf 335897)) (node (lf 8265145767599913156766) (lf 8781541996272953114686) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3441003))) (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 6863008549512073887796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 7010438362724686807048) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192090855)) (node (node (lf 647215) (lf 7822194189957278826520) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 8043699250522946633782) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 7231979437793722482700) (lf 14966989007) (lf 14966989007)) (lf 14093884496544365527102)) (node (node (lf 7822230218758660702340) (lf 6862945485923151052828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 981896877006602316) (lf 3288703017) (lf 3288703017)) (node (lf 8120967253) (lf 7231979450987862016036) (lf 8120967253) (lf 8120967253)) (lf 3391803)) (node (node (lf 1279039888305586188) (lf 9371765736944066543656) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1532085) (lf 1035947769116541018) (lf 1532085) (lf 1532085)) (node (lf 15101198496) (lf 1071984268622544976) (lf 15101198496) (lf 15101198496)) (lf 3375485))) (node (node (node (lf 13221568645) (lf 963886877818667092) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 8412634130898297126964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979623499) (lf 7305703361494888349704) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762365821102)) (node (node (lf 7600842271574581133446) (lf 7527091320773662916632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 963870383869182006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 5903651740395191353366) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 7527091322972686172188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961229026328720) (lf 8634040113371674230868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765696388194831515674) (lf 7674737338654227218470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244363)) (node (node (lf 6375596059) (lf 8412679160297501147176) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 1080989262948466788) (lf 140200551866551) (lf 140200551866551)) (lf 61029808136231) (lf 774702708119928856))) (node (node (node (lf 92919001391241) (lf 125353386246244) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 8634040095779488186420) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 1071984263790706696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507124760752)) (node (node (lf 10805715081) (lf 7822338305145354944536) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 9371864826031473524794) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8191210135125922136086) (lf 5839151123) (lf 5839151123)) (lf 3326235)) (node (node (lf 88520954929289) (lf 8634085118581622439964) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 8855473099850629562452) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 8781505959779352690736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3318163)) (node (node (lf 2214830105) (lf 8412526040109193527340) (lf 2214830105) (lf 2214830105)) (node (lf 5033730115) (lf 855760902866583564) (lf 5033730115) (lf 5033730115)) (lf 128108608659625) (lf 85770967646236)))) (node (node (node (node (lf 286739) (lf 1026919680415924276) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 963864886311043116) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 999903578733396030) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1957999)) (node (node (lf 112711552868493) (lf 6346436649659320827928) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402149) (lf 1080962874669400116) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 7305631306099873546252) (lf 5436465227) (lf 5436465227)) (lf 1761463)) (node (node (lf 117108257235091) (lf 981868289704280088) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 1053944575440011322) (lf 12819243183) (lf 12819243183)) (node (lf 122060220711062) (lf 7674701306558673305632) (lf 122060220711062) (lf 122060220711062)) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 8633886966795087544360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11511308763640348606488) (lf 8855473100950141190230) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 9371950412022486253726) (lf 8781587032269226901566) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342703))) (node (node (node (lf 1597587) (lf 100063611633675) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 6272631650169745866760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058063)) (node (node (lf 1302673) (lf 9371720692151699734552) (lf 1302673) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 9371864823832450269238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1044939576550342668) (lf 16040714443) (lf 16040714443)) (lf 140203706269886)) (node (node (lf 84023517438318590189256710) (lf 7527046286976412385308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703081) (lf 1026932873280389196) (lf 7583703081) (lf 7583703081)) (node (lf 8120868889) (lf 7010555472807673069606) (lf 8120868889) (lf 8120868889)) (lf 3522875)) (node (node (lf 10537361549) (lf 9371783751342576058408) (lf 10537361549) (lf 10537361549)) (node (lf 1482909) (lf 1080983765390327898) (lf 1482909) (lf 1482909)) (lf 1876069) (lf 3473789))) (node (node (node (lf 11074183301) (lf 116557561659476) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 7896161325630509187124) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8781442887394336833544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856716849)) (node (node (lf 3288473613) (lf 8264961083723387158552) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 6125057705276382412822) (lf 123709085556881) (lf 123709085556881)) (lf 3260687)) (node (node (lf 18143619768329) (lf 837755300651417628) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 8412697198885266473044) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 1044931881982099498) (lf 122060489179290) (lf 122060489179290)) (lf 3457357)) (node (node (lf 10805829787) (lf 9371909852132142661672) (lf 10805829787) (lf 10805829787)) (node (lf 1144019321196298414) (lf 1144040757646000230) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16040927463) (lf 819738704393715736))) (node (node (node (lf 756688309476966532) (lf 126452897874022) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8486322021408760414342) (lf 8265123228703135580212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 6051198665889813790732) (lf 1679437) (lf 1679437)) (lf 1007715)) (node (node (lf 14027071633) (lf 7896161310237346398232) (lf 14027071633) (lf 14027071633)) (node (lf 11879686285) (lf 954865383637680186) (lf 11879686285) (lf 11879686285)) (node (lf 12544308434414017740820) (lf 7010483408616565243930) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3490077)) (node (node (lf 87971199107220) (lf 1035913684256079900) (lf 87971199107220) (lf 87971199107220)) (node (lf 12282290327) (lf 1053958869091172436) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195679) (lf 8191246178216592326704) (lf 123710025195679) (lf 123710025195679)) (lf 3375461)) (node (node (lf 88521357631641) (lf 7822239236948668891180) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 936825696562053132) (lf 13624729795) (lf 13624729795)) (lf 1080992019110461608) (lf 819747494782369803)))) (node (node (node (node (lf 1106053) (lf 98965375615028) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 8634085127377715462188) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 130857453920366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856897071)) (node (node (lf 7527046280383705464964) (lf 7527028270378879615000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318121808009) (lf 7896044233139708969014) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 1044925282898968588) (lf 5302214727) (lf 5302214727)) (lf 1007707)) (node (node (lf 99516339658901) (lf 1008889887468552216) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 1144016568390189114) (lf 16040452267) (lf 16040452267)) (node (lf 5839167513) (lf 1044942876427452448) (lf 5839167513) (lf 5839167513)) (lf 3309873)) (node (node (lf 8043618172539877081226) (lf 7527091329569755938856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 1053959968602800214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 1044949475913236548) (lf 53332689952801) (lf 53332689952801)) (lf 3457393))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 8633895980591412068404) (lf 99517145063557) (lf 99517145063557)) (node (lf 663623) (lf 7231871349203642138632) (lf 663623) (lf 663623)) (lf 140203773485287)) (node (node (lf 1433739) (lf 7896017195049270280216) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 8412670160794827784246) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 1044946173620207628) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 87421443301523) (lf 6715425576528734748700) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 1053954471044661324) (lf 132503030849705) (lf 132503030849705)) (node (lf 991257) (lf 8781442903887011250214) (lf 991257) (lf 991257)) (lf 3522881)) (node (node (lf 720662262378037388) (lf 918826691014000680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341815) (lf 1035951067651424352) (lf 4228341815) (lf 4228341815)) (lf 13134604253569890156580) (lf 3383707))) (node (node (node (lf 188423) (lf 117657073287254) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 8486457135990288580660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 1044939576281907208) (lf 120410282221763) (lf 120410282221763)) (lf 202317723467824)) (node (node (lf 5435957257) (lf 8855256894083166552088) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 9371972910223507357750) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 7453232285785140805654) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211543)) (node (node (lf 204823) (lf 8412670146501176623132) (lf 204823) (lf 204823)) (node (lf 3557072917) (lf 8855446078252865290324) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 8781505956480817807402) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 10671579287) (lf 1026913082071089192) (lf 10671579287) (lf 10671579287)) (node (lf 9371806279240076607646) (lf 1144046255204139120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15638257831) (lf 981868290979348504))) (node (node (node (lf 352267) (lf 131950456012912) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 8412724202890844700724) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 7010429357724455305228) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811059)) (node (node (lf 1812111379) (lf 8634031073187070640152) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 963872582892437562) (lf 3288719403) (lf 3288719403)) (node (lf 14295793812) (lf 7231979445490303877146) (lf 14295793812) (lf 14295793812)) (lf 3277089)) (node (node (lf 1269787) (lf 1144000075715772444) (lf 1269787) (lf 1269787)) (node (lf 450601) (lf 1144030862041350228) (lf 450601) (lf 450601)) (node (lf 140202833862863) (lf 7453367415764194721854) (lf 140202833862863) (lf 140202833862863)) (lf 3506533)) (node (node (lf 123705863938201) (lf 7822257251347178405932) (lf 123705863938201) (lf 123705863938201)) (node (lf 5704884293) (lf 792721503199559712) (lf 5704884293) (lf 5704884293)) (lf 1925227) (lf 92367030124555)))) (node (node (node (node (lf 1597573) (lf 954863185889493046) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1035922480349102124) (lf 55528894308389) (lf 55528894308389)) (node (lf 6912925767) (lf 6493884492663606050824) (lf 6912925767) (lf 6912925767)) (lf 69826438324303)) (node (node (lf 253969) (lf 756688308335345688) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 8486340043499488362550) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 1044928581433901068) (lf 7449731143) (lf 7449731143)) (lf 69826438225983)) (node (node (lf 117110136316053) (lf 1053925883742339096) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 8855392030659290234956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 991319) (lf 1044928583044513828) (lf 991319) (lf 991319)) (lf 3506485)) (node (node (lf 18143888187405) (lf 8264961092519480180776) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325083) (lf 1144031961552978006) (lf 12819325083) (lf 12819325083)) (node (lf 15101313232) (lf 1044949476047454278) (lf 15101313232) (lf 15101313232)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1144016569262653498) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 837768494790950964) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383241) (lf 1044926382142177288) (lf 5436383241) (lf 5436383241)) (lf 140203773485231)) (node (node (lf 1695879) (lf 8855247886883911794712) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 954863184614424630) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192781) (lf 7231979442191768993812) (lf 62128917192781) (lf 62128917192781)) (lf 3260681)) (node (node (lf 118208171548823) (lf 8486313007608072929308) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030800529) (lf 8043744303011894837332) (lf 132503030800529) (lf 132503030800529)) (node (lf 50033349713947) (lf 7674701309857208188966) (lf 50033349713947) (lf 50033349713947)) (lf 3260743)) (node (node (lf 4228128799) (lf 954855488033030184) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1144037459111116896) (lf 69823216705591) (lf 69823216705591)) (lf 15571132580) (lf 3506559))) (node (node (node (lf 1237127) (lf 119856096542810) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 8043744285419708792884) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509461699) (lf 1044942874816839688) (lf 129206509461699) (lf 129206509461699)) (lf 132506789224625)) (node (node (lf 9731940489) (lf 7896044216647034552344) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 1080963974181027894) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898653840) (lf 7231979443291280621590) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3326231)) (node (node (lf 270361) (lf 963856090218020892) (lf 270361) (lf 270361)) (node (lf 1499191) (lf 8855464092651374805076) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 7231979457584931782704) (lf 69825364451415) (lf 69825364451415)) (lf 3391835)) (node (node (lf 14966579351) (lf 1080956277599633448) (lf 14966579351) (lf 14966579351)) (node (lf 401441) (lf 720652914447876108) (lf 401441) (lf 401441)) (lf 131407143297191) (lf 83572212826136))) (node (node (node (lf 1400971) (lf 6198808653873847435288) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 8634103146174271488052) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (lf 958565)) (node (node (lf 10403111059) (lf 8265105198911463276568) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 9371927876426256826426) (lf 3154468903) (lf 3154468903)) (node (lf 6376054855) (lf 1044943975536443418) (lf 6376054855) (lf 6376054855)) (lf 3227943)) (node (node (lf 85231410240267290920763402) (lf 6715425583125804515368) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434217) (lf 8486511197877514797142) (lf 434217) (lf 434217)) (node (lf 122610245099679) (lf 8781532989073698357310) (lf 122610245099679) (lf 122610245099679)) (lf 3424615)) (node (node (lf 1008894837821505688) (lf 918828890037256236) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 55531042086981) (lf 855777395541000234) (lf 55531042086981) (lf 55531042086981)) (lf 13355992209000575352874) (lf 94567329103916))))) (node (node (node (node (node (lf 155659) (lf 963869285364187188) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 954857687056285740) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 127555160940592) (lf 117111747289221) (lf 117111747289221)) (lf 130857655943338)) (node (node (lf 81000833945388945089052676) (lf 8486204919017992585240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 1035926878395613236) (lf 3288670217) (lf 3288670217)) (node (lf 112713499443340) (lf 6272568601973985820684) (lf 112713499443340) (lf 112713499443340)) (lf 2089143)) (node (node (lf 46732801155093) (lf 963853891194765336) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 1035930176930496570) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 1044931881311010848) (lf 122609976533143) (lf 122609976533143)) (lf 3260715)) (node (node (lf 120407194820755) (lf 8264952085320225423400) (lf 120407194820755) (lf 120407194820755)) (node (lf 991273) (lf 8855464093750886432854) (lf 991273) (lf 991273)) (node (lf 9371954918371161194654) (lf 1044946176975650878) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457387))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 1335435) (lf 1335435)) (node (lf 95119098552483) (lf 7527091336166825705524) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035941177349128326) (lf 8191029983444245594120) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203907735787)) (node (node (lf 81605370723245044590002182) (lf 7895981166252251250712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044931881915941000) (lf 8412634131997808754742) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040730831) (lf 7305766414088694906892) (lf 16040730831) (lf 16040730831)) (lf 17114718431)) (node (node (lf 7822230220957683957892) (lf 7895963154052764991516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 8634085144969901506636) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510256153) (lf 1044939578160955428) (lf 6510256153) (lf 6510256153)) (lf 3440955)) (node (node (lf 88521223397525) (lf 7822257249148155150376) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532077) (lf 8855491117547673960538) (lf 1532077) (lf 1532077)) (node (lf 6913040483) (lf 1071984269562069086) (lf 6913040483) (lf 6913040483)) (lf 3391869))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 8633995059783214399540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99739700883462732043010058) (lf 7453277314084833198088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372026984762097385646)) (node (node (lf 1187857) (lf 7822239225953552613400) (lf 1187857) (lf 1187857)) (node (lf 8633913991695816810634) (lf 9371909859828724056118) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 7010456384819777716246) (lf 132505178595533) (lf 132505178595533)) (lf 3162383)) (node (node (lf 7896026205551489900678) (lf 7822239228152575868956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1080961229026295952) (lf 8855401042256591503444) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610245001371) (lf 1044943976341749798) (lf 122610245001371) (lf 122610245001371)) (lf 3342667)) (node (node (lf 4228112407) (lf 8486466136592473571368) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1144039658134372452) (lf 140200551866543) (lf 140200551866543)) (lf 1612349146651181126) (lf 810731504870522904))) (node (node (node (lf 6198790635083801870468) (lf 125353654681700) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 8855401024664405458996) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456714) (lf 5534689831825006821388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132506722107568)) (node (node (lf 11879456905) (lf 8265060162915189489688) (lf 11879456905) (lf 11879456905)) (node (lf 11611234445) (lf 7896161328929044070458) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 1044939577221431318) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 88520954912905) (lf 1008892086491807772) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 1035944470581657684) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 7674728336952530599984) (lf 123710025195735) (lf 123710025195735)) (lf 3342687)) (node (node (lf 6509830173) (lf 8633886968994110799916) (lf 6509830173) (lf 6509830173)) (node (lf 5033746499) (lf 855760903269236748) (lf 5033746499) (lf 5033746499)) (lf 132506789404841) (lf 85771236081692)))) (node (node (node (node (lf 548883) (lf 98964099989511) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 9371909854331165917228) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1071961172771455038) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929895)) (node (node (lf 112711552966797) (lf 6641584554839210524696) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 1144013269855305780) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 7674566187574735667212) (lf 5436465223) (lf 5436465223)) (lf 139653413519542)) (node (node (lf 117108525670547) (lf 8412724187497681911832) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 9371999934020294885434) (lf 16040468655) (lf 16040468655)) (node (lf 6510272597) (lf 8191210140623480274976) (lf 6510272597) (lf 6510272597)) (lf 3457325)) (node (node (lf 8043492070650799079562) (lf 810740299956912168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1035945570093285462) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1071984267414585406) (lf 1843297) (lf 1843297)) (lf 3375473))) (node (node (node (lf 1597603) (lf 100064887242806) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436399685) (lf 6493992579054663139336) (lf 5436399685) (lf 5436399685)) (lf 132507192058031)) (node (node (lf 1433745) (lf 6715425574329711493144) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 7896161326730020814902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1044942875085275148) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 7822194192156302082076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 8634112166567665778764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 991329) (lf 7305703377987562766374) (lf 991329) (lf 991329)) (lf 3277119)) (node (node (lf 88521223348365) (lf 7822338313941447966760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1417373) (lf 9372026973210245202010) (lf 1417373) (lf 1417373)) (lf 55531981545509) (lf 3506557))) (node (node (node (lf 13221666949) (lf 1008923973335646294) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 8043735278220454035508) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 7231979435594699227144) (lf 113813212455107) (lf 113813212455107)) (lf 202317723713616)) (node (node (lf 5435957261) (lf 8412535036313332006936) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 6272631657866327261206) (lf 132505178579089) (lf 132505178579089)) (lf 3293455)) (node (node (lf 2214797335) (lf 9371783744745506291740) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 981901275053113428) (lf 3959873587) (lf 3959873587)) (node (lf 14698496154) (lf 7231979454286396899370) (lf 14698496154) (lf 14698496154)) (lf 3490125)) (node (node (lf 10805829783) (lf 8486484150990983086120) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196298398) (lf 1080992561483350122) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 131407277777095) (lf 837753102903230488))) (node (node (node (lf 756688309946753158) (lf 126453166309478) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322024707362447494) (lf 8412697181293080428596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 6124985642184786214924) (lf 44535388921925) (lf 44535388921925)) (lf 1007699)) (node (node (lf 14027202705) (lf 8265096191712208519192) (lf 14027202705) (lf 14027202705)) (node (lf 11611185293) (lf 9371900854828492554298) (lf 11611185293) (lf 11611185293)) (node (lf 1745092) (lf 7010501423015074758682) (lf 1745092) (lf 1745092)) (lf 3522845)) (node (node (lf 84122707067016) (lf 1053928082765594652) (lf 84122707067016) (lf 84122707067016)) (node (lf 104465886920854) (lf 9371999948313946046548) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025162959) (lf 1044943977012838448) (lf 123710025162959) (lf 123710025162959)) (lf 3391845)) (node (node (lf 123705863954589) (lf 8412535047308448284716) (lf 123705863954589) (lf 123705863954589)) (node (lf 111063963566275) (lf 127552745070604) (lf 111063963566275) (lf 111063963566275)) (lf 128108541542568) (lf 963862688562855976)))) (node (node (node (node (lf 1138821) (lf 837769595309211702) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 1008900882584829996) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839556) (lf 5460866824533992112136) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 69826572574799)) (node (node (lf 7527046286980976582794) (lf 7895963151853741735960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128104984289445) (lf 8043618185729653817398) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 7305658327697637818380) (lf 6375989323) (lf 6375989323)) (lf 1007675)) (node (node (lf 117108525703317) (lf 9371954879332323426328) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 7896161338824648720460) (lf 12819226791) (lf 12819226791)) (node (lf 794711) (lf 7010510435711887654948) (lf 794711) (lf 794711)) (lf 3375413)) (node (node (lf 1286173) (lf 7822239234749645635624) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957843482) (lf 9371999949413457674326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510223393) (lf 1071984267817238596) (lf 6510223393) (lf 6510223393)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 1008908580441292858) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 8855256909476329340980) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436399625) (lf 7305658325498614562824) (lf 5436399625) (lf 5436399625)) (lf 131407411994831)) (node (node (lf 1695883) (lf 8264952076524132401176) (lf 1695883) (lf 1695883)) (node (lf 102815948431523) (lf 8486457137089800208438) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965263) (lf 5903633724897170210836) (lf 7583965263) (lf 7583965263)) (lf 3383707)) (node (node (lf 100615582834835) (lf 7527082315773431414812) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318390276241) (lf 1080976068808933452) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794139) (lf 7231979452087373643814) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1302559) (lf 7896161319033439420456) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 1053965466160939104) (lf 4228341807) (lf 4228341807)) (lf 1603345245796859940) (lf 3408255))) (node (node (node (lf 319495) (lf 1144031961552699403) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8634031088580233429044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 8781505937789120135176) (lf 129206375243971) (lf 129206375243971)) (lf 132507192074449)) (node (node (lf 3288604689) (lf 819738703118647320) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458404) (lf 1035927977907241014) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080978823360118928) (lf 1044926383081701398) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227927)) (node (node (lf 1677893641) (lf 8634031075386093895708) (lf 1677893641) (lf 1677893641)) (node (lf 11363716796102272647188) (lf 1008922872817385556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701915) (lf 7305793452179133595690) (lf 69825498701915) (lf 69825498701915)) (lf 3473749)) (node (node (lf 12819095707) (lf 1035920281325846568) (lf 12819095707) (lf 12819095707)) (node (lf 516145) (lf 666609718516678668) (lf 516145) (lf 516145)) (lf 128108608413863) (lf 1008889888475185176))) (node (node (node (lf 614411) (lf 131950724448368) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 8634085131775761973300) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104460) (lf 7231790286609372577804) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987)) (node (node (lf 1812127763) (lf 8855392002071987912728) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 9371909862027747311674) (lf 3288719399) (lf 3288719399)) (node (lf 14295793812) (lf 7674701303260138422298) (lf 14295793812) (lf 14295793812)) (lf 3195173)) (node (node (lf 50029859676187) (lf 7822194198753371848744) (lf 50029859676187) (lf 50029859676187)) (node (lf 450585) (lf 8486484176279750525014) (lf 450585) (lf 450585)) (node (lf 140202833862815) (lf 7674728344649111994430) (lf 140202833862815) (lf 140202833862815)) (lf 3539301)) (node (node (lf 123705863938193) (lf 8412553061706957799468) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778626117) (lf 855771897982861344) (lf 6778626117) (lf 6778626117)) (lf 61030076604459) (lf 92368305848360)))) (node (node (node (node (lf 1204359) (lf 963870384875814966) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 1053936878858616876) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 7305541231908302716936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110620845065368920025317422)) (node (node (lf 385035) (lf 9371702677753190219800) (lf 385035) (lf 385035)) (node (lf 1044931881915957412) (lf 8633913996089433210934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 7010555458514021908492) (lf 7449862223) (lf 7449862223)) (lf 1720444884832075870)) (node (node (lf 117110136283269) (lf 1080947481506611224) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 954875279242330188) (lf 1450033) (lf 1450033)) (node (lf 712729) (lf 7010555471708161441828) (lf 712729) (lf 712729)) (lf 3522869)) (node (node (lf 1279039888305635348) (lf 8412535045109425029160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12550758555) (lf 8486511200076538052698) (lf 12550758555) (lf 12550758555)) (node (lf 15101313184) (lf 1044957172628963398) (lf 15101313184) (lf 15101313184)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1035940073810214988) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 7822338320538517733428) (lf 125906229436549) (lf 125906229436549)) (node (lf 565257) (lf 8781397851398063046664) (lf 565257) (lf 565257)) (lf 9372026984762366017742)) (node (node (lf 1433759) (lf 810731503863889944) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 9371900852629469298742) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096337) (lf 8191210134026410508308) (lf 7584096337) (lf 7584096337)) (lf 3293449)) (node (node (lf 118209782161559) (lf 8633886960198017777692) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 8265105231896812109908) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12765696389844703002698) (lf 1044939578295173158) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293511)) (node (node (lf 6375612447) (lf 9371900844932887904296) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 1035953266674679908) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369535652) (lf 3539327))) (node (node (node (lf 1368199) (lf 1035951068926492768) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 8265105214304626065460) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314800843) (lf 7674737322161552801800) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392)) (node (node (lf 10805715085) (lf 8264979098121896673304) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 1144014369366933558) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 7305766419586253045782) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 204809) (lf 981870488727535644) (lf 204809) (lf 204809)) (node (lf 4228309031) (lf 1026937271326900308) (lf 4228309031) (lf 4228309031)) (node (lf 105784551419033653416149022) (lf 7305766433879904206896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473755)) (node (node (lf 14966841503) (lf 1144006672785539112) (lf 14966841503) (lf 14966841503)) (node (lf 175926021586976) (lf 738667312957390860) (lf 175926021586976) (lf 175926021586976)) (lf 15503777959) (lf 1143997877564981272))) (node (node (node (lf 1663115) (lf 6641530511643681980440) (lf 1663115) (lf 1663115)) (node (lf 2751782921) (lf 8855464075059188760628) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 8191020978444014092300) (lf 112713566560397) (lf 112713566560397)) (lf 958549)) (node (node (lf 84672462880915) (lf 8412679151501408124952) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 1008908579166224442) (lf 4228243499) (lf 4228243499)) (node (lf 6376054807) (lf 1071984264998666266) (lf 6376054807) (lf 6376054807)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 7527082322370501181480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434201) (lf 8855446079352376918102) (lf 434201) (lf 434201)) (node (lf 140202699612367) (lf 7674737351848366751806) (lf 140202699612367) (lf 140202699612367)) (lf 3457383)) (node (node (lf 1008894837821505680) (lf 7896161321232462676012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289283) (lf 1071950177655177258) (lf 117111747289283) (lf 117111747289283)) (lf 13355992207350703931434) (lf 819754097288069172))))))
set_option maxRecDepth 524288 in
private def p32006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f416542c380fa0b0a162c07d05890b1e03e82c69b7f01f46df42c980fa0b22213c061084d050602e8140828f01740a3414980ba0522037c05b00dd024e03c8092812301e4048409780f2025a0a2c05d0289050e02e8142831f01ec0c7418d80f606320c9c07b032510a6030842888570184215442580c210926f9c3ed1be53b4e0748de09b5f017c6d74ed1863639fa725c1cf00ba0584725470f8f2e1c3a767c0df03f50bbe06f807905de0242371c05d039e05940a0417d80ea070c1c886e302f93a460e1805706ca3a42766c01f005a109a216c06108593b2e0e9858c8dc71b8c1584ec98a9e1622383c6270d591b8e38386e29d8f03b426b4c4784f6311a380c3630e01311e13f8c4699ab0d7c1b08cd48e8f1cc43a34ec5805a1052761c07b03b23ae2035c05b00d53b0607d80309bc7010c6f14ebf839e031275ec13701fd1c1638282b09d7701146e74eaf862a192229ec53d1b811b3602b8eae814f1b340534eb981de1b5e25280c48d831b0404446cb853601aa363c053014e014c36386cb0f421e7435c86d700c604ac139835d04d13ade03a8e7a9d6b0f9c7514e559caa029a71cc2fd1c713ace0778eb08e731ce43a1c7a30e853ac603e83090189119e03f84669d5f0d7c12c433b867603122b2c69d0ac9395e0538e57025911ae03f846a9d5b017c18580c49d5712942c64ea986ca1c02753c3651cf53a9623580230189390672080a68da31b440534ea38bee1132750c6c7014d38ee71d825293270ee44c94e618cba0d1a13cc05304f200dc0314e49829a034413e82f70e01188605680bf0d3a188432583468e03014c73087650e02094400680051c91398602986bf0db6398272ace5504ad1cbe3c4872e9d3f19741a147098eca1c2274ec30f0c911d0639887409d3719641a346c18d82029a74cc20f04811b2636480a69d2f0c3c32f4e9581c20cfa749c0ad067d3a4607b812a855b0e441564e3380be38ca747c1d7061a0f42746c07505593a2e3db87258f521c92383c7890e0d39ce03c80e105d639ca744c30b04d138ce1858e329d0f1edc3aec7a90eb91b3e36780a69d0b132c33246a38ab61a8a1eac1d707a93a0e1a783bd072938d606f8e349d03284c2ae8a0c9cff129c0624e6b808201b2726c0dd1cd51c160538e4d0e0939f610585c504b11bf63ce86fc8d771e7435d4e7b80aa029c72b81328e471ed439146c38f461b0a6e0c6790d3237043cc4e798cf639de71087b38d3237043d946b78d6e1ecc7104e759b6a1db2721c6791c861db2739c0490121399603a80570416399415786fb1ce31e8c3824e559caa1bf2737c0571cc939b60dc8199014e021c360c6c70f421b02735c079007e0242734c6cb014d1cee3ce873a9ccf1c043b2873e8d671acc1974e658416094a731c3e70a06107a701c0411c0539860318003025537860218de09cbf01fc72ec4a10189396e72b80a68e2b1c540534e598f3a1b5a72bc6d71cab1e7436547158d9a37fc09546b38d661c5271ac079035e38d2369c7a10da5394e02a803701a2053471bc063014e38dc35c4e458f121b8a37cce450df139460e0812a80d3016c0344e4f8f421be2033c05b00cd1b7e3d186de9c9b1e8c36446f18de207aa720ce410d9d064603d81909c9703e40a046d98db21e2437f4e498256018c723c6d31c8b1e8435c4e438f6a1e62125c07d049537c603f8df09c83094471fc6b30e0138f63db87838f521e0a71dc701014e1acc367424b86260b1a121c2430036092a71cc20b04a138de3d086c69c6b011c0484e33841a09a2036c05b00d938c63dd87958ca21ad635a87949c5f007401782409c5b01146ea4e2b896a120a0cac07b03290f3e257859c879b0f3c05f83cc9c53199c25386489c4f05e40cf47198f521c62712c0ed03fd388e34c85990f4e1ea43b44117822e13c2710c6910d45387e37487558f3e1d5270ec7610ed61caa3adc7b50eb5386e075833e8e371e7c38d4e1986260b0a70bc3110589385622c84829c271a4434f864f09bb1ecc3da878e89a7134c05884dc9c230064016840e9c1f083c17182c29c1b141c07f4e0b80fe12a41f6846a9c1303e409047138df21e843894e07886a3182702c061084e1a242124e0380b603940b380689c031cf46ffc7890db137f62e984269bf702dc05e80309bf319f42db8df78d321dc43cf87aa9beb1a2428680610952109a6f9c061095210926f8c4ab08d537be07281cf02ca07ea6f6c65f0cce0c3c6f5c4b3018937a65de86851701130e24684c2840702ac05c81fe83fb080c05681fc9bcf166c25284da9bcb02fc0ff4de380b6039c14a806a9bc3016c14c806a9bbf03ac1a24ddd861e191a6edc2370b81376628686891bad373603f83eb1b99375e251858780c20fa421345838b0e03042c14dd580b603a40354dd383a6166c25285889ba3016c25184269b9f016c07480689b9b11f425084629b97128c2124dc9847e08bc0184dc78d2a11146e2c53f1b871a643ad8dc18f6a1e926dfc211058536f634a84450bf91dbe3d4876e9b770b5c6dcc6990e1e1e5c3d64db78d2a11142a24db58f6a1eca5bfcdb516aa144c5bf4db58a3214945a34db3865219526d8c697069e0ed41c94daf84220c441384dad8d2a1554271853e958314742978ac0933b0de41c3899d0a3226626d5c32905ad36a625d84bf1651) (ReplayFast.packedGroup 6 0x1dac3db86a09ddb0aac7764fc1841a0a341354739892a0f9c20f87390899136607784d89f7f12641f385c5083d3ef607b8e569f7734240cc8cf49f730c0c0e58e689f6f054c09845638b22158a7dac0eb1f6707440624fb181d63ebe0e980c49f5b12c42154fab8cba128c26b4fa986120b7c7d3c20f0585312e7d38c4b04fe34ca7d3c27b050e30f27d2c3f91bf13e7602e8f9c9f4716a42da4fa188e211bc63b4f9f82a6319a743ce870a813e76030850c9f3703b406f8c7c99730bdc17d8cb89917111464545dd8bba09c27ccc07d062603127cbc6051c1503ce07980f718d1395e02a8e5684130bd410482cf055d3e5606180b11f2709ac7c8c01b00d53e3e0ea80fd02913e36257842a9eeb12a47ba4e5b8376396c0984f8b83ae0e8418983ca9f130e8470c4f33810a11ec79981a29f0f1d843de86110d3d0d26070809486830d2405783409aab0aac3088d549f0b135c2d04f838b4e16ca7c0c5c91eff1de43b64f7d81f606327bdc6110d413de618a8e0e9eef19f43cd4f7587da109a7b9c5b1082f1dc43c2440d881a007420b4f718f361ad432a4f6f81c602527b6c3eb081d3dae22c8f209ed30ee41cb4f678cae180a7b2c40509e917f63d287810bf93d8e11b835a9ec336e416d4f5f8f361e1c2ff4f5d88b2153a7adc4050b7d3d6626585a49eaf1d643d54f558c2217f27a9c4590a913d4637687aa9e9f0fc42774f4d8dde068a7a5c31307a10cee199833a9e9318cc0624f4783c616827a2c4a70b393d0e1f884829e831e1c3cd4f3f897611da79ec7230dcd3cee15d86049e7317a42de4f378f4a0d3439183989a77083c1624ce183ce068266acce119aa0d8c69d4f35894a134406243d586260e841ea4f338e9a1baa798c0570e7e1cec71f8e690012094a797c01904810efe1c883be9e5b119c23583eb09113bf60768efc9e57074c07686d69e53015428187a11c0204ca793c30f0cb6129c3214ce199aa33822bcc5790a913c960ea80fd03193a7e14b8e9e9e470d840954f1181ce01147884f218ace152278fc17302813c7607d81cd034e063278dc54903213c6606184d69c8301cc02b83030386390278bc30d06893c5607581fa8e0b01d417f83910e093c4e25184269e230a6c0354f0f8962109a730c0ef1cc13c3676e83949e1712bc2164f0983ba0502783c36302553c1600b806a9cef189c303470985fa082c03a80571cd21b3c37e87091ced3c0e187833e9e030d7c71c4ebf80ba3afa77fc5a70b693bf62cd81fe9df70c340ef8eb89bd7077c6f54ef981ce01a277bc62901893bd607c81489da3076c02e8ed09de7170c21346f383d6021c36186f29de3010c0354eef803201a2776cedd07253bae1f484249bd70c6c6f54ee9895e141c2154ee7895e1092772c3631ca13b8e1a683929dc3141c2124edf8946135276ec7230f493b6e01784109db3140c09946f18e6e1bc276bc72d0cf13b5618d86469d6b0fa42164e7784a239dc15846f98df238e2751c4b10b0d3a8607c81409d071cd434c4e7d83620242355c6ab06360f4a73ccdf70b69037606e806a9cef0d741c783ca8903038c24080949cdb1ecc34f4e6581ca059c020806681eb066c07a4e6381da135272ac4751ca71d3c3d54e49808601a229cc5391b811b1e0a68e5085df01240d882ee82fb1a340a140f581ea05f2360c05f0d8d188624f862080e301c43604e3b80ae38ea703c0571ca937f63488e768f6b032c73647b180c237f23d7c04100d11eb60dd8e5282fb0bfc0be42ad80ea0ab23d4c0771d451e9e03b8eb48acb127c2b247a380b239f23d0c4971cc51e7e3488e788d970184365479d837639223cbc2fd1cc91e3634b8e828f171104703406380a6018a2fec6930bf917fe34985fe8bf71a4c2fd45f98d2617e22a1c6950a8514fe34a853e8b6b19f42da425180ae0942044c07101110abe03a82ae82ff01cc0bf444980ee112220fc059083d095602b825484b3015c12c425380ae094a12bc05704ad04ce02a8132825b0154096412f80aa04ba098c055026104ae02a812a888f01dc223444b80ee112a043c071010d1e2625e847486af1a041ab44ed8cfe13b2158c0750561113603b844c8d3f1a4434f43938d2e0e4a2a2c6950a89150634a854087331a5c1cc43978d2e0e5a1cac69707291a8634886a08d4b1a4435245b78cfa16da2d8c67d0b6116ce33e85b28efb1e7c3be47718f3e1dc23b5c7a90f4d1d263d487488e1b1ea438640138f3a004a39bc7a11d411cd639b87348e5b1cdc396471f8e6e1c7a388c7370e211bbe39b86ee8ec31dac3b047598ed61d623a7c76b0e9d1bb63b586ec8f0f1e5c3c3477f8f2e1dfa3a6c7970e991dce3cb87728d631ed435847818f6a1e023bcc7b50ef11cc6398878c8ecf1cc43b347518e621d423b2c7650f151c863b287208ec71e243b146f58f121bd2357c7a30d5d1bde3d186f68d331ec434c47ab8f5e1a623d3c7a70d311e963d286988f371eb434c47998f561a6233cc79b0cf11ac63cc867880271ac400946af8d5e004a71cc0571c71394607b80551ca13a2602f8e888d471a443514e1780fa385a70cc07d1c31383e03e8e0e9b9701846e54de781da379a231c07f08c5026603c8098812b01e404a426980be09a2232c07f08c911a603f846884e3017c138426d80be09b2135c05f04d509be02f826e8597)) (q (ReplayFast.packedGroup 6 0x28c61bc8a30847b102411e85bea1a70e045e250d187022f1a867c67b0cfe2962866c6130d41432e0e680c4a1930e045db50c79842144447e4e5b80aa396a7afc6931ebd43161c08b6ca18719f485a50c183ce067a85fc6911ee142f618a8660a1772a2485cc379146928de51b8379151942de0e681fea16b1a4c85a48af917e0de445750b58b523d7a79bc6971e6d42ce1c0896e9e9b19fc0848f4ca1630a742f650af862a1912856c5250a1e29a23ffc81106f21ffa78fc379147526361c3898c8bfb1a4c2fe4a8b8d221a4c5454d1f83ba3c7a382c1c30e0900ee065803a8e0309fc3804c919a3e32427dcc0571f71158e24885629e53072479443bf85fe0efa855c0e90f5d417e25a905ea0c310e48304f878c223e1a81bc1c5206d40a61c490289f5703bc7d54fb5861a3ed274fc0ef1d3d3c8e0e38f22855b0bfc15647a989321ea23d3c4950f4d15960e585648f470c043d147a180b21e82223c48d088d41ee0ec907aa0e307648385031839e40c22eec3190bb941be1dd8e208d57077c3554efd83a63bf2365c0e70d950376189906e807f00fc06e4dbf862236fa854c5e7084d429e23283eb09e9429620884eea14719cc2a250a189660c54062509f8d021a5c3cd42db84420b6a84ec1850a95426e6dc82d8a1331a347254e7d81be39f2136c20d04d91f0e13f81510f851f1e1c087c6a12f0d8c8484e33851238ca84ac1471dea05ca849c0e3012d4246103827704a140be105902ea11f15ec2a5508d809a049a458c389070222c265bc3fd1f45220e44185291111308665b815502b23082833c0ef01d6168a82fc43720cd1e2e82f878b18c5417e21c905ea1172d9c1fe8b32a11316dc7ff8650a10f081c1818250925f010407c8163024524b6496893107fa24ba842c20f048911be0ec8f7c888f0f942378446a107173c7874e178422385a840c30306be381a83fc15b01a2018a83ec3d10d0e0f2a83dc4ab0a8e162283cc4570c05190610682708c7f18fc06186409f03169c7c186131f0141de0258090a0eb145428d852116ad412e0228068909f039c8254847803a1092421c84f108e1464421484f8a4a144c427504186963702379c5c5208100ee01d86f2a08f081c82350738df60942838c547031d41be1cd8e0ea0db06ec06b8e569c03380420f506b839241a6281812ca0cf364c21e8d9c8de70674379479d86ca1e72832c2ab1b61418e30985c68e6f0eec350400381a609f417b87371cae1ae40018062a0c310fc6c94e6f841638ea362c5e90821106e17e8e6e811331842188c5c801f003c20f407185ee081c16a80710112106c36286fd04a5411e13a9046a0bf11046ce47b5893a0c14039803d0f6941762df85f2a0b7169c2d8505986063aa282bcc6b0376319a82ac4590c05414e1dc8e209f7b07047de5051844216da08ac17102de045410147d78fae147c298884e8faf1f5c28b87d2984705546114cb782b6055c0a88cb6a09f096436c8132848f091c826c3ab0489412e14d806ea093006c134504785ee38ea380c1510e01411616583a70589410e1039041860a094a81fc4ef024937ee6fd8426a07b175c7e0487f91120e0443f503b88fe40e61f58462a06f14ec0bf5035838203dc099503380aa0724367503182c2050a817c2fd04b140b60278410a05711442bc5029870a0dfc4c748d587122352813c0ed0b3d40963cd87870bf1408e39587610a8140861c08a668ebf1e1c3af501f9e5a121280ec05d02860094062501b80be09ac01380c4a033228404288809c3f021470f501787f240562d485b0a0270fdc2d850118b36152c78e84f0a01f07447cc4f878aae3e1c33985f91c7a1a7a7c3c5571f0e394a7bcc6091ef2180a806c459090d402e3a787749edb16f42dd80511ed9402615a8604a00f0214802c79b0e9a11ea7b9c6110b523dcc2fc4e538aae14fa3c4ce530f11400e30785ab0bf1387e0d28e1f09d93b1600c8ec4a003012c04c4fff8ee21e4a69ac5f71a69345e1b08d169ffb19fc1a783bd10393fee25d864e9ff3169c33e8dc09fef01fc03d854c9feb36d43504ff380fe01f43044ff18aa61e7a7f7c60d0d413fae31286609e9b3d3434c4d1f85a60b3c64f4c9199220b4468f4fd780fe01e426584849ddb16a42d94bf180fe01ec2b5854c903316a415584450bfd00d601a80628fc73fac3f18fd7103200940598149016a0f2c41787e7069e01fc03d8bf10e5a0e540bc854f10b92fc63df8eed10ba05e45f84eed80fe01ec776855110f63fb62a98e2097e301ec5f886970d313fae3f18819076a20ba7f4c4b51fcf1e6c35a864e9fcb1e1c3944fe38f2a1e6a7f0c79b1fbf1dcc2d84fd98f0e17ea419c3b5077220ca7a0cf410bf5194e3cd86b50ca53bb603f807b0af61542413c07f00fa39da40ec6971dd91f8e3f184f106f214a440e47e3816600943f181409047136c24247e38fc604747ec47e39fb6208c72581010cf63f5c40c869706f21f8c40e817909c21eac3768761033e15040f385530b3e209a411c37910453f762ab85409fb701fc03d854e9faf3f5c1d68fd986f20e044014fd7875a3f56417837110293f4e34a876a9fa315c42cf4fcf8ede1dac33685b29033206441d48358aae20d240cc37910313f36188821104d53f2e185820d051209aa7e4c04b01293f1e4dd83f7135d3f16348861b1f87) (ReplayFast.packedGroup 6 0x45e4540474b86f2149451746718ce225243a5493d8b56186c870474b8ce224f43a5807f229a1154221917f0d024314348838116da212c3cd878723162d9c2f1914f0b761024018822b230145fe3a5917e927b19c44a4893ca3030df44de50c587022dd249ec3a70e9624f48bf4a018a5e280249ed0c523021a041c0893ca3030e04503517f94a214bc52c517b8d02465274bce970ccd45562f486669d3b3a7433351458ab637f23a5c6711292455433885290e9619fc8bb85230d22110c5db879b0f0e0dc48c58acb228a2ed28bbc52317794556294852314f1451634685e3229e37cc2dd847d0cce378c3c550b381d60cfc53ec0bf03f51d2e294874b14fa0ea44b7474b8ce21d2c53e83811292042433f8bd3176e1a440f386990dde45440cf4a858d221a6253ec6930ce21d2c33f8a7d202e2a1486e4f4789961682542ca8515a31a4c8bc4aa987f213b2542c6930cfe110c3cd8787178e462c3458bbe94fb19c41c0874b8e96291e2948a8893e3132c32f49e7867a0cd4062474b951645e43a589498996167249bc3f120291d2e540852514e919c61d38671231e1d2c49b8687228924de1d38671231e1d2c498c68714520de452c474b8ce20ea4343874b126224dc1b88948926f1a1c1d4838112d645f41b88944926319fc1d48937127e464449d474b8ce21a1c1d3874b1262279a4f7c479201616d24f3c1090886279c4f7837113e219be042866e93df0dc455449e786e22b42498c3a70ce21d2c343844307021a4c33f87ab0e9e24c48be9156926324c44f3808522fd279e1b889ee92630dc4553474b8d06110c4988a4713ce29f454283fd010a169c23c917b0e9524c63438931149645f45404931a2aa45f451846718ce2295c1d3918f0ce20e9c4984a3f80920262498c93114b21a04503893da32a2d7a498c3810cf61a4c51f8a530b5224b68bb87988ce30ea41d38671127a42cc1d383a90ce224f433f914b08861a4c496916d08ca12842569197070225d48cc896c925b0e9c1d48671127a0e0449686930886254c65b896a925b19fc498892d231124f633f914b08862a2c4a1893f1e8e45b423284a1095a465c8cc893c9e8f24fc49b917d127532de1fe867f0f561e6485a874f0ee211e41698cb68ce30e9c8c783a71e8e460c1c081090cfe110c50f8b35010a19bc5e18691230119be33f822107fa19bc23c83570e9a19c43cd51838cfe110c5458a472306279a7a3c3a7231e3d1a8cdc69316762ccc8ccc79b0f0e462a8cbc5e3229e1784331868b1c65464e10a914e9e8f3d1c1d38381232619fc34987ab0e9e1a6437781090886465c042917d08ee069425a81e30b42165c5d951978cfe2cb48cac2212269464e4fe917d14312dee289852516f546461fe91889e8f0e9c7a3918fa2da4634232516d805e00748b6518d818602c425084ad21da197c2f4833ea31716ac30d85f8a31316a43498fe0a30f021423c518587fa16c2522c0ef067d279652289e5230702148c0c7ab0e9e45fe1fa84789e8f0e9c7a3517d87fa16a4349867f1fc145ee3b885b09e8f1a4c7a391798cfe405e3cc8771202d3d1e33f8443148a279404286990f561bbc3a78477096a454467081a11e8e29d28bbc771202545d63b88cb6a2e712b406251718d32021437781a4a2df02143d5874f08f145b61f585bf0b7617a4120516b881e16fa8a1d169228629628b4c3812221457e8af8356a2cf0e0489f516586e22b2a8a0c3812281458e89b8940a2c32edc1c08a76a2bf19dc276515d81c6024a8adc4b50b39295e8628a56a2b30e0485c515786e22aaa8aac379144d454e1be89b4a2a305d42a5514f8bc616f24bfc38712fd43b625090eca29b062c2a5471d89421192337c71d0e3e1d6434c866f09d9452e1f684a908c9452654090c31511451e2568648a28b0dc41c08abca2870dc455e514186fa274a89fc371129544f61b88ac8a277263c1ba8a38a273138c6e0454382ea150a89bc37d125544d634985a9226737dc2d9513186361992812c6930b52409284cd0990a19243e0f381e5121d44be33283390bdd44b6250859ca25717ac14f51298aba37f2893c37f123144960868ebca2470e0486e4ec180fe13bc27883eb1d8144861c08bc0a23f1e143b89014a23b19ec33e8a80a1d33c742cf4071819a01c23ffd0e90ffd387670e8398a237075c1e8511986fa27724c0c3871301445e1bf8920817b008c05e511586fe2472889c7810f1d44461bc8a28a21f0de451641ed83da031205ec0bd08d522e61c488b8a21712d42d045c984ee1722851c4ad062a442a7afcf5f0cd219ac2ff875f0a893d7e3d28f5f0eb6428a886c3eb0b75442e165802f08d544260ea80fd031d441e1f885bea20b0de4517510397a62ea43488dc2a203169c82050ff83ce069287ecf51034943ee2d38fe09eaf3d5c2764dc39b8643da6d0c55d1b412dae309869e96c72d8c5b54da1883a36825b1c61316c543e6308861b16c943de2708e52882f16a420b901696fb15745be50f580a2104a878d0f1176d43ce1b88ab8a1e3155c5d450ef86fa0e044ec50ed895a1992875d09502e143a61c090e786e220aa741ce8307bd105e20b85fe96d3183c5b450e587022d7a871c2e10cc9438620e85c695e70ee457950df87722c0a86ec37115a5436e1c0837115b543661c08bd2a1af1e1c86ac7bb0d41))) (q (q (ReplayFast.packedGroup 6 0x287c34890b488f32ee45938965142a1a4423c5017817a436c05e83c9218e458488883a7202e14bc544501787e2436434883811782287c74ec2211bf13a2619a829c9b5b099c1e0836e926f3a7432f40bd926e370c05e49e386fe243205ec9372242278c49b8693088602f45388a79202e0e9c744911d0f4a1d6c6d6868514d1405e1d389e3017a29e449b869314e22a3c2ab84431d1244743b587a50f6e1d6c8378dad147229563468a68817b24dc4f18a5507520e9c74484430d0e43743408693204a1dac3068733017a1ab487683b3063e405c8ca8a1703ce0f7a52ac3c914aa45e28c0c0e10cc92956340869314a945fe02380e1012145e61d39178a2fb15742ab8b80a2f31a044f189370d26110c7448ba3178e2ecc2ab876b0f4a1edc3ad906f1b5a2b4c8a4c68d171122ee1c488baa24311a41f5911189de0f22560c68514dd278e1d389e293070e1c4c14a75877637f2537c3791581278e22183c9070224dc6e186931d1229bc2d4867b13c529be33d87a50eb629bc53a8dad14621a345304dc3874e27942d0912d1b85440e38d877106ae42542da4ce1810a338287bcf51218143ce2f485c093df08ac2de4937926e27bc1e490c7880a13ba85dc5e30b7541061aa82dc93df1d2c49bc3c9213a0e9c2a5893721761a0486389ef202e152c4a48175208245ec50b49efa18e0f2484e83a70a9624dc85d86810d2627bc4a9893304421e643b883f71f4527be1e4909d0a96290c86385a9074e24dc85d844321e6285c5948221010a0fdc4f750f38a9605d482050e586e227ca863c3c9213a0e9c2a5893721761a043498a19218e252484e896b0d02152c0ba869314ae2eca863c96b02ea290c59690b5176542ee0ba8693088644744f490bb12922504540911d0d2629e43cc87ab2292079c3b886ed033e068408082d309ea0fc47d150bb928205d45218a4b14f242d604287ab0dda338249bc381126d40b627784f112770fac81644798f560214376874f08f124de33d83c9213a1a4c49b893b14ab16a44f1c7990ee23d3c2d84937874e0f242a589e30cf61a4c3cc877114aa43cc49b84ee94ab19ec34987ab0dda152c0ba8a5493c719ec0ba86930886290c3d586ed0e9e29544f14a43a25a11940178023003a3b024f1c9e31486021423cc479034642561f8810109e94106349868114af1eac3768a558a864302529c4a1095a198a2a1c10109e10136028804d09e90f261e4854314ad19c630d90d72315150e3388a6d0a85293e1d3916c8a87293c2a18a530d021a4c1e4879b074e1dcc8c08a0694a70e042a14a4f879243942a1c67121ee0f2452c85430d0e44422a1c6710792293c5288e0b0886296c2ab854314aa0e9c8b6846b098e294a52ace0b0886119c2508a53895a465c3378a548a870f245288671149e296c2ab90cf0d26110c5298dfd216a1eac1d982a90ec2150c1d1466fa31638f44a143c98ce229b4338866f0d061a1c1e490bb0cfe448484a8bc915b62ea42d3869509c2410284ac66f07921a1c8ac4939976e2e546d68ba8879319c41e489e50cde0e9c2d08dc30d2619fc49c503f89c2137c5bc4939895a1ab41d990ed063e1a6439a85a103c60f7a1e4c3c90ce229b23a5c3a7231d0f263a586710cde24e41d383c90d0a40fa1e4c6870cfe110c05e860d22fd02f623583eb017a01fc35683c707920314267866501c2122281fc6870cfe030c05880c1098e12b4876865f067e0ea414d81ff212a05c4891919507020dfc455474b8cde1a1c3a549398ce219bc23384ad0d5a11a401683eb003a1284876865f063e1a1c060868502920ecc05880c30d260e9c19f829b0cfe3a0c0f18171207e148c863466f8cde19c487b466f927219bc1d489650a4a25ba49cc671127243de2ce89e58942279280bc933232a25aa6e1c46b22f23cb2460c389118124e6338893914db0e9c74449438c361a7a49cc3a70cde19c42218943127229b4349867f07021e943ad90f70752259a536c4430cfe0e045099195233924e653686931b860ea449c4a6d8a4629b24a1c94307020ea44ba49438752250a6e1c67f1b852b461be89d0930b0e1c4c24991870e2642337c671074e3a243374a478f321c6c3b883570cea16ca4f2c4cb08cd19be4f28671074e291c33f84430702287c5e0866f22062cd44a48bb693cb0e9c3388e8913ca45f43388ad112921a4c33f901708864676349867f1766370c5d14ad193ca2b445e3519b8d26405a8c6c0df012127961c089e4a2fb2794338846708d20e9c8b686930cfe1e943c084ad094202c406184430cbe43b419f85e70702466c8be8bc723162efa8a3ce97228d45e600e8e7c93cb1a4c33f90170d2619fc338844313ca0e9c3d2875b1d1229bc54190f721e7252453a4e89a2da463423549e58d2619fc2218469074e45b44f2466f821219ba561c01b1d1124c63498cb68ce319c434391790c1a2b0c498868521e61a0c343837108862adc55785ab083a17e43c2c7850efa171a8c1c1890a9524c656189310ce12b0e3388ac321b7436c34390ba95872b0c8c151918702252a561c68522f21834343868308861a4c33f879b0f0e0dc42fc85ab1586144c56b51838d0645e4306868708861a4c33f879b0f0e17e42d58a3306f22a1a86dc68721b546061108eeca2ff409489151798d5a0e742a550c5867a199a3a5c6930e96) (ReplayFast.packedGroup 6 0x48ce3248664a46329a4917c37d139526061c08980a45b0ee4576522b815e02b41e8522987723f12913ca3d05562a22912cbd305562c52045c3af0096022c070809508fe0cfc06180bf080a12048fbc3ad035a39f48bb85a114ee1a348fb52238d1a2cfa045c3af0902022c33352218c1218ac1614e998c123a642de408b875e1204045847f1f9202b405880df075a40ec53b868d0b4a487e2c581ad0a95022e2dc83af0902012c0458f5b243e39f42d2521f809600fc0d98e7d02e6485a89dc05f017644ea045c08b075e12047e48bb90cc94876346858a8903012c240521b942e148c503521983ba05c28fbc54f0b192ee605780b10c91022e2dc83af009601e430186090cae18a43158fcd058600845dc8f5b01160eb40628e7d14ee1a3459f85a11bd647da90bc8a520e92ee6161802b1f9a00fc7e480ad01be0f441d681b314ee1a340b98bb8a42b129c26a5213894a135286ec31904d5000e02b800293070e044c14b798ab62de283ad0dd20ea14c45ab5211877238847458396a2832c3430d8b06930f45044c348fd8aae156c47e838116f1483e09b836e932326441c0837d13bd4836018810f09e145de85a8381216a48142919140a1b745dc29490daa22f0dc455048c1a22e0e044604f378d023cda54ac3b907762a52905d0b507020dc486cd0d9157948262928a92a2ef45dc5ba51e79b622bb2814cafb1b622b226b0c0690539343e1dc839291c70ed44714d059a0a0f5c1ee8d0e9a0b35841ec8d04a02f479c8149016911f40a41c3888ea40f481c1ba83771139481e46b8385134546f68de8abc91230e241bc8387112148164de837d14b1480e1dd83b91541480657681f38a222bd20f6c1f303d947fe0e883d0a3fb26f48fdc511139526464c88a8ea3f306540da51f783ba0dba4c3ca79070e261a382c20b0e0947d61dc90cca3e712ec7b8513b80ba02e41e8836e94ef25f453b913aa3db2a34196898e92fb0e044be4a678a3a299a47ac8f50a2614b448148f78a4223da8f5d1ed0a5647aa5a2cb71123e14545cc444f890a3cb42278df094e70e0453948a58a5214d445248ed8a5214d447649ff93fe144c29688a693ff27fc29088a491eb2d1429088f4a3e314a428e89fea3df14a428e8b44967b14a428e8b3ca3db2d2428f88f8a3d7144448351e9940e283428a88aa915f0e2445751e7a05222fa877d0ef1511445e88b8a8ea3cb088410e897aa3c70fa421451e18b5217e2752c4ad1d49477e1528e49053d3f460fa8fd0a1c3183c87051dd86fe29628edc7b91c4146968d287a4a36746cc16e51d981621632721ce431f05475e27084e3169144d630791349b6f133426280c48ebf1d7c6db51d58a322d02518c3811461474e1bf89149707144c5c151d18a3a297a8e7c3ff09e947360288411005e091233bc6770a812c9e308913494bb2c9c52e51cb87e213da4f1c9e314e1472611482350061266e1bc899aa38f0de44cb4f1f87023c7a8e2ca8f23870dc456f5165a2ca29e2887c381221d455e8ab8a4aa38344f453851358cfa1dac3d291350f221e0432882cf2369447e88f91b4a2eb19f43499174a37f0e2446551bd86f20ddc47c4ff59fea1e3a65bc693196d46ee05387630abd3a1e271855d1d0e3882752c07f1d4946e633f8dfca36f154c6fe4e3da36a38f43524cb7888a32da86bd0d7236b16a42fd51b38e221dda7ecc79b0b523f628d8c75f0bf145d68ba8798a35f19f489a51ad897611d28d5c0b10b1546a606084d489b3136407780c3068926561c389949c57110c71546538652194a233c4ab08cd3d0e2218f42a34f0ca47f151a58eb615028d1c55b16d546863088736a33f0ca4328519d8ef21e3a8cbc6910d262f4a8cac4ab08c9463e349876aa2f3083c536516189c236da890c01b005e103a888c045054124e634989389fbb13847ee51018bd208e42e050dd8a5641d24bec379070e25f286dc52f16b143662918acaa173392c6ec50b5a16a29e42918a58a16b14bc2948a50956714a4559509d870229de1b88a76a0eb245429188f8a02f0df444e48af964e22ba7c3c4a508a2120a709c4ab0b15370e1948f70904701e403f80a9016e208a5efc05b00ba05c259fcb3f0a4614bc5ef4d89967e148c29788f920ea2d2259fcb3f0a52362259fcb3f0a3a2d5a6c4c51117012f7e28b8b489773050c1b74bab8b56183c2fd4a5d917e0ddc51c48fd91fa29cc2aa8a6a91fb156c2ab8a5c8b2f3e3c0b445938a6a147447e45918b2236242cb8d0e8b23164c2c88d0c964f0e041b8837f11ad2a2e25f8db294ef0df44d14a6d86120b1252bc3eb08c90e0e1b98382948711147c34a158c26384a4b2c38122c924fe258842487070e0c46649398d221a545d5474b810a2f7a374c41d20c511e61f584688793011c04840bd8792370c05e8479151214bc53b447988f202f41e486810dd21a0c343868507022e545d48bc117922b6c271869522011ba605e83c921b21a04221869107020dc43d28adb0eb61a3449c447994da0f261e484790a96252452144798792152c0ba909d017a11e4544893f14ee1ba434390b88dd319ec5458a5688f30f2484e80bd202e11e4343874b074e1a0c2a5817507022f0459a896f176e287c5e48adb044233842d3834b22061ba223cc3a7079202f484e854b02ea405c340844308f20e0459a8bd312de)) (q (ReplayFast.packedGroup 6 0x4a0e30084649a730d341ca486186c234e2412c4331b29202e430880b250602ec412528d8d2e0d3435840bb817602e402f805d074a0dbc34383d0a5070de4430480b8702202a93fc6270c053cb627c88431096143c43049e593ca3cb21dfc1c3077d023e0478486a14718048514afd8d222bf2587c691161d4476340911ca06303e4818407180b201c229ec6950a79188618386208e2b015438a4fbd80e63ef2937c67d0ed53f3e33e8fcea443013c7088122a423013c207520d80ca0312905c5770b4148060768e7e91a70e2446951c58d4e199289dc6970ed5405e19483de9e9318c47a44b53861e3ec20d5c56b0b4102568f785670a5214bc5a9408b875a0ea40d5808b0bd2025480b84cb1fae199c19e859d0b4a07bc6f6510180f201fc243503b9eea3c4c2414f6f9ede02bc19a8069054d3dbe1388f6f067a0a7a80bc095011617a431692a09fef01ec03f80b31d923fda529c38106e220ba3e4cf1f2389198e18c86608c5b10142dd45978812440204ac3af0752022c2f489ef012a102c0c081ab022e48340dac1b50fba0dfc40a41b587120e043e441aba2761ffa0c0c4030b75049608b8a5c812b022c2f480952176453c345928f04723db42078e950052482c1d48a5d03ea1a24092854f03564a0c0d682950b2d049652e81f5079a433c09286610cce18b431785db09a203142cf855303ba45a481d929f240104969108a5c812b022c2f4929d25420ea480b81b5227602540c08a530cc249bc93f854f0c1a154c0ba81252402198c8fccb9d14b714445ba4663a4221a7c3db872524da0d341574125a19e47bc34983811cda296a04ac5e9075244ec80b8663075217a419e80950b7638449468124830317a44f781810b7606a4708924b0a9d06062f489ef067a0cd404a85bb0302384492592828cc7198c3308667177213243249239017e09841b782a523be04dc0b2816323f106d604585e925420ea480b929d219e0f3452e81f52546294c33186610cce132432480bf06320a940d5859f0aa616340da816322d240ec9018dfca2d314a48b441b582da06d409c819483570ea480b8a5303ea3c842a78f8f035605b2951c08b0bd24a8452e87ff075216f4910c335052a07d491087e302e144164b29104a543488c905529f877237f252ec8af14b94a7604585e9047216f2205c40b22014a6e29785350fb1165e2cb81b4a533446c1b7529784564a5612e82129edf01a41514663812a3dbc331529383ea05ca948c4e109d9296e52d8529151d4a2e2a9859e824b0494945528f802a008c207528ba51a0cd42f4928b03de0f442de81ef1c220a240be528d866a0cf470885e922764a34207802924420a542de4181836a01ec0c081b4a51b07d400b8045009e05a40da813b03020652945c5a50b3e3b0c0da522183ea16940b8859f03ba3cd286cc3b9118506060c080c5099215a42d050179eda48825d0c1df07a12ace55990d896f308b42de4125809e0492447d17d16f22e82045c3ad0115044e08990168117022c4478117202d4a268bb837d23f7145c4e551778a2e29a2447c11702270e04447408b875a022c53b91770752491480b920503ea16942cf84d123f607d42b3813f0ae605c4089806aa3f747ec1be92878a2229a28a9d15314954a165688a709ed30aac7b452838356153a940c62b24c2199216bc2ab05ad49fe2b3927d0352167a93ec5670a9549ee2228670a4f3494c8765277883a2e72587c6970d262c3a57ec6950d2e2bf293ac40309e949ce3128604a4e336fc9335221a42a4882923c37513e5346e2df804f248d198e5dc8662993332446a48c9905aa346a925c07f2495491e923916aa4df1524529ca5324c549b61dc8394a4d712942c55269815202d419f52678bc21a246f9526586120b1a931d16d08c9494e0619252a4c30c241878604a4bf453c3128fa90c09497618482c2a35302b48d4525b83aa050a74cc5bd1d3201442dd52598bc63faa749c0bf1d25495e9159255861a0cfa089c019022647e2781cbb91e05494e058833ea4a3083c164524f8c5243b4301524d83aa03f40a04f2f80563cba925c3eb006149261f590ed08c5491e1f585bea443180c910923d803600bc8b5523b81860b0a157d22713d106ce2fb82ae811748ec04581b309ed2ace2978ab2a4770eb491d83af007e48f480b92458a52260291ec1f50b4a05cc089923ca3b302b48ec52438c1a1812920c9d706fa2a1a91fc97b06fa27a2867c681219d48f62658f6ea4770eb48bb4e139c26153a91cc31b0c9148969128a22a46f140c7de5235962a0ed456f521f8a1a2cfa90ac6030c12083c9104d6b88c2180a6b3c3911125227e1c38389113d05f60be836e934b0e1c1bc89a4989331246b384331ad547de8ca854e81170ea40454e958c4a180a240c667242a1982045c08b0bc60ebc2408e94a0772b7c5e98b3b1762111466a4e958cce3a5c74a48fd8cfe48a2045c08b059a120402588fd01c2025419f847f080a02fc06191f691fb0eb447e4fc98f0217ea47ec08b059a23f40258e7d01160b3424085a4935b26941da89ac91fb022c16688fd08fe3f24058903b14ee0b347e480b1015a1a3490f48fd91fa29da4c9c3bb1325347e68f8168a43b0b24682d2210c0523f604582cd22ee10147e480ad0162037c915921d0d1a261c4c8854911fa34122c9c52f0b25) (q (ReplayFast.packedGroup 6 0x3bac21e8c76a6634cbc60b813f26624cce21c8c78a6631a2c96a4eb385ee0bf46398eb318e14cbe0b2932d06d631d2996c3d918d54c8621a8f9aa4b73e44058802f084e410e2eb8c80a03b4c646354dcf841a0a2c1354cb989364c8463f473f8872305a12bc2931901003e306925b1972319c7338c730e7e052c0078c6f052604be072922b1b9d003e17d849d264a17141b182570dfe1c0c6ff8741001e04ba733cf111b9f10c463b473fa03a03948258c7724b6010c636873f18de0a4c037473f84ea4c442e2873f1c7e410a65ccc8324b603940b2904b18ee10d463e8ed31b9e31b4037801905360a4c3718c7318de32e41ae93111cce4242427c84f18e5496e27c850118ce073c0b28143003240766e78e41886a31f2033c4f9265a140463381cf01ca05940a1925b028e407400c8c6906ba0c3c18d83150632373c0338c7318ea31c46378c7d04e6036c1058e40a65b12cc995c4fd18fd4ca621b8c16865f0b3c13a832ea09341240354ac3851e2b0c03543e587ca48ac63b4e6f80ea39ba993ced319014c9613a827d190231b460b93231da631f2991cc81086e305c6f080e52629295e23e8a56a64312542478c7b18fa01fc36b531f8a8e382a98ec3d718e93aa66338f9f1d514c6e0ed931b0282006421a843918fa373c60b531b8872305c0b28c6b086231dc6408f1126330f7463953179bc609dc636531587ba31aa989c0e502ca39240378069002e00742838c7f06b64c5434288c10d3a4c4c63a531598ee128c21d8c7ca62701847da87b123bd4c462e283e3093a107a987ce2d20b94c3627881171ef9434619e866701d20a9a57cc69315f141d683a88ef8a5214d429788ee916722cc1bf838914952a0e8688a8296130d3c40e4ad996120ed456c4b0595aa0ed45824a9b87760ee454d4a9d87760ee454e48e391c6436291ad30d04dd436686c88d89847057c611520982be30a2668d203246932269018a9987722a641dd9208990b321416982cf1911321664282d119a14c3632082a695f31a5434b8af8916723ac1c088b2a117422c5df498987022622985c04f024d48ae022806a8f5b127c3d64d1987d6104a61ecd19050a30f28d8c1f10b4540960f8859e925324a48124a9987720eec54c492983d2079449450259132079c43e4af78b1230640624aef957e0ed45774ac795ee0ed45634ff7a4c218ac3304fc9873a48aa782c437085e3172745cd7b07b2345264ccf6d08191fae1c087ea987f079c713480587022012617c34f076a2072428c237253d212605980a903fd211642285130a4a2142422c8450a32212260ec7ab0dda067a60dc405220114fe22291b10a7d306605b8ff6948719f4812487185564b7c74587368e170b5c1558fc90e1511ee042847a90d730fc3fb4869983621a460c82cf183921a616882d3185d217e03c807d1931216605a80b3079520fe435885f10d221c442c8a43107d30fe1be8814986702a478243c580fa01ec1e283a2985b30cc2fb8c3e83d706640f54c1b983630b416a8c40a6130e4441d53079eea3c4c2425305805a4ae62a792b90a913dce244848507e2110c7b9530388a215a42a45301845a3d6a97fc67b1fc54bf62298602a45f0e0491752fb8cea16d2805c47b201616da97cc1f10ae6167a083c959020e2502319c6330cc14bde19a826105492d4e5a9865ea5eb14b447f52018c5e4802979c691077a3f0a978c381116d462633e9188a5df13c4976c54f08de152276dc01b1db54bae0238098a5d308cc2de52e7897619525a9c4b316a54b962f4865ea5c712cc2558602a24b062c89252e189e2013c27752df877a0d3c1c952dd8c2217ea96dc0fb0a954b662658482a5af01f418a9200910322241bc8880a1ab2e3c48d851516cd1ece18a82ca8cd31a4c86a87870bf23dec33487b2a5ab128c2154d33a5aa09dc1408d32a5ab348c13d8d189ebf1a4c7af5027a04e16725cdc67f0ed52bce5798b9aa5a731dc2188c78a5a3219c3fe822110294b1601b92c4a59f00a420852cd8c724b2e15e8604a593498475c52c7895640e2663c1bd198d4b161418062a58703bc26b52c1815a030426b4a578942295a95fc4430a914af60c68ccd8032333295dc34f07294ae60ec818ca56f07740a34ccd805a10424b1c35f199921861b18860910f258c0f48886a56b08441888268a4b703f492d4e0980823822959c4a907da10b24b4c00b002238ea445c88b12d2079448b488b83d2079c44552b187d64652957c49f0c454ab62b5854a828b03e40a252ab863209ba896c569225a1522513c3790702289a954c3190c8109260288248a54f08dc2de51e98956118a4ffc9ff23d13ffe25d83f70c9e3ffc2d852a58d223f0a951c48909b6114c24352a18efe1eea94fc5e50b794a762308548a51f433473a8f82a1cf01449254fd98cfa3f62857cad706e22a1a72ec1cd00f603b472e4f2d839a063276cc241074a386236bc0e900b6077c36b4e238c060b1a5efc1c91db1210e30090ae9037189c330480b897a388a3e9c6270c091f460ff817084071f4c101880b1e5a14cc292801f002a2f7c09084f10fa11f4e796881b101614cc28c8843022e1f4a40dc80b1e5a14cc292868d06f2206c08b87ca9e5b2044405805d00b63cb410190e710a6146c0b887da9e5b4a3c4058f2d0a36045c3ed528f9022214c873c68d21cd) (ReplayFast.packedGroup 6 0x31b42eecc7118e613ce16f8e9e81b7196c26d403383a2076c635814d18cd0006000803318d6003c0e78f9f182d00ce06d803302b6000627986d3000231d499681cf00ce04c2096c0d701a601be635800f182d000627986d300de036c0db81db03ae1b1c63380f318f200040968c830dae1772363c1b703b6075c0ef8c6701e641a463f44f381b61ae427985d584ae305a279c0db19020a441468c7318da034c962406f81b601bc1468c8080df036c636806f04a109be63b8dd718f104c60e781cd18ce3944634406f8262305c01b835d00de034c03186b90da64c740e881db03ae31ac3638c6682d7003c80e413184ae036e06d81cf18d603de0ed933081b701bc63381311906036c3a880f681b705ac640826f0262320c63384f301b631e2279c0bf24b60a0e2eb826a81ef319c03781b7017e305c17d80f701a213cc7db8dff0d7a018c21c8037190231e481e8c6c826304c43fd41ed82a2305a0b5cc67001e053c6354131815a006c0358c67182e04c460b8c6703c605340b582828263054407bcc6b03a231d40e98c7f039a31a405f81ed04d609a43fd85c306ba320c728849f060e1b6c07b876501a604c20f6cc6b03a231d40e68c6900de030405f80b901662f5c5ec821118e20e8c1c8889303da43f449244f389fe1cf21b3c0c1015a211c035426f815a02fc824406f815a02fc13984f300de09bc640922b0bae4b4a037c4f300de0d9c633412f909e3202037c12f00de13ca097c273017e09a400d80ad00d613ca037c5d504e602b464085d10bae320c63c80db029601ba06dc49d015a48ac63b835d085e31f409780db18e9175613980ad017e3e4a279c0bf182e32042ea8fc109e517562ea8c808ff702fc99f826a8e7b31fc0ef81d3266231aa141cc17036e0834636803705061cf463a81d103b6075c0ef8c6b18ce03cc63f80d109fe018c723812c8e7b305c1068283042231c41d9873d18d6073463483a31acd1cf61d99330850731b41418c81186631ca310c7630e790bee0ad8c6b039e3e7a098c62118e50006139800103a231ac17d814d006704c460b400198ea00cc000409b8ff631aa000cc7504e6305c42c80730002001c04d8c69039a31ac0a680630d721b4c7914859982e054460b8c75060e4cc463581cd03a631a463f849f10b200dc636828901ee034c639485983a631fc24f830704e601540db8e370f5b034c12846c18522320217dc1d718d201cc0988c1705f61b043d688588d83077c63f849f03ae31a403980f3036e030405f8c1701a20bec91b86c118f10bee17d82508ea30d7405680bf04d24ad4137820d18e231b403a830119721eb43a88c1699730d8463a4c33815a02fc74d46c78d8e31a21edc3db18e921661068c6c8ff70f6c63940f781ee01cc0db83610e291b060398fbd0d8213e401c8eeb18ed1eb60e881df18d61eb463f475184be3e42371c06b182d1b5e99f84f9005e19342808c788c9b12c4216455983b605221b3c00f18d60d9c99844f3850a31b2261c0eb1d7d0f8e21b8c7884a332041488c72844b003c98a420985363982098c28f263104be18b80e9001e31ac0dd8c331c5a01ac36b8c77003631fc1f1826b0a06170c700813082570d8410382770606094437f86fd1bfe39a4003812a81b7003c996406786c2319a019c28f00cd003e64080db18f2003c0198c7481b7039406d8c6f05264cdc00e806a81b7036c63a820901b631d4072922b00de01ac63b814b02ca00746339083038e320c21d8c7d212e372a019c209025d003e0078c83044a31bc01984a71c8109368488c6c844b0394112825700d5089612b801b062e09ac64085d70ba231e40078c8281b7036c01942098536019e1eb8c72806703946f08c6d040e093402d81d1201e31c417e803304e60a6c63982f10dc60b3c12886fb0dfe39c46ff8e8d071e082463c800f19060c6c65c80c500ce01ec00b88590ff631a4034813f2679082602d80e5201e31c46f08c6d00660a6c63982fd040e09cc12681d10dc6094437d8e71041217d47778c830bee31ec7ba83ed0bca089402284f1082508966f984f91eea170c1f68c83049a4c4c633903518d24c7c6fa403380b603948078c7105fa3784636820700de48ac035816518ee005c0198c671f6a0d8c13b8c7305e2094416786fb0dee089427983f912ed036e06d8c6f0526175c7ca40db8952128c63e84af0916016c07281d11dde320c06d844798e63c4499c40db860a03946f08c6d040e093402b8c7b00ee31fc63e827b01b619348198c771f421b8c12886fb0e061bf43a187511cd2111c2ac84c2a06731b4103824d01ca412c0b286e318ce094471f90329ddf0c6c84184b100520312371c35d01ca31bc1b18c670dc60594777471387b631aa12cc39102fd00360e3805506ca00247348e7b0dfa003412c4009800e0024827432f8c9a036c1798317062631bc6389323264a31b420d8713065d40d612c86d920690256641849d093e126463c8c7f18f6181470584f10ace15ec86d861d012a2edc2918b6ca68b110460b5343886e31f29a0c14118cd4c869908c6aa67f1744640533da06a319a99dc5f505954ce621d8c76a12f13e4182933919023b4c84b8c6ca6731bfc6ff836302614cde2eb8f95084d4cd602d80e701894cc61ec8c7485ff01d417f8e68a65f4cbc60b848b027e4cc463e848f18f2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e42478c7d0412125463d42098412133c26891950c4e14242c542078a0e193204dc0d903aa03f463481c3013e31bc02b8073002600b4053820718fe026c247848d18f231ec28385d92565026e01680d901fa31a40e180730026027c637805703aa029c012801f0002122c062820718fe31f47cd8eb9013508263538646840f126c63c85d91e1d075600f80250002031c03780c5094e31f206cc0fd18d2027c637801f004a000464180d9018e01bc0628c7d094612942508c7918fe31ec29d84fd03a9076e2fa904518e107567df86210ac9036664180fd18d2070c04f8c6f00ae01cc00981d503b61b3c0538e691c7e1d8c39d80d909f2081c63c85c5083e0044366420789f203f463481c3005a141c63f869d0ac63c4c63e40d981fa31a403980130386027c637805703b61b3c3b28e3f005a081c63f80d90b8a10a463c40d98d3a027c637801300564abc2fa904518e240bc1ae80d8840f027c637805701fa31a403980130386076c3678e3f005a3c2c63c85c506be4204848932504fe31b46398de3182d076e07e849f093a126463f8c7918f6383495941d59906027c637805701fa00b42e186890d061a2c06c81d50926127463e8dcb18f107562fa85c3190631a40e1807300261b3c05387651c8a188c34e8c7f25c6070c07880010b1a14dc1dc817e81b303f4634809f18de004c015904518e20d7c0e183b300ae01cc1548391205e0e8c54f86ff0dfa1cbc734861d077d028e12b9328813f0db40158271013e177c63c409f805609c42ed826901fa31a400980a301b2305c3d6809f038a31fc2529342814b11341c7933a813f176c06c8c171906127402c827300e6027c05240d98832003c06c901c814700ac13485d5004a007c00080c5018e00ac13885db1906127402c826904e603f463480730026027c05180a59c6e00dc640828d18d9028e012801f000203140dc8c6b086e3e6a04fc00102961a240a3401385e6027c641802b0026028c99f82708147027c6418013267e004c179802b04d61b0463982f906d231d2050c6c104d5027e1838c7500260bcc0158001013e09c434183d2813f0c1c63a8369002500ce1d38e170745004e637830305fa31d4638839b18de0bdc6398001004a0bcc0099335182e0c0c63a801f03aa31f417e8c71060a320c016802b05960f2c7a5868d0c6a19341f1401398de0c0c63a82f30002004c1e882fd18e20c0c1cd8c7480270c1464184ad18f612c463c83e7096631fc00f81d518fa0bf463882f718e60c0c63a80a50146028404f82f301e200ac34d863b058a0b2c16f838f074231b463482070a7640dc37086e500261d9c01b8561182e165401941d5860a320c00084a71d6506ce017801b084e02c42208c17052601aa095cc6f040e31e437987030dfa1d0409580d1265505ae63e812f886a31e2095c49d060a171402b9311083e31dc00580450256034463f412b801e31ac0df8e69018e035c0358c730536320207bc29b1da6197498740f3861e39fa06cc29b051e178206ac3010365034664080d118f208947338c7281a30344640801d0d9605aa069d04318dd034625780078f623202001ce3f205d000606a8c17001e31ac0008c7f03be4cc2000c0d5182e000c63e806f000e31e40008c6f036e0304056849101a6052c724806918da007421385c301a2411c09740d381aa305c0078c6b01a603dc63340d3800631f424880d5182e003c635806f000e31e40008c6f018203640eb8c7506060d9406985c308563dd427c8c7b00ee396a06cc00118de035460b80d905ee31cc6f18c6d040e31a40018c7d001e31ac2ca8491000e31e40db80c106c63b9413b86db0dba38fc3b382550b8610ac7ba84f918f614ec2af40d998d201cc079800318fa1244037800118de06dc1b1871481ab000c2208c7c81a70004637800318fa01bc06881b70606001c63c8365001a381c27c827306cd03460018c7d00de001c63c800118de030403b8073013e31ec63483ed03aa075c6338c75001a13e4212406f81aa03640374033801e31aa003ce41000732040018c17001e31ac0008c6f006631cc17b80d7000d00ce05f8208800f000c60b8ed318da003c635800118de001c0a78c6703b607540ee80d318ea31a463f86fd00e604c47dc4007800231bc1268c7f02620344039800718d207540eb8c6718ea00cc1b2812a849b09340ee8c66849b076463481df18ea000463783651d2204ae36c812a8263126c0988c78825700046378003182e3b4c12640d18006305c7698c6d000231bc02b81b7014e1b3c6ff8e3f01a6034463340d3800231bc0ed8c7506be4242068c003182e3b4c636800118de015c0db803301e6075c0958c748067000463781b71e0d000e0008c6f01a631d40ed81d70066319c63480031bfe3b92001cc8101a631d40ef8c7f0066075c0e88c6b01a2000c63c813118d201cc0008c6f00ae06dc35e827918da0bec0534131893e125c641813118f50bee0008c6f017e0bf417b85dc8007034c63a81d718d201cc0e88c6b01a2077c63f81db18ce03cc0198c81000231bc0db80bf0936140c8358003246e37fc63982fd0d7a31c413c84f318d9034e0698c67039e4cb2098c3ed2105034e17d800118de0d9418181b701a604c463580d10e01034e0008c6f0db638fc13f800118de0d9464081b7017e41648438e3901a6) (ReplayFast.packedGroup 6 0x7240038c790a06015400980f1003e395c36880a30e8231f43d08c7b029e397463540678d060f52005c00918de015c18b801118ce07240038c790a06004c078802b17be1b743a080671cf6002c20f85c306d209c2033c02b025a034c0508c7280af0024637802b18ea015c033812d18e60c2c06980a18b860282033cc75000e31e4078801118ce015c5ef86dd0e8239640048c6f0392140c02a8013005639ec17f800b18e2107c18885c302d609c4641868d0d0e1a7442b4009814e04ac639800718f205fc64185c500ce004463381c90a06004c07880d3001239ea033c00718f2004463380f106120c346388c7506ca019c5ef417f825631cc0088c670392001c63c8503013631a400980f100020c3c0ea816b1cae39ec0bf814b06ba0d946358c7501d60f2c0c181fa82d7026c634802d005601d403b8c7102d631ea0bfc12b18e60c3c0ea801118ce07240038c790a06004c07882068257004463381c9000e31e4281801301e204b40958c17001e31ac0ed8c8302fe081e0a78e5682ff00ac03a807718e231ec0bf81ed8c021eca0edc12d0022319c0e4800718f2140c00985c5264a03620bfc09b18d20e841ed412b825a04aa0b5c4ad0c020b2c0c5846a82570044633801303921c0206ccf3112d2107a069c00718f2004463380f1003e009400080c700de031463e84a5094231fc7948c7a813700440ba80fe800f026c00380d281af128c63e40a780220d8c63340078022319c1b18006814b31d47cc8c70813f0044633801f004a000404f409b805a026c213409f9df603bc63a8ead06ca31ba04dc00706ba0044633802b018609c41b18c6e800f001c2578c7f0022319c24581c9094631f403780f1002612a463d80770e2a052c058801900d207b2033c6d9205d015e0338011805a004464180a5049a026c0088c83061e31cc18c8c6f04f60c6c63a831518e23c0404d801119060c64637805701fa31a418d8c75062a31c41c8820b061e31cc09680a7018601cc00980f1005a1bec37e8e710dbe39a4158817f092a17d404f40a580220824641401181360044639830d06120c2c63a8c7118de029437d80d70b860d7c81740d7814a1bec04d801118e60c2c637830d18ea0c2463880d718f20d7c3d140d78136030c76640a581fa31a404d801118e60c3463a830918e20e441858c6f0416029c061801301e200b473886df056205fc2fa85f7013f14dc2358c7a8023026c0088c6f062e4c72008c09b015e0064008827304fa1b8a008c12d014e026c06180fd18d201cc009802d013e31fc24f8011182e029463c8ef3025a39bc6388313210231d2052c12d0b8a411c6369323264e31f2008c0a700ae03f46348073002639a439d86cf1c7e00040528c790b8a1bcc7038011000a0d7420f8e3709f2052c0a340a58136030c003c02d000d027e016809f0926127463e80a518f1027e02b812d014e026c07e8c6900e6004c01686cf1c7e027c63a80a701fa31a4039809b018600b47708c790b8a420204fc0c3062631c410586f3013e31e2053c09b018603f4634802d038a06e463f8c6b001e305c999809f8a0e027a052c5071b95026e052809b18f200b4285809f9902174c216409b814e320c06b8025003e000405280c5018e026c63a809f18de03f463480130b8a127406c40a78002026c0538c7481b303640dc932081b301cc703835d2635035e052802d1902035c3d88c7881af009400080a5013e31bc9928c73266a04aa053c6a906d60f4a052c09f18de036405280a718f1029606c8273013e31bc06b80a518e2122c058805701fa31a40398013095e12a42588c7f18f6320c0e2853b0da21d1c3d483e5025709fc60b40d9813e31bc06b80a518e2122c04d8c7501fa31a400080d918f212bc25484b118fe31ec64181c50bee1c2206cce4101ae0294638848b0162026c63a809f18de03f46348013004a128c76884a518f2320c63f85c5038a39ba06bc09f18de03f403781d518fa128c25284a118f21544053873f18d201bc63e84a118f6129463f853b0946320c0078c6b01ae31cc06c80f70bc103660078c6b01ae31cc637806f18fa128c63c85c5139e0a540958c6c814f4c94639827f262e305a052c0fd18d202940e28c7f095e12940b540a5814a12a4250816a814b03f463480730026122c04f8c6f00ae029c72286d10e8e0294058809b18ea03c400c802b18f6180c165838f206e31fc25784a518f231f421b8c17263604dc03440a5891603c401584b1096612b463c8c7f18f614ec81b83e70149026e04f8c6f00ae03f46348073002603c401581c301b2075404d8e45040e122c25884b3095a1b4463c8c7f18f61d1c29d903707ce0e440ed844c840f036410382098b9a3202103c025003e0004062809b1c8a03640ea80fd18d2070c04f8c6f01e200b4015820905f6081c63d8279208a37c4638853704b1081e01680d905f6081c63c81d501fa31a403980130386027c6378057004a007c00080c504121b443a383e706061a9c3244303800217d422685370d4e14242c642fb81b2075407e8c6900e6004c0e1809f18de015c0168025003e000406282090da21d1c04d8e4501e200ac63f82fb18f614ec81b839118e241142fa844d07ce093217dcc6904f20be62a5846a84f3015c2fa86010e0a31c2104c20918fe126c126cc790a161932104c001040e)) (q (ReplayFast.packedGroup 6 0x28e0518ccb02a230aa051c15b029e309a050cbdb17ba43f204ec2fd1cdd026e0ae8c22812b05d41c8854f088619c203bc5e9254d01d60428f6080df183c32740638576182202bd00d07fe015601882c100a711643044039812202bc0718e15058900de24184870027038c04840118c1e16ac385400f84664a7a005c31b1f65002686c83bb11c5001e0038d4d05a6348a003c2d505a23472002c30f0cb60d12001c63f0c8e12b430440018002000c07780548007003c60b844118fa31cc00080ed2629000602a8009013631e42518061001e305c01b806f18de09f40968001000a01d47cc8c710016170c6eb8c770072000c3a286bb0dfa018c04e8e388007026c63c84a30016170c21383e125aa004c63d8c830002018400280751f3231c42fb800700061ea4224853708da3b7c0088c7f037e07146358c690352063a008c5070b36415a005c01318f6320c04d8c7909460004030800500ea3e6463885f700de31bc1058007006e0bdc0078c1704fa000c20d86fb0e0639c43a187310562187c1c7864b09ae11b4225853702f6002a002c01318f601dc04d8c790946001c030803700de31bc17b800f182e09f40968001002239bc00280a48023003c60b85c300210016003803700de31bc17b800f182e09f409680530006000471d8e07000a0d741b28e3700ae319a03acc75094600040e381cb037a319c63f8c6b1dd2141c2cd86830b15004e04d8c7907da128c70240078002026c63c8061000e320c24c8c7b091600dc0378c6f05ee04b40078c1704fa01d40098c751f3202546f94007814231fc01b806f18de0bdc096800f182e09f403a801318ea026c63c8061000e37aa050c03700de31bc17b812d001e305c13e8075002631d404d8c7900c20004248849f092e31f46418c7b0636397a03ac09b18f2000c00080a100ea050a050c09b18f2000c000932f029201d62838c7f0922127c03a8c7c813b0d740018001029604a49a040758012320a037c06f062e31d41eb803680df02740378c7d00be000425180c5005232042eb8f12806f00dc02ac06f18f900de639809d00c20154640800f182e00045eb8bd9096a002432e84a31f56320c7588c7106020284637820b00ea09cc14b825318da1c0c72780370e621ae483f8c6b1bce31fc098843f18ee11f463d85f71ee2187a03ac0011902027425180a118de01847588c71041619740048c8300aa0d1c1a0830d059a31d403a86fb0dfe39c43b180d5055a31ec6348df309f2320c3028f97263e14dc2b28c7e80eb003c03a8c1681430a4418585d72035027e23e84d6813b31e404dc00f0e7d01d613f841a80ab003c60b805518de01d463c85c5190600249a140759902170c0378c7d1f56375c7ba848680df003c9a2406780c20314014842680ab3204148830b00aa398463e40558b86320414880010616406c097830b00aa035a02bc14b0281003e640800f18d6015c63e83dd01ee31ca02bc225088d0156640829103660a0a009cc67038e3aa2008c439087e09ba004c009190231cc1ee8c6b001e305c21f843918ee31e41f490828013320400480f70b9e4ccc60b40099902002402d805d00be305c633816f1f3e31bc3ed87c3052e0d6c3e340099e4e00047f98008801b0c3470d400b832a31a2004c0ef01e5001e0018027002e00a403f8c7b1902125463c85cf1bf5000e0008025003e00b40088c67000e31e404d8c690006122c24e849b092a123c6418c7f18f631f42a384630d4e374c83d8c6b1b6e0c64187831b18de31cc63a80d10f3a305a001c09b18d20044633801301e2007c0128001001231fc03a80030016320c0b584b3018a003463e8f9b1d8603a46358c73182e0534836400b8006002463f801f013631a40058c731d8631f4006c007025d002e0038c7900aa31bc2e2800918fe000c00580750022319c009801f004a4c9406c81bb00ae31aa001c07500aa31bc0038c790022319c00980670006028464185c5001a31d4186831318e631c4992832f083631f438187411f7e4c4463d8dcd18ed000e061807500aa31bc0048c7f000e31e40088c6701e20274037812d18fa31cc04f830f061204cc6418c710db6171400140a180ea0154637801118ce004c078831b062a31d463881c706ca3ada033c07500aa31bc0048c7f013631a40088c67002603c42a38c7b00ee019c0508c83063631d40e38ea68143019c04d8c69001231fc2a38c7b0a6e01d402a8c6f000e31e40088c6700261714006873918ea17dc1898c7080cf030c03a800918fe004463380f1013a01bc0968c7d18e6027c18783090266320c63886d50e86019a03ac00718f200442808c6680af3cac720405580aa0c2c639831718ea015c3894067813631a40038c790a6e151c3d38c7a80af0044633800718f214040078c1700aa0c2c639812d0022319c18b8c75038e0c446388075002603c47cf8e5680ab015460b802b04ae09a4345826a80ab015400383e280ab002463f800b000e31e40088c67003e00940008c7d1e56129463580c5037603a460b814d0a02002463f809b18d2001c63c801118ce004c0788e5700ee10cc63d8c770a8e3732005c01f004a0004063806f018a129463e4009805600246378057062e002c1ae826900aa04b41284055813631a402b800b06ba00ac0048c6f062e09c40338c7100ea170c134801118ce) (ReplayFast.packedGroup 6 0x2a3a081c3ab0dc20e9c0818a3d0dc6008408383af14e205e453c81e7216a13c4346810114721b4c79e869c82071b841d38103027f1a3488b41038dc20084081868d2279040e37181070dc2040c09f83710d1a2b2a09fc1e70d2e1a040bf41038d021b841d780210dc60eac1d381010212150c27981030daa0d3434b86e10756125c902813f04ca0dbc1d98f0c8dcb179c7f546e38d1a0eac1d786e112820ebc89f86e187561a3408386df8a5e053236cc0e51de11b1e00b92ce8bbb155c112449789e2450a083c021075e0eac1d384970bba041c1bc810109e2433c3428afd06e22a3c53889410d4705e43514107892e17743428021075e0eac3638371151e29c44a081790f1a1cac39686ed0f7e1b4c083906e8d8f0de424b45dd892e0e9c1d585dc89e728f4363894c892f0eac34683a7075e008424b86850f920ee427985530dbe0e044a58ac902f21b6425746df945a089449a44f38d0a2bf42cf81e309e6040427886dd8dba187c08491428dbb04042788a390a5228a2279c4f3145a24d451c867b02fd13ce0f5861f02f213cc71346db8ec21ef471046d98e5a1efc71046d786de128e1e8830d22610f3e25183ce8dab05e45a7810914e11b4e5388e2712811ade1dc8e270d6e1b9a368c02d003a049a35dc8b10d751b3631c86028d97408c95d422582f20892363c10915d91b061b889408c3f464449a44978c3e2892039c0730a76125c8dd46a5844e08c401844e79c224c2a01ac0c900690fb681381fb0b3d041e0f1928a82070fb40838105020629621f6c8f91112042445f4021874e00841d7927d1e4a159c79084b10b3a167c7ce850d0d1239741f681db1ba205ba0cfc4b109e100860cf84e7074e0ebc342868d079a0eac3e4814d14ba29dc34884f109de4bb408d83eb0886008430a86a50cf64474901830109a612e460546a5875618541f88a770f120c441808410833f1a341d386850756433c3e486910d82450c3638dfd0aa6152c0ba86cb0a4a1eac37686a503ce067a365c3ab22860e9c1d787c90d22433c292913f0d491b1e1d583a70f92149490146c187561a340a646bb947a0dfc47046b9a3a629e2354cd3f0f2e354a352ca39151e28f4351cedd0f191a761da92ba80430eac8a18a5d004229da33cd119151919de43f86770712250233bc37f10fd19364ea837d150118d61c0897e8c672ed45db89431779188e26586668c430e0488b461f87022a822eacf210ace17522fcc567129117761b88379147915f62ea8548804340ac1d783a7092a3f6c1d584f10bba13bc25885d50042089c23f857b0afa17e417882110566483414e461d999a4ae230aca2722ad17e6198833715ed17767ed84f10962080c1e945d58a963c946fa45d39b5e09c418c86048b2b0df44d545658e4612ba2b1c3891179158693e85671e5a16822afca9b1609142e8698a7e8a0f03a414e4503a18213ce79e84ae896349f42b390e8895312a41c088b8895f0ee469c44a992320dfc540449f8a5e28ba24dc88f17610f4e086811b0061032e0dc80ca81db03b41e9449588aa4c1206dc0ef01b512460738ac2800b03bc002427582c638220d7c4ad1085024e0d7809280e309d4038448f8d222c9a246c69322690b3e16791ea89172244903444d8b02460a0f5d10f2381032e06581ea88970c2c7d8409f8942027a224c5471be1111e18a86011a7510962128439086a10c462d4425884a10fc21d8c5e884b36442208c58873b0e74747441f8d2e3a0a191c3230c2a19420d6c54f035a121220dc61305c90efe1df8a8887cf3bd427843bf877e0de43468a3487cb05e48d243e387ae1e521f0c4ef14ae15221edc1f50b410f560eb819087a7129c00543bf8a3a2992158c4f1056213ba1d0c67d0b4e24b21cdc04b1cf90e560bc83b904490d9e2d385c686cb02342274347a04e135c2ce419f8212067a197cbaf02f225ca18bd0ef07022632188ca3706130dc41c08adc860f0c1c5e5861b179d0c1e308861317910c165e68bd50c1e2f4a06dc4a701b50b760428db905b90c0e31a8602860317a497442ff88b24bb217ecb4b0a5a242217dc5a716d64a8483142f78c12180c18a864685cb3fd432742cf8a3a23b2165cb530ccd02060408c85190d0aee27885671e420fac52b8df50b46392c84c868b1ee90ac62ce90b90b3d0ab6160821285070d341ab427d82f207941da8e271e7a4aea13cc4450ebe17e2129c61304a509be7f7860484b30ee4351425787f20fdc58e42539c621a92128c5a70cf100e602985bf201a083c02482e5007109362e892aa844b38843db820b8e4a1d7433b8394841306340c981d90a9107260e481cb136502060408c85199e0b5466c4207803600ac09141db815e29f20eac5bd0825072e1fa8fc683930fe47e341bf81be025a0dec4a108c506ce1558baa8353128c2864195823a13c20c1c5fb1fca0e4a0bfcf511c4d05ee07d818e82d7011c8ae409381be011c049414da20a45920a1d20315bd05064478bbc826730f413f8277186104c601782c305920c5483c412f8d0617ba00cc02b00320912096d1b30b6504ae19a86328253189479d40f78c563bda079c40709e903c608c835a81af0e941e840d589763f9a069c02d003a0482068c07f00be0c648b940c780fe12ac7d74007800e328c64a82cf1939029e5bb855b173d02966e692c70b39))) (q (q (ReplayFast.packedGroup 6 0x279a063c015018d03de00a80f691db005472f48e3802a439a005c015001522f600a92c89173005490048b1802a4b5a43fc0151cb921e600a8f4890eb0054925486d802a36da432c0152391218600a8ec090b700548074859802a3ac242bc0151f61214e00a8f98909f00547da433b802a0cea425c0151e6920e600a8dea9063005475c482b802a37b2410c0151b91031600a80c480630054018481f8f061dea40bc2970cc920462b58f52900f189c82a47ffa126460404b47f38e0e1a1c2a58f8b0fa51f962b587070d0e1f4c7c592ac8fc3169c721454d9e3615323edc56b225a0d1a1b2c0151fae132c2bb833b0cca189c1b28f488faf1b043eb809081bf132c4a485a5089e037c73e86c10faf00746f847698ed23bb23e8c70f0f9736ac3dfc2a90c091e9e7a191e08ed31e9c3bb47198b4e44e2384c4590c120e7c7ae440787fe101c02a4057802a015c203900c8d8b0264800804709e91ade04c9001009216fa29bc015253a00c202ac01508223d740c5805489ff0e041df42038552490a100c56b0b3d054e33a85fa824f1a546e2411587fe13ba05dc4331a8502e62d590e081571c244b18cd2810321a40a9808080c3183c8cf405f8a6e118a02ec60f077d016e34a879880471da4672401f8b4e3f7a00ac0150176017402d8023003e05c2011c02306f20e243e5402390560ddc3ed401f83c6007c00a805d00b605bc0fa8101023a008c7ce85530ace15c41d2805f0fca216c43c86b71071017e1bc87e1104220c435b88168047008c42985111095008e1bc851d103d007e00a805d00b6007c08a80b90156017402d820101361f6c1bc87ca803f1a343e887d6802b1ffc00a88110d1a147440340158ffe1a1c02d805d07020dfc3ed817103c605bc080837d0fe6017c3ff836f07660184011801f002a080c43c868b0d1a07d44368853024e107427787191c4243342a984ff10ea33a44a486c48e330fc402f805b0f6e1efc3b787190e6a0f7c18f82a5053a08542dc835725f62192423c3631a590d864308cde86bf0d841af8cd69087196c15247038e0634fa3e8c0b90156017402d83ad0fa1209633e90fa8ff70fdc04284b920151f0e3e18c63104a36723e3c3051b1d1f0e82f8f0518c11ef620e8da28f67062c1d840e581ca48ac27b47b19b1e361c2fb8d528f5b08342de47a980f6432a3d3c71105ad1c165dd852916a90a2e021820d05161c1403580af0d16373a3d1c5a5167d1e862d18b3e8f3b05e474340d78166035a334c6110cd11e566838ca3033233ca3c6c325065a28823bcc67d0cfe2d7a3b4c4ff0a0236023b3c76706f20dd44e5476793320e1c5624765870e265a3b1c199125509a618c82688ebb064407f475187b20f7466d47478e8e2b4c1c3899e8e8f0de41ba89d48e8b1d141ba838712951d16491837912551d0e289852513851d064ee832912f5074e2d281d30b391cfe36682f68e7b423498585be8e77018c2568f3a8e7303042314563893a0e042b1473189a2199224ec91f06fe2a320e3c6910d2e2c5206cc5c5093a03620e0c2b90c0906ee39881c10376071c67647318e6206e40e18cc88e63331c662472f8a2623da395c4ad25051c5e03e90a08e2b02bc0618f848e272c6c1fc8b2a8e1702f42a4470986c6345a382c06b015e09a2381c36319cd1c06110928e8dff1a441d046fd8a222e72379c5690a991b9e07784da8dc7322486d4305860e0c12370c4cb0cce121407086c08dab11bc27846d389fa13fc66f46c1890a41dc241459989c609e60bc82788a830ce42f38660892f196430241038a22256204ac3af012a2564010851112b9025627783af0756250489b83af074e253434b83ab12821a043d28723075e125c08185410a6e0294360894b012a0eac4a083a7129a0d3430482a90b320e4a360c3af07561b022a0c54109e11ac62d390128a830ebc4af8095092e1f941d3894d07562504080804f06e2252c2cc85410e2e0a0c33b8215021a4ae4925867185724a522ccc3b90d0e25d22a0c7231b6a34e40ba92ad0a963fb44ba4095875e0eac4a0913f075e25bc1d7810312a60eac4a083a7129a1a2c4b686870b560d344ba83b90c3619c40c186a1088a1edc4af8725012a12ba27dc0650539040e24b83ab075e19dc4a0837d12560dc44a590c712d60e9c4a6834d0d2e1a04010895d0a8225c4345896d0b4e13bc1ff81030bd610a43b6841d0ef21ac483184fb09c625d46cf856b12bd15061d787e50fce00844ae83390996252433386650b4a154c2f3860d03e207e44b680f71e9210744b7897506ce4a844a144f38d2e0e8224bc3af12ce008428b895c820725b41f8840520b625aa010c3af0dc2040c01083710d1a252a09fce2b1fcd041e2f885bc8043041c08180210d1a2592010c5230dc2008408183ab027e1a3424b817903d5125e24b81010a060dc43428ade827f040c37083a7027d082e0bc869c82ff19f489d410380420eac1d786e1074e25045388a3d02f213cc2a081030dc20eac5438021020e0ebc1d38a3d128229e40f38a7102f213cc3698a8d04160efc3db894302fd082e5388a790daa082c39987690f6e0f7c2cc831f096a199430686270d422a3a36ac3b902fd1b4e4a08a7903ce1b4c3b484bf0b311b4e51e894114e205e42a0c75d0a8219ac89d44f387561b840108a71020e29e42ab817f8d0a) (ReplayFast.packedGroup 6 0x2444a2c4cd0b49123e69683790cf634ec2478747114e2b3c3428ad51f8a0e9454d448f9a2e231469d8d2d1a3a0de433d83ad128a1a141d587d7233627b455f848f1575251669683a5075a19ec34987a50e461e6c3c391891a2e34ec68e8379192a00843428aa307fa27ac5528a91128a2ab40bc8f6895472a8c54989ed10322ac269dcd1d155d34b65188d1d228619ec8cd4d1d918a06545248a30990314746404d1786f22acc46281950dbd0b5e1eb82d69a0f04747b24ced897a36ca674c5b10ce613b23ebcf59099617e44a481f90fae113a64ac567074a3252673cf591c6a332a507ca090a26283a5c5cb610a262e2a526c5290a3a2932520c51d14812b9e28e8ae694bf07d47ac4a5194be293428c8a50997323dc33248d98c223fea469c5e913de23460c08b1c919f17a462c86e113e2188c25688f708d607c42b68f469197316441085bc918f47dc2a548c591a60de41c488c50a52231a462c37907121a4c33d88cf1972431c46288af0916229c468852f119a13bc34282bb11b2308c46548cf86f20e244678a4989de0fc48c445c1a0ba1702378c4b9149106e60dc86f080df12fc03748d386f2234a672c30b04e1337e11b90f299b70e244404cd9883a3562451c3a51145335e340918e99a71a0494643658ad60d92158c68d0561332e265848898f715cc8d847798cf61de21f2c69707c928063498f4092c3083c76c4071807a01c24adc6931fb1072e23681ca84a319f412840579fb6015a479c8f321a9255e51990ae91bb237490d48bd9fe622f2487c5e50c592216487888503d2258246ec5291401230e1bc83891185236e4ab851312b514b646d85130a5a237246dc8db0a422b9a481c5350a3a240a557c3790a5214745574bdb9b0631542198d7a95874bb423280c11efa2f6a453c3ab114d0cc6198829e953f0fe41fb88e4921303045cf48a790a21a2c1d288a71212179c6698195153e132c7eb8ac2953f2a7c33d879b0ee614a41bc8c7b19962a8a669cc83032a229a667c3f91545332e29483f7202a2ae2570c3f907ee2b82453c3a50d121a0c4534b0987122312453c67b0a6a147448188c90012229c58488dc998b0de429a852f119924264848cc519961a340ca8b5d0cf647bc8cd8b478a3a2d1a665c909198a06541bc8cc78a522aea662c68b1212235206bc0b501ad24263458689198a24225a5c51d0a522d2a484c6890d060e9428e85351212237446488a711fe240c1a783bd055618442d48182998b14742948379032a2aba65cc51d0a6a0de44644c8b896a3dc254fc6970d260de454f4349868a2df2175c2eb06912e1e271855d07c9241601684648e5f1cbc5a3852d1209297e292851314bd26e634889b896bb2d742898b869707129c3224b5996b214945c14ad98312153a54eca9d15b12df691a82a496f702140bc8c8a96a32dec5a840a7814e155c5be46638cf628cc8ac910f1846289a320c2a7054a198c3204c9d9c5a170264ac54b0a923c948a5850c991317848a58548990f40644624c8583ce107a589cdf71f4528ce1c08379146523561bc88d4865f0cbc58942b18ae60ac2641c379156532061c08a2a98ff022c1d84727869e1c9a5a0c51d0a522d0263ec0af242531ee2948ab491e314d429488f098f308341354c7781620d1263ac30f054931ce30286090c76118a4edc9db128508e611c822b0061276e8c58553257d26e634989da8e871d0c4dc4c7189661672637c1f102d131b631182e90b7931ae7e690dd0c0931a63149038878704ec1e1836e98cf0e1c43e4ae995ce14645744b5996b214645a54887910e07940f3891098bf05b40b78065216d316e8d48e2498b310042dd4c3d82de1b640b64c33899e131c0624c2b816203040ff4a7b89a2199a480ca7b25ea2d02479c9011686148447949018a5a144c4804c27877244a2611c4452331305e4f884cb228e1b8245dc3811175302e278854b25b63c94796817097bf00bc00e824497b7152c25592ec97b340c41b74bd79c46181a5e1c16d02e201046ea4b9f89ea4af42a54b77815a46aa5aac6250cbd2d468ea8b50937326dc28c89b896a704ec1b743c187820f0c0624861a5c22182595c51d0a6a225a53ec11f14f92c9e27884ef07fe0f4a2c5c58b03b2153a58ec3d309e12c6e0f88170960b4b848524af79c361692561c94905963d6247dc05122210bf617e85130a4223ea07dc0fb03252a262ae905294ff07e40054a7d822200c253dc5210a2623c2087c10f09e929961c08a60946f25cc6ef4a358d221a4c5e14a2f84ba08a41514a2d846a03c2514c38114f517761de85dc8e530aac86b46398aae37f2137c2a904dd18de31b863901891c9e1558a288bff079c050c085014111ce33e8fe085b716a439387290ee21c3c3c385b505b611cc2ff475f82f2138c3af4a29888a138c0bc8e1d0a89279e2bb902486cb15d41b2475f8ebe20624e7c76d0f0246d24d9c4f707e237e24cfc4f113334ab42b590e8932f04741ad498d81fe03cc018497f815e3c6219bc331066e03124b9c0af1bc925a635681d120f9258e05880c103f52536155860f1756444c8cf4935a05a1522496c2a31df20a7a492c2a3053e011477c4923853e4cd4151471781c2025a00ac0150e2d1ea600a87a88897005422546a5802a1a921e9c01507a503b600a80ec8597005416548f7802a)) (q (ReplayFast.packedGroup 6 0x290c5e94d55923a238448c89210e5222aa322c6451aa91ec603f807d079a21cc66887b09aab01f41e688730ffa20ec43d887719a23552715caab13fa419459a4e27960e28745e48bcd1ffa2b5a712c3f9155938768a08b14886f36146c6843718ad2da68c48bc88b67169c2e38f7f0b652ab65b68aad15d92d8e5b490f916c5359e1fc8b6c885f360c2178d8a995708dc2df4b0196062f1c5698a1919562d7a098c1311acd2b3658083b51599384e17b80c31b3d383605780b10c8d38260e3876b1bf21edc55a4c77861e0d1263acc77063231d263bc64718ee2df2703c4d51cc601940b94ac7853210ca501c67d14052a5654a8ac696df18041644b6996e62da45b74e0580ca07e40b84e018d2239b26ffc5e11bf700141524d9d8a222d7a6cacd9d1b2a10d46c94d9d887610c46ce4df581de0d121f7c46107dd2d5e5ab8b71097a2c7a62acc551b1610dc6c14d6596e218445ba4d139a260f746b24ded95fa30b2474c8e9054d2f9e3b8905a96c317ac182863f1b2d1f1e2f587c6969b33e46f68b5e95d70aec6688be6956b2c0c5e28bc723ea2efa4aacaeb12aa2d845a686a315693396668852915df2bbc1dc83bb15252d6e0bc8958953b309454e4a038cfe2ff45018b5a981b0a9c67282a297cf2c0c5698bc1069e3032572ccf913f73e0c7d18bc8929f1a4434b8be7129e2b9404289fa988310342698da91aee35446208cf91bda280a61cc6091872180a6f6c3f507f22cb267cc3f707f22c7a65fc7fd055620ea655cffd17813036581881d1431205e40b865e92bf05042c18c0d19f232fc655819b12ba25d4894895e9bd7473c6e892b908b6429a6f4c29900ca12026a9c91d11c2247c4558d55124122160fe888497f307946e54bf787123342442c67d110a2fda445c1fd0d22222c5fc4d2b9aa6358c1688cac984b169c6f2483d8c4a1a3a41bcff3106b03dc302483383322202051c3cd1fb6028a217c42f1af51f7e1bb8aaa8fab02fc6e787d48fb316342cf47d58bd62df23e7c7731eed1f360ad89528f830aec1e6875f19a205560aa815f1849054696084d701860b0c69540a38fc602dc05981fd0b121f040a880a3106620dc41a883c8f831f343ec87df0f9e1f042ee87d49bcf40b49764ce38576238446b834f0576002445588e11232247433e881c985337e42af415b95c62aac13e8b24829f338c0a78d0c82a305440ad814f1849054666481511851379633e91329bab109c7878f7501862f5a37fc5e724e63a5431292708a6314d42988de9176a2ecc37f8b289ba721d46824dd1805a361a6e7c0bf015a0d126e5c3891b930ddc4a54cc7885648ec6634dc59dda3e0c5e4475f923a2224483890d11c22464475875f11552cc62db8f8307fa2cc26dcc46125d936de34a869715f5306624a8c19006118de31b85e0908b211442688630a1e21526cfc2c3189936464ac8b4f15da2c7c2cc8b489b0f118495c4d6788ae18226a2cf831231350e709854a959f2b3c48f4d4192362d9c2938bb48af3117c2bc4c2d985a2f1a447cb71123e149c5dd449b9b4e05064478141093615545ce4d3f94422f3c5888add16e23ff45ea4b0589de0fa45824c2d92d62e8c58186a315a509fe13f8c2c8baf0a9c2eb829c97532ea456d49139b522cdc25c8bba887b129426b44339a7e244c219843d1afd34fe6bb8c4f086e35ca441c8830a5614d44ac4d359eea3c3c3014c63a0720bda62ecc5d087e10ec6314c5d98ba11046ca41a99bce06a426b48a5914a34d269dc31d018934d6503852b115534c62418f750f8534761638212927f372c49f865e9a2f02c43604b838bc2084c18a8b82922731442178c5291d3174414e48e791d2244c25d88e6998f37cc68e4c499be63eb4301424da56a09343024ba995f22f4c5e0896f161a331c5d44c439d02288a05dc0bb04f6345c6228c49085e310a663c67d0d452cae5958cc691d312e425f88e8957f164c55f4d2d8b7e21d43044d2b89ae129c305c8ed0c1534767d6860a999f42143024c4d80061812553cccf154d30e618a82c28bef013c209427f84f609fc2fb4c2d985a0a1c61c4c479f5a0fba620cb6d07ea2cd261ad1ef172a14445b640bb817630d261dc02d003a048a61bc2df22f130d661d8c35085e30da2fbcc47189a17dc6204d1784fe02ee05d843d086e350205dc0bb1a8930e66958d351a6130b66168c38811341840444cc7913a147c4e54c81939610744eb4b919b4636642fb8d5895ab2e645d6855d17a92b3e490861105c92afe55f85310a2e241a55fc9150a3e2e0255dcbbb0a62247a55cc6110c1e2e4255bc9b5088a2742501caeb0556280a556c2ab140d2a961fa9006954743c45e94a9b9eb2132c46281d31d9d27b62d5861b128613f42e348ff8a6a147447f47a78ede1e0c3d39014918b132c2278948914f231c1f5854e85770aec1bc88a7118a06542948ab891a712fc34b8f70914f0aec8ac476585760eb48ac448f87ae194215dc6930cf6234c1d5876b0f22123c15d837913da229c294876493db331c29489ed00c22ada247c48f05760de4469852900ee1d92469c2bb22d11fe69318548857723140ca82ba8cc714743b342bb918a0de42478d17022e1a4c33d8a91218e1a1427783f10576463c3c88a770c3e18543e4910f11b2198c2228311001e45bc3fc88d295230de464049eb9c6a) (q (ReplayFast.packedGroup 6 0x4643448df30962175c24a803104be084c932829c8baf1de45878ba91bda430c3d58aad0eb240fc55444b1857633441e68b4d0df501c625084b5057633441e68c3b08d612c40a28070815710cc8a585d722fe122201ed29f0076053c1d684ef015600f41ad8797823a18de7018e30807b0d6c1d282bb19a20eac1e683ad0d12047c08e814525da1f044f58155090a12d401e40ab80fe295c1f5835b015607b670185a48157065453e81d30b4a097c78a829c80e3055401ecacf123900ee0a7858f074a0f341d583ad1fe6214401e807106b208d405586891be633942ed846d0262114c432841311d2133400982cf0296098c0f68ca5197a1e5c14c8637036e07c401d8d088f2f0e9467283cd0df735cc21c8c4e84c7098c14580c50d5304d463741ed874a0f34428803d00e208a411a8689075602ac6f983ad19ca0d642ed8131082623a400985f50b8609cc37d8299052a499c0f68d2b0d511bee1d283cd10a200f40388689075602ac6f98ce50def10fc2188c508bb733946f983cd081a23a425084d71d8e03a40b982ce80e301c41ad41519a3e1682038c851007a0e940a78ff3079a0eac1d68ce502a211b409885f70bb6042c08c8031259a097c473829d1c9a24bc701900d0912121c07d886d03764be46f986e7086234946528d3700e23572373cd0b07ba357a2edc57d0bb6098c6df88e70dcd176e2be85c5140505461d683a5029e214401e810119ca1de41e683ab081a1bdc08c8099129e1bec652815104be084c1548689155e1e6c3d586990ee61d6439685db0b622cb44b580851431176e33984ed0cea0e4c576415181321a240a88dbf0bb618120a8c5f50b8609cc69b8797058602bc36681511be610d23cbce350f2e353a37dc3ad074a0f341d5885119ca046404c894f02161de47f98b4d0df600bc41988f10baa2d02478c52912a920ce1fb8379154d1bee34480311ba22d041fb8ae107f22a9c4a88b210d462c6237bc851007a0d8e34482ce84ab2d344788389153d00f601e84f081571b347d38608807b0e940a78195079a0eac1d683590d12047c0a28833259a097c12a8edb007a02ac55d836312be34921b1c3f7152900f61d683ab029e0d6434483a5032a047c41992cd04be09540a285c3079a0d441398f4f12be00f212ac11f032a280c210860320aa114c23e82238b3a3b2c2d2403d840a026476d8ca519ba34dc01e836304aa321c37d8dcb0dee2a54042822292bf06541d2868912bd2aee47f8a9d95a60ddc48c4a9596122aaa501c8e70afa0a724afccd1152a14840044833884218146df82c324ba02bc6b044218bb61734496414f8756053c11b8421074a08a41648b0f057608541e68cd11066280c580879b12221dcc7768d6692232c3c6fc475196060aac50c455f961e2c4c57544218842053c11a823704520eac1d683a50ea220cc2af89098262104a2afc2150abe094c1e688e900264a8c0578d9e8abf157c57783f918521a442918acc9067134c0a747518d122cfc269c35909e110861d283ad0756053c10a823708422c3c1ac8229046a28fc2698751153a157a3a8c63f05760f343e344d387560e9416482bb079a0eb4668883309ea11e42088ccd041237ac344895e88430eac0a7823709a608d41148359074a0f343a8882309ea3394129842091d32b1c217425384a6331a411cccd10ea384a3a8c237046a08a41ac83a50d122cfc27a8ccd10ea18243668e0e829f053c1ad470585760f3455d46e791d218120a7cbf9029e2cfa17cce4d215601a42be8485015a02c45bb83ff1efa0be22bece4d215612220a7cbf90afa0e941e683ab029e0aec587863f060a34fc6688c0f0f4a1dac6da87910d4219441948a22829f053c4118bf9074a0eac2be8253121216fc2048401075a16f46729075021600c44888213057a0f3455986e7125e380c14d87508dcf436c688829d05ee191c6ef8dcf0dce116421b85890b220de43828613176924466d78910921315f40a783a5079a0eac1d685eb19ca41d44848c7518aa0a9c5ed860301de027a5fcc57d029e0e941e6811d1eb6047c2f5892d1b5e244415d863f157733443e349118c0a0c6462649099c9a019495181310bed239e8bf834501de122221ac8e71aee10d46b948e7886210ec6bf414f829e0d6a23cc479256224248534833988234fa2e2d2610539053e1d283cd029e0aec5878cd10b8a15f6344857c8b8b0aec269863f060a303c6c687a51b5236d45ea873715b9053e0a7857d967e047455f414f89a60e941e683ab1c561a240a78253084216fc027840f22420fac70944218bd6103421742539eea375421082f6829f1a2471584d3074a0f341d583ad023a047c08881fd01322fe42df8ff3080629f42e2825300d202b47be8ea10afa34346548cf7029e20ca2becda91575094e1e68d1118c615f42a98f0902aa247c49088ab12360ca412945c597f234d42df85bd09a60f3462980690526383429a88e70a5e35fc69e8d8d0b8a2442629c4d3079a3444631857d1e1205544738d7f0872314a688c0c3016231341a2821105392fe60fe84d3079a17ac6c58d1117f2239a715c3a519a2339408e83890011340e48e88eb123245d447c4cc99c562b8a423cb6d16ea3f145b3475199921d441ee8846999333241b18d029c6b353c69282d3194938c685585a49c5b33445878aeb1f86) (ReplayFast.packedGroup 6 0xec1d283cd07560eb483a81a902ae132c96c8f750869055e0d4907502ae39341e6815f1af6330465688a5110613ac0ac808511c9057e72683cd05320a6c12a8ca51a4a357416a88a482af06a41e6819f02ba3dd41e78427005e341415d815705920854131415d8e2e424c04c86650866007478740f989ee028e1d680f90076032c1ac804f0246036c05187970076032c1ac80f9009e048c05183ab075a0e9402783cd035205740138edb099616944f58949035e121472581db12c6215c2a981550cca22045dc860100a6057c4348c91088235420afc8a3115a0894454415d8222013c1f888750d1e06a41e682b11d42055468282bb123a462448c41238bd227bc7b740a381f20eb405180db987617da051c0f9009e032c01d83ad074a028c75d8069015a02c419e8f7d1d42161c3328bb9107a143476485890c02014c6f340a381f20e940278359019600ec1e683ab075a028c8688c0d054e2494048802f1db60c7c6d793070f16036c23e860525da0aec5878cd1110a363c70e86990e5a048c6fe8aa30c36221c20f40a3957e0eb41d283cd0756032c07c83f103522214445811106b200ec27c80a31db6057432b865d08fa0a749768daf0c0a0aec616801f8f36007c5b4415d835205740af8f751a2e161a0afc3cd02aa221428685530daa22040af8f5d057624746aa891b0c3624820afc15f122a243431c892082bf14bc48588df072a245a0aec3cd0352221444581fd249a3c242a5859102ba242c44088df122e1a8c466415d82ba4822051c0a30222013c53e887507fe34142988ce281f3057c31b83a50076057c1d684ef040e30ec06583cd19ca0e941ac90f307560eb40f682bb059203e412984331e1e40ec332871704bd094e26584d102aa025c12940f981f2392c784859e83db37540cf415f89de41d2065c03b0bce0eac1d681ed20ea032c0af835b063b08dc11a840d08260a5e1f586e082bf0eb41ac804f18760752065c3a5075600ec37f81ed20ea0aec66885e7079a057c065835b052a29ec72440cb8bce376c1d583a50dfe0d6c10a81570996032c2414157969a055c681426399962d341298157989e055c65e415f8bce376c1d583a50dfe0eb41ac90d10f5e081c16482a722fe332c5a6825302be313a12fc15504a722ac48c88eb07ee38d2108c0451d76431403441ed89de13c41d5803b074a1bfc15d85e7075a0d64027811110a24344492842100d2097c3d8803110ea1a241ff92ed028a1f020d7c1d303f616920d4cbf70011048e15d8a2305762f4c58a906515bd01c69308344807b377c14e403b80760e9401e823700e2048a074c3cf085501c6074803d046a08dc114803b074a0eac129814f00e1067e37b86fa80e30f3467285eb00e1053e484840c824718fc38240e989a600f2055d21921d5016621886e6808f35cc6be8d25194a33d469b8d0900b21ed201ec03b029e0e941e6803d008e0aec668835b0c7e0c141d583ad009e02ac0748e031b1e0a6c68940e98c7e0c1462b80e90246375c21c8d84824710dc1f484271a2e103a074cf7514ae10da055c1950f2e315c0af8441123e0b94490404786b600ec0a783ab074a011c301860905ee383463b8dbf094e12cc14e8e030b41011e02780470076053c1d583a507d6103c23e81ed015603a43028211057a0a746ef85a481d306bc001825b042502ae2e985c51b3d011e01d814f07560e9402385eb1fe61014201835b0f2e29f4688868f033e318a023c03b029e0eac1ad811f023a1e5c4968c751b5e181201ec03b074a0f34023803d00760eac1d28cab0bd602ac6ea802f04a502ae1e68ce500e335ec2188d82807b00ec1d283cd007a011e15d863f19a216fc3e3403d86b6047408f803b075632ac2f5892d1b5e1814706806918e900ee01d82bb07560eb41d2803d042a08dc11a80ab0ef201c402383f1082612542af8ba8808f0e941d683ab007600f410a8237015601c411a8047006d01c63bc82bb169a24445754047807a08dc0a780ab0ef20e9401d83ab057633441e684430196011c769828b0d1237cc2f0860d1c59011e01e83a50756053c01d8047075a085411b80ab088601c41e682bb19a2032c250925106b203a434485db1be61254266886504c637fc14b85cd063a1aa443640718ef20aec5d48ded00e2389486140e981560d8a065c8e92296382c6f984890ace0bbc2d040ab89a600f2038c2bb19a224445e08bc50cd22f1a023c2bb016a02dc322403d80760aec94f803d008e0d6c20683f10ef20eb41d285f7092a2ea48c48dec808f0d6c038929f029e00f43bc83a500760aec66883ab161e0f341d680471c9a380c2438b4d1aea329434c872d199211c46bb80e9087a167a023d29f0ef20eac1d28b0f0b1e0eb413980ab008e052c08c8013090e2d349608d25189e329434c8f7d006a1cd467a86bd0dea032c68483df03f205847638efd05aa06a43798c431af1011e94f82070592048c0238487169a38d44524123840e0b2409180f902aa10846a940aba53e120c5a68c4f088235da038c35b07560eb4038807f088600f494f814f074a00ec15d8cd1079a04040208e030b4a42ac25080e90216135c3448df30bae1254018825f1706084c14d85cd055230d46898d650a22105c5c4407186b601fc221803d253e053c1d2803b057633441e683ab075a040405580710216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e0bf8257052e1a3410a8b41098746bc8f74257852e10e4346817f145a0eb41ad810b09623f6c12b44b184ba44ac23cd2650425095e01892b9092a110c5a08b0f0cf61e643b891ef16964054521861104ad11be5c6851316c905fe1d28297087205fc34682d585fa14b44ff872f11e605668fa861302b105fe16a835902fd0b560bf8229042a11bc14b84390d1a11e40538ff31b3e219405f80c3026216342ce84b515fa19ec3b587b70f2212c45ae8b8b07d20b52258c67b0f321dc47c182d516622d9216ac67b0ed61e447b88db307ae283c5089129141505fe14b84390932367c12e85eb05460a7c0328070814f19ec5ac82d516a22dfc0bf83b90f6e43340538dfc89330984930912a88df0a5c21c846f06b208a41d684791fe612066c3886488f304dc0b7828b1b3e0dbc238c31b06261812237c2970d1a0eb4516835b02163fcc95c845908be1184018825d04260af459f85eb068e15b449144398d0e0a5a21bc92f053910d62be88e7054d10c68ec81ae885f0d6c08e811f0262109e53e842384ba10862f5892c882f116497743e9a3ea184c8cf89f6879f0bfc22c835b045230e21cdc613233d0d865b1919f13ea28148fa8a0885a32e8488d854a852f0e941d6803b05760b441b1839b052e1a140ca88d519b619ec1bc838911860d8445088c9227605e419484e30f22469432a855322b50e6e55783958d0a00ea1b1c03b10220c721b0c379237d097e408825e863b1f6c01d42f584020d6c78e92ac85e72ac4549894702f21512168c2d1190507b60f68db085ab2ba4289852515e10b460ca8cc4852f1a5434b8379152d098e313881b0cbe497401781bc84bf15ac6e8854b0d0617ac12f8f7d1e3a4b040d5425f89ea2e7c76d8411017e373c13888fa84ab154c2a4421186ee22aa0f6c2a900a507a681692ee83ab07940f4896683772f045968bbf178e49ec5d141b797721cc20d4c6910d2a2ec20afc2131a59056626e919e81b32e74490851516e9033648c8b5f0a2a2e22064cb6d140e2bb48328abc8147021484d409d888210e46d28dd71b45019e7ba8ea30c05011e23c861c807700ec03b804680b3132c2448d190d81011e04e868f013a0e941d683ab0076028c0ac804719ca052c1e692f902be1034033806500b2032415d81a88193094c21784c9019219847f980f681930cd442c865b0c1501661d683a5079a0eac01d80a3008e4be40af815919ca052c04e80671c9a253c206877904e60a64149829b00b20aec64a8b4d194a34946ae82d513e6288c4fc89330d46284a02cc40d079a094c21a865706b610341e684351c9a13e40b18e031efa181428681bb00fa212c1798059194a34dc6ae8d731afa033406c4059879a0162033c40d01922f6c62e8641079e134419a806682bf1f5c7eb84cb0b4a25240aec1f90ade04d607b8cb88193192c139840d02ba067c12983cf057642a45a6802f0052329462782c911ee00d40648d4f1aba1afc17a82d10d6502761d283ad075600ec0ac804719ca1de41e685e70dfe0aec587809d1c9a04d418e92511bc6332c3308b4d0c1a353c7e19224826b0e941d683cd0076028c0ac80470756339437f82bb026a0274726835b02af380c7ac859f169a10342378ca51f76040e081895c813b0e941e6803b0146056402383ad0756339409a86ff0576179c2e1827302be0c749288bdb1be624fc2ef92d90052108c1528b4d02ae176447b8ca5189e353c6ba8d371afa06dc06484990139057e1d283cd0076028c0ac804719ca0d6c2f383ab075a0d6408c82a30bbe2f6c206829703a904d61d583a50dfe0aec2f383ad0fae2d342068d7a808f056401d83ab074a01dc3bc8ce5008e0aec5878b010f321dc40f688471c4e0fe482d4047874a0eb41d5803b02b2011c03b8ce502be028c1e686ff04a60d6c1148235029e44044748013099e121c22b8031033e0a646f1866101ee04d40b68efd243d011e01d83591e7207b41d283ab02b21b8c3bc825502b21de41d281ed014608440328e0302c60eac1d68e4d00760d64371811902be11b41e68253029e10d4243900d01f6011c7fb88ed03c2154c6fe90da808f10d41498657008e2acc218836084230d6401d81ed042217a44f78c0c842307b41d283ab0076056437180a302320f343bc821104ab0aec5878b01108e1e6471383f917cd0846129814f033d07b60ac8689167d057e051803b0422057c065835a82bf0e941d683ab0076084403b815919ca103405183cd02be07b40b9816f033e30ac4b98c5b0986094c91941ed881a0f342f386ff057607b2108c3ad02b2028c01d83a5079a0eac1ac811901323ce420687790422019412f86e3129e0954129843509aa030c250862917ad097e20683cd0bce1bfc24082bb24ca33445a68e3511b9084610883ad0756028c08c809902b200ec1d283cd081a1de4371894f033e094c12ac2bb15d62d3400f42539eea3754112c02f1a0908460ac803b074a0f341d585e70dfe214415d840d03db33440d4cb4d1af5057e3f1884902d105660ca80a281f3047427b40cb9bc637a2051c03b014601dc065815909960eac0af80f91eb20e6c24283eb082608d41ad415982be41d2065c0f9019600ec0ac821102be103489082371819057e05184f082b303e4051803b0bd213c42064157947e434404b40f98076337c07c80a30196) (ReplayFast.packedGroup 6 0xe94034811d0216448421b8d2c80d308dc1ad8cab0d0e013c79c8ff3075a48842a2840314fa318c05880691a2100f61d283ad00761a1415d8059195614542048ff308463d8c085850d046e3d6c79c803b09b618143018daf057a11f401e85591c96058c05586ac807b00f40b387a289b70aec26d847d0d4e13ea26dc63b0c7a3ce47f986091b5e136c0568065029200f226dc6c1018a279c26d403d807a05c2211c0590a2a08dc7ad84228a2b0e9401d83ad0d0a016411b82bb1e7232ac01d851508060d6c08e85930fb6176e2eb85d9868e03041f645d78d4e47a4301451580b208dc15d8cab00764484708835b009e34b41cac875058618f4301405980b207ee341868b007501661d2805883c300c4432825d0b0e28ba065c0170a29029e19e86c080b30e5434680a703c2032c1ca8059075a175c26586871eb2074c0ca81b703f5175e0ca85928b9b3a2468e42fd822a29f202cc0a703c2032c1ca8b3f09963d6434382fd03ea07e4516809100b1161e32e829c81c3038402c81b7867a06da070c09101c206da296c1ab08d507861ca868d03c2065406588ff09de0fc48c4890285fb27fc479852d11ea0bf4480859d0772186c15585531c79120e13082891c52120a26ed2b9026e05ba12bc16918b6199a0f0c3950d1a032c26e8b0f168214a428e8b1707422d0a065c3a5072a1a342c381e1046a08a406582570b8b3fcc28643d581fe0f541b74587874a078411485c50b0e029a2e2c3950d1a032e06582ce8b0f0d6427a8ccd0b0d032e0ca80ca8b8704dc94c80fe8197032c26e839503c2029c1d282350452170c1ac81d78a2a143409b80ff06de3f240eb8f891069170e11a826105120a3414583590aff199c28a8c33027605ba065c3950d1a078411a8229014e032c1d2811d09ea141e6668dd2819707841ac84dd072a0eb40f08229014e0e94283862b0c5215fc2c482530b22170c03280cb02da04ec6f787d882db3fcc0b6800b06dd170e21286571bf516461d68ff305a2483c24045899d8a161e4718d048aff0e940f080a7051a0a2c129840d0111141e30280a7072a07841d28483075a137411482150cf60aa403e8e1906de04dc2408afd16822d2c3d28de51bf21c8c33a8d0f15c1120e144828d0cc107861ca868d0a0e07841ca83ad074a0d6c26e80a70906047c0888ff30a8a143412e8213125a15fc85186590cae161614e8e4d090915fe261833d0cba06bc2c94507872a1a3428341bd8c0e06f4148455f90ea13ba2a2c35b02220eb41d28dd114fa097410982bd0a89141e1ad8483023e141c01790a48a8b0b440be836f03ba3c942a5450786b6120c088811f1fe6029c1d28507006114c614e849705450a4633282910cbd120e16781e1872a0d6c1d683a509ba029c516811d0216118434681e108271454286813104ba084c20984cb167d104e29890a30826120a298c66522fe053c24445158052104c880450d826200c20f0c4dd074a029c1ca835b075a28b408e810b08c20784013802f04ba14540de850d0c05145628a860309f618a41114515a3d213ea0f0c4dd074a029c1ca835b075a28b408e810b1fe60782002c657000a0a9a0f0c4370c0a18a423081e1044613ec286c657000a0a7a27dc59d167d088e8ec858d10722d4a0f0c6290c1a4bac07d867b06d20db41118657000a434400382a701ee059c0f085531c02283a111c223167d10de6df8e1924ba10dc1b744619fe64bb4230845f0062097410982bd05a20dbc497813b11ee0a7227cc03108c21822275c60500fa35ac01844dd8d0e0e561d282bb014e00ec31384dd102e08a41ca84eb09f613e416a85079a0a0fac27744fb872a108a27cc68507d1108e211803a89d70d6401d88070fca1a143138817104e0eb43f98481256e03fc2a38e7718fa388a26ec395014e00ec15d8627074a0d6c1d68423023e18146df892d09860cf432e81af0d0a2afa263cdbf0c4e130c19a925d005e0a5a261c66521560a72237c627104e180c30283a51b721fcc22f8a7d0b020af447b80c50a0e1992211c685059d0b5631382d50cca49743e94395814e00ec15d8627072a2abc1d2811d075a0d6c40b84f5084610e66e686028847209c4038ccd09010cbe01d8627102e08a41d6832f07d234143e98fa71c32098c05f870705323bf487543e98996131c3e98fa71c3202fc2c28706865f08a4403832f08c23412197c7e50c4e205c413886502161fcc2bf8e0685ab06f46824297a3d2118c35680c120f905fe41387f308be160447b84fb0189029e14b868b052e1a3405384d3052e029c1d6817f06b60e9408f811105aa10e42f5859308421e5c13082a71b9e0d148ec83ec85ab13bc95c842310e9095e08884f082ff0654053c2970d160a5c21c80a70d1a0e9416a40a7874a0a5c346817f08720fa405382150985029e0bf8439075a095c1f480a7161e28b433d835b23de2d2c19789eb08de133e2948b4688df18447f48f72865f2d2c8f785eb07d218fc197840d08de184421d8d9687d32c3c33d8b5d17161dac3c887b707d20d842898b8488df2c3c33d84cf0b52169c6e18a1a865f2c3c33d876b0f4a1dec3db875b08de0cbc26e861b13da2bcc35044dd8cf62e9c46d8b93170e2c2a197cbd1175e2dcc19791611671133e587867b099e1e647f3877116c618443099185165d133e33d8dc3141d)) (q (ReplayFast.packedGroup 6 0x18142ef8065106e04ec0b645df90861f0a1b5c215059e094c57e829902de0dac5a6819f1bf2141a2ecc46f000200ec1d5806906b6085457e803d0b271de43b5879b1c121edc3b9908b1f062ad22acc67d1cf111be000803b075601a4237817f023e04442468dd309dd149e2ae8e008a0f437c5e3448d9db613ba237c00102fe047c01d811d075601a423782290bd606746cf80af24c2477a237c03b075610840cec25d04c2367a0bfc03b075601a41ad8229046a13d4283882282d711bc3bc8db7111e05ac6a0876b0f36485c2d387910ee636cc5ab8527230a2ca2040d0270189000634283ab0002020408e8b3f033a02040bf8001023a00f403b8687020226640eacb4d091a094481f84ed0eae1d4c3b9872319921ac4208419d83aa06721b1c5bf25da448443a41d58d0e00f40bf8001010204743ed81d505410cbe33f903f1ead075601e861d186a0d8c3078b0712da2e3c5d28ad716661c9c50e417f87561a1c0ea80010102042c08c85590c4e0cbc30284eb1b5e0af40bf86028abf2bd457f850f15d915660ea8001010204743ed8b3e83ab1a1c0ea4395969a0e52208cb0712da2e941058ad683ab00f400080810232047408581d51b6e03ec975840d169a0e54313832f0c0618142218071167e1ab46d78b4d0ef2279c77a85751c0a216414e866502ae12d420884cf8f5643ec3a784751665104658183b515a50e562f58caf020633ec0cc8d1502ce190462e41d5995607548908394863b2f045e28bbf098e2eaa040c6870101056e5e08b0315a630bc50c408182b602047b18411063a2cfa263c75117810c76000815b01023d8c01e8411169a103418e83ab0ad62fc41ad821524a2152422192b3098e2b943b687750e461d3c6648475096a06ac40b81f903e221e2263cbc1160628645c48bbf055610746ab431d82b602047b18411063a2cfa208c04709e9020601e83ab02b6104403b8081091a09441ad821515ca1db439187811992191c2888b95141a419457a448d965a2f04581896b15a62e8c50c8727171110460ad83ab007a02047b18af90ef20a84128848d0f4a1c8c3c08cc90c8e10441fe90fb160e082c5d2441197822c0c8328a1886c709c433f8511234e2832138cb670b5636420adc68702b606760408b3e83372e3c5b3850f1769056e000819b06c60004040819b1ec60eac01e815a83370eac197835a82b72d3420685eb04e2330c6578103033a066c68a8cfb03e20642040c1950003056c6c48411010200045618111023e4bb4017855e88df07f42ff441182b613c46c4415b810200040ad408181022afa131c67d0c8902061d58687010200f40008af90c6e2a72040c2cf075601dc0404211883a2e42040c68700023d8c0a2803d25d608dc57c87970bb215d4040809b0b4a4b0c2f040818aea040413e92eb15f2076c42b80810bc1075665580cd98e60fac3044001859e00041d5803d1ba23f6c066826302024bac08888650d0e07543e98daf08dd075612f81fd042217fc6e481d50fbd098e06680011ba20d6c27a823508210336000823705ea2afa000c00104c630ec2ef803d1b6e1de406687990ee223cc67c905a84c71a1c000835900020eac13186270fa6131c3014263807a000408083ab0ab2098c975811f0bd6133c606892d051e36bc00344cf805e31cc6d7892c84c700041d592eb020200f411b8f390b2601a42ac85d70bb207f413185fe858f36dc3bc87990ee203347c188f280031a1c1d5835b058e28fc11b8215007a36dc3bc87990ee219546e4800123790b1e1ad823707560b1c267416b82d6246232acd451235191e5508ad313e62b2440c8ada84a336dc55e8b4f16ce2d7c57680c923ae0d3c39682508c8b37dc4fd4641a5aa0222108c21113e5098e3e681fd1b9207560ea80a082b708042b58963255a15244828f2c820b49fc13187d2800304140008559010a056a246c93312de25b4246896a810315d40ed88571c0602022ffc8ab11d622242ff891485432f3c59b8add173228844b88bad0e4e2c42138ca3f0e2e393404b8099054202bc00d8270899f133c27a86090822117481c42c7899e13d46668edb072905ae5af85271765024e049816b0b49020697581011e3a020495685588103076c16380808c6f19f434c879b0e5a1dcc66490130d6216a45e4461d8d2e1a4c586460b943e462450c45e1923e22ac4758889065212ec0428be11ee1177e9088caa8b27100c655427d8fce1f7441d882f04fa21722acc9f9115627cc499827d1425133e00e85d7087a180c30280710d5910f600e801b0c7a18ec16184630c1101c670c8313079600bc39c403d875600f2033c45d0c76180a02ccb3f0aee46c201ec05910a201c402c8237087a3d6c033803d074a1a3403b8b0f186a2d2c26786110cf6469c8f845158d1a0b3a27dc23709b73d6c167443d80b208dc2df806700b208dc01e83a500e20d6c21e811d161e19ec79c868d167e30d45a584cf0c223fa42ce85531c0110f602c823706b60eb49108059046e00f41ad8067074a01c41d6840315863ce43468593084717648ec843d035d01c6343803c80cf016411b803d06b60e947f98cab1e72019c02780691eb61a1c34682cf0216143412e821300e2058c1b78f4b03be409490f4071857a0974688829d0c8e01c46ef80ef20aa47643d04069846e0d6c655804f075a) (ReplayFast.packedGroup 6 0x189c4138c331971026e34386850136032459f409b832a026a064c00101923f5c265859d0aee15d447b91c4824737c42358f47018618c44b4409b837a362401e80c902462a74000809b100e13bc30e83f1003d026e2788145037a03240008123007a2a7433e81fd1b6e056c34c81ed0e5a0fc42be809b1112235c105890c83db36dc33e879b0d321dcc396905b082106f606481bd0002132c06f81af0c4e0cf43984123800208dc2cb812281930eac064415b95420ddc47040c98d0a1a1c0644147971e040e2888b6681930cd41ac8335042a0004081803d0626032427883490ef21e6c3b981470d321cb40ad81ed1f062f2a0f6cf8312da2b5c50e8bb5076a0ca4642415b95a607b40ad4147960e3e0c58140c9866a0854081803d0626051c000819510221de430e879b0d321dcc3c3872d063a03241fc89fa866b051c000899702060c4c01e82f5066a0d2634b855e866b1de43cd86990d6a1cd439683350abe0d241f68b990a1e2eea1f6c3ed03ce143c5068ac5076a405a1f6cbb5142e2b2c03081ed176d0d2655e81ed01910cd64ac895d0a1e259a081c03d066a0c4c3bc8db70d321cb42088db702060d2441283f915da2af41058b4e86d7040c3bc8db70f361a643b9872d08223e0c1a4cb0315a6082c5d14335832a051a189c147000208dc683831305ea2cfa189c1470002341c11b803d1ec616fc13ec0fb02020fc48f182f304fa36dc3cc86990eaa1cb4064830da07e13b213ec3f104e2076c8f180fb05e6040413e42f38cfe2bb45b38b49169e10745ad8bf284fb36dc3cc87ab0d32469c3aa87610e5a1834301860508860aa481491d709da479c17942719732097e2888b7083b7281c2888a0c828f1a1c3428abf059e09c4000827d045217ac0a38313092a097c2b58a7d0a924c0c27a847d03b606aa0a3c27d0452000413885eb061a0c4c1ac8146862702a405a8e4906910c360568e490fa9051e8e781470322263213ec271007a0d6c080830d1fb609f2186c35b023e10842f58001061a478c3cb82fd0faa0a9c3c5825b10620fb2186c57d086a096c60642718d0a13ec00041db83b6190c4b441bd8ad608041f681cd0a9500061d6800083770c6c1684001874a00020b6c47105a101a601d8fdb023a374408888650a890006000806902ab1a3401d4069800200f40aa83ab00d228b404c816d04e22d343bc81bd02160cd40dd821524a20dac95c41bb866a01a40de810b007a05b4000803b02aa09c41d58a2d061a385c130825d169a10345b08099038e4bb47ed8443256600c40dd845b0c920a4425a8b4d0ef2133a186c001007600f40aa806902da09c45a6840d066a2d840de8779075628b404c92ed1fb6110c959830d06de3c94497813b0a960a7425588f6861b071c168831306360c340dd86370cc90cd603481bd021600f400083ab02aa05b41388a2d038e0cd410a82290b2613ac306862b1f4e13e442a886f10ce10742d9433580d206f40858001007605540b68271145a0eac23085eb0932067416882a304af24bc1b741bd807a000401d83ab02aa01a40b682710ef22d345168099038e0d6c10a859304ae49440de836b0a9e4ae479285c306de0cd418d8661053213721b5c1c7256619140dd425780763fcc1ad848104523af40c381370756341422f88f706d60984145828d018a199c268825686d700ec2c8836f0c5603743024271945a08dc7b1810b06c505b60aa8001023a05b2034c069059d05fe5a4841d16cd01a60aa817f00d2379a0ddcb2d12d628645c48bbf098e021420e8c9a80d30554000803b075608dc0348ac3080616fa0bfc155000205b61ad817f09ea08dc02341578cfe2ab45ff4155800200ec3468157000200f40aa823702d906de3068fc282ab00f40ab800102aa05b60db836b02d9055679c8001007a05540ab81bb0202441c1828afd186a0cbc138415582aa0d640dd41e1886216720aac15509dd06de0b68afd0cfa108c3b5877b07ee2ccc59a893d164505560dd811d157e000401d803d02ae0eac0dd811f03c23ce408e83f10ebe06dc3cb81af04c60db41b4815506d6141a211cb3b07422f321b5cafd003f19f400f42638b0e24b20f0c001037604742118abe8377055c000835b046e00f40f08215169a06ea0f0c00102ae0d6c01e8237042a13d41f881ba837b0a3424141bb95fa098c0b6c507037505ae2f58c151c11055e0b68359000200ec1d5816d25d604042378069007a055c00d801d01e2010421b8dd5081a05ac29881bd000a10920abc00100760eac034846f081a05b49758afd007a1de41b5858904a60b3c08581e1086e00c4682860508ba110c5a68b3f0bb20da42f085ff02ae36542838637896a133a2ffc0050f85178614985df8cae10922ecc2230b3a195c32d829e83c300ec167825d04260af40f08a2f125e0dbc2ec8f4a83c300ec12e82cf04260af40f0892f053601941b7924f10a617665d09025167d078601d802f007a1de41b582cf021610340f084248b13000401d816d07564bac080846f00d200f42f5816b033a1264151829f00ca0d120b5c42302d50dae43d883b10aa309c42e416d800200ec1d5835b04521764682846f059e05b40168ebd08c603040c8416d800200ec1d5835b045217646828ff3007a01a423782cf10ca11740b6828b06da05ba0b6c2cf04a616241b58ff70586))) (q (q (ReplayFast.packedGroup 6 0x1a0c00840778b5609e2008c3ab002101c60bc89d080d30fac0f6403b941a02145914011802201a4000899d0ece08a41ba807715790046008811d0002481c08e803a80d300444cc809b002201a408e8071020200042f78105099627c4353859c820b041415d81d481b30e1c8e3409b802201a408e80710002026c15d82510a221d9a04dc001002201c4034811d013617b408c814f01b200fc0098d3081b300440348119023a0004038809b026210a40a785ed091213340358088813703ec975840d155e0e52038c01100e20d6417a80d90136132c2ce844f22fe471204dc0d90576004404d835905ea0474000827d0b810366008807101360d64085811900023fcc2de850d049a17c40af84cb0c4e0af457b866480e3004404d810b023a0464000807101b20d641b140d98576047c0ad409b8022000406c83591eb6081c04d80010b7e16f461c847d0be216940e981af0c4e3c5439840d981b201c600881450fca49fc3e980710e0e4b1c1ac85be828b00441ac81078002041a091c1230a66146444b41239386148444c41119382249c4e489b116f626a206dc00101b503860fd8efd0b721222008c011015b13c459f40778a1e2b2a008c35b0002004400c8077015a132c08880e1035504460ce80de815b0d6c008807700022f7c00c80ad0fca07b495c40ad86b6004403b8001033a0aec0aa816b09e2047a03bc00117be09b410a83410bda02b403b84f110220aec0a28c4b1c9a43d477884cd091102b63ed8077842a13c4557836a80230d6c0348001045e08fc00880ad099604440a880770ad606ac22881d70a9501de03b812282a3132c01683eb199600fc73e815082234b642dc86e0815b000427881110ad61f942a585491f1e3db40f6802d1e5a06340b480ad1bc104460c8800109e2044415d811e832313c40c884cb037a15ac0d5854b2606075e0fc82ef0f5212242dc8e96837b08bc0008077057618744ec89d7134625ec4d589bd0b560d3c832867f207e3b5a0c8c001147e06442b587e50a920aec92892b3037a24aa0c8c00102220aec0adc16b12f5044600084f1047e08bc31382d50c0a00b44b081d70e0e02bc05f92811de205242cd8168802300041ad826d068208d40c880110be231646258e4d0db23bc405480af015a02c4266852d003d00460c8800109e200442b581110a91004615d821505420554196837502b62b5c0088aa0832300042788f79046e3de41a084f104da0e1c12585f10b76312c23f86d91de209c40ed80ad064e06443ca8744849713c40888f78828b05144ee42379022044211ac00109e2198c8fe42298e86082e4e989cb0a1e26f20fdcefd059507b693c846483af3e9c91e82c2837b27644bd89ab136a32041558085193506760008627033a17bc4f8419d800217bc082416b93a2276449589cb134626ac39389b482b70dd456d411f823e0dd40abc51115890556923897a828b27644eb897b13561d04008411f957a0dd44de41118be23db2070cf2d2559036e8e684f481b3000404dc2bb240d01de1f487d325023e9a034c001240e00ee448800183f60e94000401f90da1212000c3ad000100161dc87288003026c01d868d00ee01a4002801f0136036c59f83ab0002036408c80e081b7026c03480050002007c1d585e9182e2cfa03bc069000a000400f809b07560d6c03b823501c22cfa034c06906b201a40028001003e026c01d83ab1e72036c085811908c2104a06dc005003e3ce403483ab00022cfc06cc0db19cd01a60028001003e026c01d83ab06b601dc1148235059e075c1308289051a0a2c2bf4005800a026c0aa400589a601a404d803b0756007c000835b0222047c08e80d9028a055c1308005092a3f6c53e4005800a0a442658abe800b2ee432480050d8203047524157853a098c19e917f0d8221d4244414584ba173206cc11d023e1e5c17c4069813600ec1d5801f000213c4088811f023a01a42e2822904ba084c49680d9098619740f08abe81b3195c30086590b0900f6144828d0c45007e04d803b0d1a05141ac815b02ae026c01d803d01b20eac25882c9038e1de43d28db5156a0c1431f85eb003e38946ad4157813600ec0ad8145007a0364182863f0756071c000816b092a0b3c0858119033a0b2401881570ffa469c43b419d84ba11e4109829d0496095a0b5c09b02b60514080803d01b20eac0e380fb0b7e0fc48f182f30f321e943cd87551b6a1ad4186836116e1056e0a283590002056c0a2811f023a026c01d816b092a3f6c213416b828a03ec04d803b0002056c08f811d007a0364182863f075617ac2108cff04ba36fc6ad83690f8e4c2417e415b846e3d6a0a2c0d9013600f41ad8215046e05143bc81c70f321e943b88db51b8a2ad20a2c0d901360d6c11b8215007a0c1431f84f507e205aa06cc09b00761a34000809b00760eac01e814502b606f406c810b02323fcc0ce813110ca12642f5814f11ce0a7a06cc779038e0bfc5a287a501b236d44798b6b0c26469c62141bd813605140ad800100760eac11b8cab1fe61024167819d0216057c28682bd167e06740de80c105ee11f40e941bd90da3d2c1b790310b49056e000803b0756044408f8ff30b8a08a47ad842e828b0eac00083cf09e200f404d835b046e0854163803b06b600041d58ff3033a04c4432813707a9026e1d5809a8193) (ReplayFast.packedGroup 6 0xac600e80a1039e07561c0851d14c1073e0ea81ce85130e240f641d58d1a07520fed26910bd0756000801d01421d1a0e7c0a1003a1a3451841cb80420ec20dec55d039d02860de80a10002072c4cb81d5070e26bc28989b083970e241c38894837b02840ea8381148102860e582b1014207f400089970d1a06f20fec1cb00ce075634682b08143072c0fe828900020d6c0ea83ab02024bac1c483871252028444642898692072e15881cb06f60a2434686870702265c18e428983960a24460868506250dee0e582b106f60e1c922868d020d0dee15883810d1a000452641d58712319a0e5c4210396265c1ad810107560e9400086910cf61a643778389070e223443e8893010a0ee40d281e306f5072e158868b0562108434683a5000200741c386910cf61dac3db840d0bde03a40ea81cb1b26414c87d84fd138d1086158868b05620e04346869107421474531441380ca0312208c3b904dd0ac6158826312f910261548d0e8563000436f82b1000210243e4840f8d0a2a42204c0010622185433d86910ed61eac3c8874f05760fb61fb836087d30e041bc8a2a8563000430a82bb05621f243f28683221e255c34a83a08563000430a8a5d057619ec34883e91d2a18942f392670dca2d547fb844321a2124425a88ed0562450c1fe8e54856307c415880ab20490fa600089570d220e8430a43e58d221e621eac5a70ee21df42e48f82879f02142228cb48797169c11086971bc90ed6110874a872b138c1f243838b4e1ba21bdd28b0f3d0dde3498c22838b19f43f04073838a01ca16dc22105b50dce34b882486d7030c39f425b8c6a454a072ce0301c9073e271853e808f096c02381ce866b1c5c849866685d7476483341d58a522b9a00ec01d0d1600740ea806906690756175811703a90d8e35a83619ff605448d643498a6a14bc97841d580d2075400e83358d1a0c4e28e8535070222d217ec68d00cd075600e868705fa0c4c034801d0d1a075417bc6910d260bda0eac67b0f4a36d41c083bf14ce075418ec51d14d507560ea83d71ef50c4e1758ff30b7e100c58e801d0b7a0bf42f880690ce20ab41d840678702019a17fc3870fd50bf6034801d0d1a3ce417cc51d13050bde28e8b96855b097415642f58c1231a430242eb803a01a43468058856b0afc41a4229a5de13c427783eb1585082620184ee83ab184497f41cf84b613d2022d30d1a85007600e83af008a007403481cf03aa127c08b852f070507560e780451565073e022801d00d20dec1b981cf022e14bc45b41cf86e60ad4022c01d0eca073c00e80691fe616fc4be88af022e448470883a903aa08a42b58537009e011494941d58b7e0ea494f82091c2244846cf80c324c21cfc0ea8874839f00741d787650b7a16fc04587e5039d0b5628e89b6856b01a485a4297887e110423d425b81a62b0a104cdaf0ba6096c62641d5808a0a72033c52f23a1007610480210b7e00742028066835f116482a806305ee12cc060854c819b41543538f52803b0824010801c80cf01a402cc381149900760348a77003a4a7c347401d83aa0aec00e8685167e1f943ed401d857616fc10481d500d2139c01085bf074e033415a8297059e16fc06682b5074e019c00e80450bae016496083cb02e6057c7634059967e0b3c02c85a303f206bc4b44067967e16fc7089121081e21d403386030d4e0d1a14bc627052e0fac30141d5841216fc1d381d50d0a267c53741d588060aec7f98c73056a0ae414b81d515810a5e31382970c0508262de80690412179453b42c783e207e407b42098b7a08242f4806912f90a2e32e926115ed073e2f48627051505260b9816f039e0522104c20900d219ec51983110f92184c150c6911f860f5c97f4209841201a48b4420980d20aec2df8f5b08061a145378ff30fb608241d8429188b2415417b8e0d094e1b0213cc0c7003d08a62df91211c2208a431e843d058634b20a8c44302a1082663982c103ab2c742ed41518c1a180a034c3ab075a098c34580688223494c3324097812e2ee43ff4069870e01a2083c011000226fc28989cc80d316fc1d2810704c6004414882d506b603c403484010d1a2cfc2658f5905ea074c0b081d50dad01a613182910542041c0088001058e0b541ad810b01e226e433d900100d21a341b18209167a1e946da815104f22a2408842d585220a8408382d5059e23bc2fc8a9a85ab48841ad42a1800216f42f883a50b7a0a4413182a108120b54175835b25020bd691182f38b3a3d644f581f9018e1212175c2630522145216ac47d1ecd0b1e00880010a5226fa150c2912242341468d835a8523098c4cb828d8d1a0e1c0008b2a8517180c13e866524a640e2144c0110002227a13ec657087109e629489a684c7000444881950a52036212bc26f0725094692e849684972c7c0428a06846f0dd456f4235877a05e436542298c0a180c16180c32071081e1928d4883db0e1c44d41db8f1a1d02044c5df0111075e28e87ee83ab02d4133815a837b0e1c11441af9fe6053a0cec5ef0cc10046343801083233dd4787860682d702247898c5c82bf129c25286ac8247048c44e89cb0a36274a008c3a50021056e0858119006105564e78eec82a325e42898976829f18f431d80c4828b0124175411f86ea2b5a008c3ad0d0a0042082c67f0f35026e155895a8023)) (q (ReplayFast.packedGroup 6 0xab630e867d0f561bb487d82ad12da2ed45838c3f17490f0e28b8b9c876b160c24d438b844e19c2156c67d1bf243ec1aa8a86806f1a1c01b4045877e432428b8b94806f0ed408b8001000e1a2c346838b008a160c0d484270202046c15683c3017a112401b43c3835219f43d28db50f321c6c0a083c3086e0a0c58a8e1d1c010ab62138101000e0ed4345868d008a06a41e482ad081a0f4a156c00108820ab2224c3f10879109e345804509ea0fc400381a9000210f21ffc00708790f2608b844e878706a433e87a5084e36d41108436808b0ed41c58007022e1a2c346800109e2046c21f80450e160f0c5bb83ff08aa0f2424340458cfa465c3cd8773021a046c3468c1904ba01142774441842a10e2022c3f113f6011410a80bf1a390f0e00091250e1600c45bb825d0786350c93584490d8110fe7a9905500a63d745bb81d900290e2e1da8007022e1a2c3468001088210fc080867d035210e43d282151b6a0e2c50b8a23144228348d18a1c887f001c08b83b508821a2c00081a9087d110634582910002465c2204451a4ee2f32227c00107610ed634383b480c346242d680610c1510e633e879b0ee63e0c0638a86876b045c0038001089e4bac34580570d220ed44ba8bbd14462cec10a87fa80af10f421c8056889f001c08b80010d16113a21cc67d0f361dcc21e8f8308720fdc4fe442f885e2ed2227c5ad09ea0fc40f69001087a0ed63488975151e288c1da8b3a88833d3c21e443fa39610f633e80cb21f6287221cc2210b5e404c5254437951e29e45348259147910be28b8b8e884f28345118a13184e27e21c5c5830b5a05042f58d2904422a3c5468a79150e12fc50a40cb8cfa3a7487d8a8680c31874213405787ee2cca003c05700c2032c217838b0b5a005c013824500f201f421b8439075a49a405080071fae17ca1c5c7e907161f1221cc42f0196044a21bc0612536032e0308017004e015c2d6842f048a0bfc1d68997019510d634883428197032c050442f885e0182218c529100910be3468001039d109e74e83be8687088406342f784420b566fc9095018d0a3607780c509920d0a063c67d148d0186030828d0d1a031a0e4c60d234d031e18980618d1a018400080c701b70e1c29482d4818f0654030c05900c2045c06d805700ce027e2658b271eb225240fc86c1018e13c41d881611b59018617c8057022e036c2d68067164e097434585eb03920b8c06d8b27041e085427884ef07e21a1c02b80db0b6e1dbc3c882f700c20dbc302860908a605842778e0d0446027c2d142f780c2181430484531da90b8e08384f0839316b42f5825d00ae13c427783f1020e085410785b700a61dbc3c8806187020efc533851d14c601844f04107853e0a8c13a80651e2e0dba06dc0db05c60eb400080a1042a16b40838691070e07246fc42e380b2036e02b85ad01b6015c08b80a10b5a07b427740db932e047406d40578756008402b41f784ba089c14f405786261a2c01082f9075e0164213805703ee0ce431180a10cce132433085ad074e07a417186870c9248e497b826109e2058c1b741f7875e07dc17c423187020e1c4c541f7839e07dc02c80570d0e045458e825d044e19c414f831f09de0fc428e84ff202a1dbc3c89021157219420fbc0a1044e08c402c80a1042a19f427884ef021a0fc443a85b70ee61dc434381f700c60bdc3cc41f78cfa16b40f481f70f35109e010806686630984198405780420eac02b4107870e041a02bc2f900420ebc0008057062510961e1813b06de47fc0b84421817e0304324440f84463d1a02bc00100b21a2c02b41cf870214744044057800216b42f581cf081e3f5c2658407074e1a1c2d28c7114fe015c32484f104c22f62207c00100cd10361ff907908ae311a0e7c5ad0bd60ce400080a1042a0e9c0f482e30702073a171c2e309de492430443899fb64c0c06242c189de084c1f882a9223d07de348869514e507be07587a8826b07bc0fb81b1090a01fc2298134854341e430282c10061062e45384ee8027004c0c58011081d098e94080c68317269400087c882bb053c97e401384c61b7c1bc801281f30ecc947401381f21a6c00982bb12fa22bc0c5916902ba0c4433e8381115e0aec40182a1164e1834160860482bb132c7eb8f59129205741d381f91d96114c360415d89963d644a481d302b9062e009910f115e25f415d869101f219f42d6876b0f6e015c18883810d3628941c491f50d12255a02bcfd71eb225240fd82c70762179c203405582f23f72009c0f90b5a108415d8425000210344578fdb074e3d7402a83490316046c0098056884b0e944be440d8002450c20685250299103600091430576103407c427b84f63e02210c0f90576116497782bb01f2108400080d90a261d9c7b58a991fe23d4a210c2bb01f2450c292814d081b3dac28983e884933c940b740f388b23a541244055a39e13d40798054880f132c89789f0871328ec5128a8914550dee265862521c649ca173c4cb08b2121417380528693101c70a42b18c1a1e9a124c4590bde1b8207cc0f9049200041bc899481f3092400880010142085444889a50d2237e41f883fd01f20362124ca27014208541fb851d1bf20fa434886851e3d07b676d8248839f46bc1df40a1856200040e780a1003a0e241c381ed138a265c18ec5131375) (q (ReplayFast.packedGroup 6 0x11c0038001006e0a3c07c867d11821a2c132810700ae07cc30d809b0002230430d80010e16154c34f81ad8f721df449e4057874e16b41d4805709960d240f04057800223043488056820f00dc000868b000e0a3c1498007000200dc24e82b304c9011e07c8037000e1a2c3438001051e099433e88c1035a07cc30d80470137149c4f14047800207cc08388c10c361aec2d6809b008d06b600088c1051e099435d81ad13c6157415684f31166132c0f084cb026a3d62156c8c10cfa12743098e00835b000413286bb0d2e0ab41d081ad11650ab646082650cfa127415681ed097622ca083c8c10cfa12743088a431c02110c2a9855d0a92278a023c1b7075e011c49e84cb020d0a4e0038001006e07cc13288c1051e127431f8293000e000401b849d04ca186c14780f90b5a0b0445993030bd610ac3de42c18c36169c7ff41ad8996116417381ad07610ace01b80011182001c159829393c6157414942b3806e000446086130b4e0ab47ff88b2855b23047a985530527107417d428f94d20dfc48340f98d1a03e2132c91b06fe2a1a0f9d115077d06de455837f13d103e601b8abe80c3477447c4037806e001c030868b01f21a347eb884110de02dc014867d0b5a10b442a86c7083a0fdc60890fa81f3018401b80070d1621bc000881510ee03e441d834d0d1a21bc42a8029016e10b443b85a700fe01ec33e85ad0bd6027420e887b19fa36645f8853d10b905c61fb91888237144442640618d1a00dc003806081f301f403d85ad074e0f141d192d101f221ea030c8550a2e218a01bc68700c20e9c01b41078f4e1dea01bc68b006e0004003868d02362dd45b38a59140e1a44083411b87f210f413280cb0d221bf2030c687000e00dc08d80610d1605c40db800107f2071c13a41b7838e19f42d68b7516ce2bb41dc83a1163e06dc20341718d0e018434581f3000e00840b842758cfa43ec0658a8682e30fe42888b9915ea2e745c7817123e907ce01b800716ea2d9c5b8809d0d1a2d22065c67d1bf21e641aa87710eaa33a2030c68703e6046c01b8001000e071c03080cb05262962065c007006e046c0f9806104ea1a340e3800107f214440658a0c84eb071c5b38a07020f169c083406180021a3414f86ff0bce09d41fc86ff0002018213acb75140e2bb45568b6d07720d342d481831dc6183416d89f1163d07ce01b8001000e09d41478685055a29644f481f307f2032a156c0370d0a001c00082ad000e0acc0f9c69703e50ace1fc83fe855b2d9c50383cb15d90a7e9438a58851f1a0c13ac001000e0a3c54689e9151e28f41dc868b04ea2a1a147c007038e00dc000868b051e0a4e1fc843c84eb184c13a428f96ea2d9c5b88a0715da0ee438042759fea467a132c691151d041e1108de4813b0e0c3bf877d0f761e4c04e406f820e01ba130c61303ef1e6c1f18fc283db1a443098fe6813b184c04e41719cea416a08dc0372445041e8ce80b8813b123c866408194f242b452c40458b5a0fdc3894037806e000404e8117008a2c9c7ac825d013e0ce4113829d02ce13c2022c037013a001c08b86870b5a1a3408383a7067207a40d4804504c20994040902502e2154c14986610c1a071c33e8e010845011619c85ad008a046c15241a9899231c433240458b5a011408dc06509e101162f383a70d0e071c19c84f102020112083c007006e0274083826504ba16b400081170d0e13c408d810d09de21d414f81f682e304ec58d40818b1a0202083c5ad09e201943458687020e13ba032c68d0d0e045c000806502ce09d42cf85a506de077c26481710b19041e2d6800103da0a74744833d084a031489681f6813b001c04e81070d0e0454593838b0d1a097411385ad075e0004345863f060a17ac2148da3054613c413a82c119d614045ca41078d0e001c01b809d0d1619f42d683af0bd613c408d810d091a041c27783f110ea0a3c14f81a90f561dac87d91890e9e1e445998bcb06c22f2214fc26103d224d456c8569018a0db4702428f800216b414f82a5042a019413a836f02e206a46fc417183d224d42b483c0820f0c7c2d6867d09de0fc443a8107035243ec59991f31795041e0f4893515b215a419b409d806e001c08386870b5a045c3458b2704ba13c408080010bd60b8c10a809d054a019413a84ef06de0fc40b881a9087105c698182910782018204ecb270002045c12e85ad0d1617ac17182150d1a0c7c6e78295013a0bac1a28c7701864984277858d060a0fc46d3908915a902762d685eb26060a442778ddd060a027463241078d0e001c01b868b09e2045c00085ad0bd607dc0f484ef205a24d40b881ed15b215a408382a704c2104a0fbc1a900ad05c600084ef126a07b42b4810706da0a3c2258170808b0004220829c806f1a1c01b81f709e21a2c15683950d1a043408d81170002001c1598141232e19f4022842f0f4a36d4319894307850ace19c83a700023064113825d053a09d4109836f05660b420fbc687006e13c434582ad072a1a34086811b022e001c2d6863f0bd60c141d383b51832089c12e81f705c2084a1cac68d081a0f22156c68d006e045c278868b000e0e541d380010cfa0ab41ca8427874e08a21cac3c90d1a19f41d38dd1085e0e546db83a0879304341e986a50ce10ab61ca83f705590e565918b2912a62b8c59285550729) (ReplayFast.packedGroup 6 0x1ac0e382151c1e13c4036804900a2332c022406d8b5a2f7c10a8ccf0c120b1c314806d00a60112036c40f08c5010e0038037008e00441d68003074a01ac2fa85ad003208542f681db068207cc65d8c4b1c9a010c6518247210a333c1028c4d1a9a0c6c05f8d63031a03d4679406b841a31aa001c01b0246011c0088037000e16b41d280f10756000c0658061015e01b400285ef00d604ca002c00512f501b613380f280c301840ce864909663d12030d253148a17bc49b40038036011c1ad810b075603c44cb83a5075a048c0088037000e16b4001806d00c2361c0b692b908be11640ad836f082a0af4818813b018a167c2d285ef169a03bc42581db1ad1018607d8159005e0af4038806125d610540b982c70c52088c2f78b4d0b3a32bc68a8cfb148a34cc3b1417397ae0674929846280c301844a4822323b20cfc0ce40718bda076c1a08d3319e624ac03889aa82b3143470c925d05860dbc05f80c3062a40c42c6819d0e2901b602381230036000c078835b02160eac1d280110c0a182410992b310ea12b4018850d07de088c03680af063618ac1b790311f0901b66cf82c70b3d000e023801b06b60eac4cb83ad0246004401b80070b5a3f341b48c6b0c0a00bc1338003058e17bc2fb806d169a3a2a036cccb22fe188a00dc68b0d1a011c1d6801b008e0eac0038037008e004409483a5000a086c03640f3a1ba09ac185819c800b277c4eb89d91356186c00240cb8bda076c1a081728037011c1d585ad0cfa001c01b80470022048c00d810102520e941ac80cb01e639ac0cd8159006e001c0238011074a0d640658e6b025216b433e810101e6086c13385ef18620a1c6918e1b24ae34041ec8d26833731ac0acc5ef026503ce0e3889d13be24ac4e589ab03ca2e1c4e880f322e226d2065c1290b5a066c0ed83410196086c4ef89d702b226aa036d1af0485006e0038037008e0d6c10a83a5002207cc167804706b600dc2d683ab00320e94008820b0036083403685ef18963a4c92b817c8417091402884f483e7071c0f94123808e0eac09141e1870a23aa094c1e112f5048e3468047000e048c10a8011074a1a2c0e3926f1bca1edc2d38bb5179a2e3c12c8b0682471a340238123000e265c00883a5038e00dc105826104361a2c0944261942e28342878a0682471a340914243870a24720f9cc2513ad048e0238011006e001c09181e103e6086c7e787b7070a248448a890704b223820f9c3a5008d07861c288aa833727741c2891e82e718fc1828d70825337942d3819a808f00dc003886b008d041e9758172819717b4691409d822e01d62889204808f1a1c06583af0196001c04e8a8f0d2219f4023807514b20fe48c483bf0d3211cc13a872d0cea04a49398409147901d60658047000e00dc03a809d151e19f42d683a7147a09ec1dc868d03d229a48948a70808f001c01b809d151e263c54680470d162a1a065c007006e02744c78a8f0d2207844f4821b020e045c0654107800e00dc04e898f13d2086c2d68243151e1a4403a867d12820c9416e8a4b04f60d0413040cb9f4a296204ec007006e032c0f08117240a2644348809d020e096a04ec1e100ea032c52f809c8197001c01b899103e6481434880ca83e707cc04e8075000e00dc89b89910d2219f42d683a704f61a340f4922f15a22e1c2ca409d800e00dc4c8809d2231032e1fc80ca813b0df401b80070d161a344eb809d245d07ce003803703e644dc4c8869104de001c01b81f313221a4417b427b89963d644a482cb0d1617ba137c2932409087607b865e80eb1a1c03a83a7043901561dc85570db6015210ec007006e261c10e899104de008403a426f947a0ee433e914514d108763438075075e01d41d38037130e001c4c886910cfa09bc18b91af0ed608743db82c104f509be003803704de2644348867d0ed61a6415680c684df261c89b8991043a0d544d58503077205d40bc826f13a109ee0e5922e84df19f48db854a80eb00dc13d800705021a1c4c789e90436264403a83a90d22086c192867d147a0ee43b483bf1f9e36ec3db826e85031a1c14083a9006e001c0f982b322f60c5a160c25913550ace01b89910d22001c01b81f323ca19f47e784350d320ab63db83530e5a0df41564281800e00dc0f991e505021a1c4c842818d2210d474e9095050107ce1be897a80eb1a444f48a790cfa25048d787ab1bca0efc3b086730b4e2a1c74a92730c4a110c1548e5300ea07ca149c109068509ee003829304f60acc1d38a3c8567001c1498a79006e47b4546867d11a50ab64d584111a1d0a4e13d83af04f60ab41d38037000e0acc01b8987000e0a0410e8292855b09ec1d382ac85671a5c2ca42ad86fa00dc00389ab09de0fc41b9868b13ad0a4e29189bc84f7001c13d8037131e27a410d8a8d064e16b4121867d235e3f3c1df87910ca218341a08bfb0fa21e6a13dc0070b5a00dc12191e504f50a06063920506fa0424495427b8682076c130c5f31a4507ce525905514e1078601b8112820f0ff406540478c260f543c98651050209ea01bc001006e06d402340f982f234e2022cdf91bca169c022409b818a03dc8768bd680c302c422984c50d81015e3488260808f015c3428007000200dc0238061006e00044608007000200dc34883f9019614ac45f4057806e0b3c023c68d0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c183863f01121a04609841d150d02260038075001e0c1c34881f680eb0e2c02440438006010c3438a828087010c001850b00ea447428e8b2d0d1612ec0f6809c808702240018075008602865a08d9c80871a2c0038035164e089c1c5825d000601d488e85eb0d0e0cc41518a83146a13c40b1836f04260adc168851d008502765148bbe81130ebc003407594ca2e22021cb8912d62c0c5c38ba2806b00d403a8563116612ec2b18007001e010c1d386870d7623041dc841a80eb00d486382ce808722ec1324035800612a2003c68d000e00d417c40378702261201ac007006a00dc08b8058806f00dc01a80070086028411580590093082458e4043806e001c8638058807b000c0ea40378006075400340358d1a0c4c003c68d000e00d401b809d246100de01a8112802b0c5c12d8ab7088a0df453840078d0e1a2c3468035006e00f4089923122c648fc00380150b4a132c12d80750992134426584b51786167c09d884b0b1a13c4277810107620fc42018f33056a05d446340339d26494c2c640158b4a12d433c81db068217c40214007806a00dc01e811313221a448b1923f000e005425a84cb04b600cc8678aa5240900ce0fc81f1099203142cd83b107820ad41f0804900660dbc0b084f0809305ec2784015807a00dc01a8113000e07e40f89231247e01240df825b002a494c92a8ead06de05842788074802b458c04281e3246226443328fad058e005418b920501960fd404484df1c3d0226084832514d22a1c20e8ca0802b199c33281f903e2167407281a90112005406284030b720c641098b1c8197272c4c789d7127a335c3bd404983f207c436080cb24a64954756885900920dba065c1f90d8207c433290ed00160344163836f1d5e012609b83b10b3a41c41d140078682076c33c85f1000e12d40214007a47e076c1a081f922c617c400381bf04b6021465140078092001c244922b0f1502e6073922a8123272c4ef89b513a206f44ec4071a47a45ac2df802d1ba5012604880490b7900f601a80030c9900d634686870d1600d405c8071006e433c04582cf007a032c94390cf0196022c06a8a0d173a2c8c4ae869107ea021408487ab22de3d343ac844302ea153c18640d5a19e1444065c08b0bd20cd40038a07169205fc4ac8b75163e092c5f486990dde032c64683dd05ba085479c40cb92b2078c0fd81a1196205d42ae854b169d00f62f488cf0dc227c479c82c70c52116401e840e81731a2c038829f0d0e01c41388147017200645ce40bf9f1a4acc2a440b98032296a038c035006e01c42f489ef03022c741478687017e022c2f4862d13de060458e88b3036e19dc04288c10d221a0406540718d1601c44f48a8d065229a401a8a8701aa431c5258117097625046d980850f221e4c38687490efa0b6423b80b90552110c30483be81ab01c453480bf8a3e22fa038c68b0d0e01c204fc60f0b561662038c035013e431c08b80710d0202fc5ea89751446114459d8329097602148f98bed25aa2fa205fc6810d22035405f80191731035650e8bcb16660ca48f940bf8d021a4405f80710d021a443cd877f0e9a1a64377801914422cdc042841d127a2f3c6248cb3052e307c14c829b192632841aa83dd0349027e460849d0032099201ac68d006a000c0614035806a000c5408117224d00d60018035171236740018a81224e25ac50c911d006e1a1c04f8bc7165a1a4404280cb8d321bbc06585430349032e0f183d9236e167a01ac003006a030e6ce8b88806b1a2c0018a81224e2f1450c832906fe25ac5c4911d177e17ac20e8035165a01c40428bef23e500d6139835d022a2c9c214825d1ade351c17182951ce6083c6308cb31ab21be401a40bf92da25c44ba89530c260352057ce4d0e2e28fc15340719c9a06fc08340378d1a019c01b406b88b24ae201fc387131100de343868d007e00dc5dd868b00d601c44c34099903e17ea038ca7900062ecc35c8b3f0bd227bc5de86910d02102c0c083d300623af4892817515fe01b62b287a480d700fc5c0803717762ed420e89870b0605040018bb3011617a40038b3f0bd2259c50b840b0c5a02645948085196101162d58a00807f00fc0224061835a250a01fc37d007d01163469176807f00fc022922280a32e745c78af524522e52023cb6f243901163468045006e145c55f8117173217a44f7840b030200c41e9813718be3af2022c0030a2e4522021cc09180e3dc201bc2fd006e29e43438bbd00321a2c5da403f8d1a47ea01bc52f0d0e1a2c25f80370d022a3c5438a150ab6295201bc4bf006e287401f8bcc806f00dc34683c2807f0ca485f4037897e07b200dcd21050a09dc6228d2f007e3f3465082d31a9500663408056800f478c2dd4005869a0ee40c140038b5a001c01b80470006009c00b904d074a20ec008887b01ae0eac1dc81fd0ff9000e346868b008e0eac001804706b2000c02383ad002200dc00385ad0036032c002819d1ce60062002c5ad006e000c023801102460e9400d80070196010c03080af000a3c0c2f78ef1189500662d68037008e0044091800300320e9400d80070196018406181c7075a2f7c10a867d09e2011495c846519960fc432240458b5a032c10a80450996407a021c20d01e5006e02380030036048c01b80070b5a010c028862b24c20672028c011074a) (ReplayFast.packedGroup 6 0x1cc56483a500222b7c3258001068227cc1948143079a300489486891589022653b890f157a1a240ab406f801e01ba022c691008901f633a825680db2a841d68a390d022b7c0a191b7075a28e434086970a9605d40364073802201cc56f8057074a2a82039c0010c960b341a083ad1296268c1938011074a0f340a1807315561adc0428c9e80e72a841668adf0c96116403c807c80af2b6c15586110d22015c555807301122af433f813f0bf9022656d8611055602445698057218e2aaa039c61105560244569808900ae2aac202807315790246033815480e7163c15586110d2220a433f85fd0ed61a645008fe30f6e1cb433a851106420cac34f8073073102261558611159612fc32786110f221e3c39287831b6a4b7434f86750aa6155c1cc9151159101f603e8aab1eb62acc03e8aab1eb62af42df83f10cfe1a443d587590a222b147b58ac909c214ac276810101120d6c51c40898cfe1a4434c872d0f361ad42c7838f0d3620b4414834d0212050c1948db3233e49b420f84b7098218640dc407d8d22015c56d807d157a0fd4082874d06c501f61c782cd00fa28e434090c715560224092894a81131a4425d9107200d01f6325869b0d2200047ad81db06822aac1e68143180247ca03cc60906d63e9a02bc611055601e41558443088a2b242a4854f00ae05d43db87250f06054c1cc40799eaa1e0c3c888d880eb2fd40df8be080e30eac4f9406f875629da033c221043628e400089a280cb132c158866480b3088477f40578aa61a7a022c68315bd00fe110834d05563e8c3b687770e461c4416b8392807b045c1d68a5c806f173c7d64023969647e200dc6d3004500164c989ac80071a34002801b00020e9400880d71fe60eac012800301b50096934807d0fee21ec41d87fd007a0ee4103400780fe01f43fb827f10e5000e00d8001000a000c0038025075649a400880d7074a265c08e84f70b7200dc1c381d6806f01e403e887b10761ff41dc8d2a804b1fc41c3886680371a3434580050006006c01a8025060217a47f9803f006e0f1402c8043816e00a4216807d10de215401e8cd8806f001401a80b70006006c2f48ff3016a192402c8036807f00140038035004a000c00d83010bd23fcc05b80b5022e0ec41e28649039e00de05b8029085a01fc03e887310de084442a40258d16001c0128037000a016408d8854806f0014001801b1fe63f6c60d8117006e0f140e7887710e621bc42a885d10821f9c04f883a806f001405b80b30b1a0d1a012c005004a00d43458036807b32fc4394037800a211400280030036306c3438005016e02a426a8003003617a47f980b50c92197a01ac2ff10d500963458025000a3fcc2188034804b1a2c00280251fe6306c3438036806b00d44374037800a3f6c41f8067006b21cc42a887700de218a012c0050006006e406838110cd001e003868b0002001405b80b5016602a4012901b02fa004406b4007836a0016346868b000a0eb4003401593ae27642d58090800f00540028359000d00664de89df1356275c47e89d8800f00540028007075600649758011074a01a40e381010002006c01a81190b7a17c42df8071007a48f468d83f105924bb4197895902fe2ab41258c9a806b48842df401b87564bac03483a5002200044cb81290b7e478c59581e1070a0c94490890712362224470841d0772021400d9257194d00660028007074a005400883ab00023d6c26d81190216232c2df84010be2056c59f84cb1eb2074c17981610946099c1b74015800a001c1d5835b015a00d400a822f00920e94008800101b628fc0248215038e47f401b867f007e14444ae8019141900fe2888b22802b0d6c11f83ab0002005461e85f1026e232a01bc03716e900f696a842b1f5a044201bc1c712b22c7c9168a0704960c9416e8be524ae2f8201ac4f1059d006619282dc802b25247ac918d01c1001e00380050002000c00a83870006001c0614015938a0c744ea4007800a06540008003051227541c28918800b001c1d7868b0d1a001400a80430a22011200ac003007e00d40028019000e431c032868700ae0e9c00a85a50b3e132432b8bc30daa0774425858d2012062a00ac065007a03a40f880e51322431c022841d00ea00dc00a83d109463d2c18d8efd0c0a368430d831680eb07c498681f909de4bbc60588a72022098a00ac991008a00dc2ae80750352132432c82e905c21674302801d09560c5c00a861b1b3501d619d858d1ada0f5c6c040658be2015e5bc88d0808b260c918403f800e008401f40439302481201bc037250900fe002898700ce4a2201ec231248100d60028112803300fc3264005800e00840038005060200f4002800706021a1c00280030952001c00c8b891506028419c8003006a0974113829d09e201947018f58806b045c1d38b2712d6437c58181e90f3a2e8a00cc007000a0c040018b890006145c5d94005800e010c1198005003a3d6c02c4005806a001c021801917322a3412f800f179601d45e785ab00924a5c1548687056e2f5418280051621006602280190d0e47e200cc0070086003c02b8a6900322e3a02bc00700860114867800f00ae040a022c035000e010c007807500924a5c1548687008a0274044868114d101165e68a8f17a60c143408044813b001c021800f046600d42df91e300ea)) (q (ReplayFast.packedGroup 6 0x493c7f9805700f20134813885b00161812026c00d24b201e4383804d00b101e602b800d1fe6166c038c665058e011202bc057001a167c2d2865700f2077c0384079801a496402b85a50cae180c026807900b101c692786050e62214a02bc00d24b2013440d8058801b003403380570b7a16ec05480dd0fa6181417a839d0a96000c35540678bd202d2031cf3901690036006800107560a2a006c0010b7a08ec02b80a9001a44349309253148a118c0d5865f074a06ea02bce950c0619642de8de30cb618a402685bb1d6a1e2a026cff300ae019c038804d0c06018c31486590cb63a6447b8c7b00890136038926100ce3fcc026927d031215e41d380a111ee0a32026c07100ce015c02684c90e7618a49729252809b118c81c916d221a01342df407180ce015c9278071013603dc527846281ef3fcc93e8189073e20d2053c5670b4101c692c800300ce015c7f986090c06018c15f809b01ee01c432b85bb1d322df42b98ebb027a3762038c05700e1026e02b84d100e3455405a40678d0a022c0e58057874a019c11d921500021a3434283cd0152015c76986d90b49015e34283a500ce08ec3468057242a094c1e680a90b7213bc1e68ce5033d019e2df85bd074a0eb4033865704fa35ac2ea4067874a16f47f9928100020eac2d281d30516026c0fc804480af497c92c4055814e199a027c06715a500e61d280b480570b1453690bc801303fc00188d71472268c0088adf0d2201c456983ab13e60e9466883cd15420c940048adb00ae0aac56e802b1f8a36ec8c980e2805730049328bfc8013000c4d183ab13e60c941d28011079a33441d6802b009e19fc6008abd0682341c6828251001100ae0018aa1129600441e68cd1134600ac11785bd06b6093408e923d00722b240c9817919e209dc677404f8006268c1d589f3064a0e94008882f00aa16fc081804f06b5040e2df835b0216056c43a8d2d044a0dac161405580222b7c1d28aa1075a252c66889f30d2220bc10a823f06b20b745558d070a1a00e455e8ac900aa05e45658e87158a04e497c875c80e3000c51c80ff00e2000c033801115be1a4446b8103157a04744d941038006019c0088adf0d223e9207fc14b0089035601c8ac8808b035402240fd8e0e02f207dc377077d035e0018310804b00440008ff301ae009207ac58b0b05010602081671cca0004090408194a20202079c7ad04d103c633e87a481b3000c8a1800101b103a6001914301cf144405640e38006255c071800113ad03961de863881c7000c08f40e180061d1a06dc6812275025604a882e81ab000403640cd8ba20c6463c40cb8006450a060c94b02122af205cc00305763f52058c003146102b600183e914d20dc4562409586be1c0a03fc0030799013632c82df0c09002603f8095221a002423484630162030410e4009812a199c88680a900f202b483d85bd00121a2c719804d0c4a499a026c465095a3222004cf6d0b7a02b4054807920f6443404a807f009a00248a68821006208e42dd80bd041e02e40c8878a8187000c4be40098b7a3f2c05680a900f241ec04a807f0cbe3a5c25686490b763a8c6f18e971f52013406184f925b6061c07e80c501d60dbc0b48c2100123152061c2e9045e31fa05ac00314ed02b62a585470b7a025474b865f05d2111c03f8079015216ec1f580ad05d200041ac8821067e03fc2848b76815b0ba403c808b013d02a604a807f0cce197c74b84ad0b7640e4050854b05961692050c54703de168204fc3a30761025600185bd012a08ac1178a76812b02742dd84a12072326404a88610a95027652b85ba812b01fc04a809d1fee212a04ec4a10b7640e464c84f107d616f403c808b012a22f42a3926b0cc21cac1d183590395025625085bb207215b48d4407980f21c1c31384ab012a16ec32f86612072160445e407980f20fac2dd80958bd20246001808f802229da03cc465232a12b43564073875a0eac859406d8006122a035c9d913ae2adc337405980061a3a025c0030291011e0fa83ad008b000c52e403d80060aea01cc709007a00e456e804508b241543048047005601aa01ec045007a2b2c1d38021158a143c20b8abc808b00e456e880708b200e456e8e9515ae022c56985a715be0ea45508197075a28e41a6809513e6019c0228abd0a92440c2a9814323b501161d48aa1069a116401c8add1d2a2b5c0458ad30b4e1a5c0338ff909d2156201ec45900722b7474a8ad71ed60b9c96c804b158a0eb44f983f1007a0ea451c8abd1542201c26f808b15a601642d38cd30ed900e602280390c96024403640458c9600e4048894b07522a8434b807307e22b4c33e8459060643ec56b40398c9611640668045007216fc04783a900f10116066804500db252c1d4806c808b10140228ab281232b7404880cd15bd024656980450d221a6c3e7807307e2416c56b8689087d01ce7ae8f5303b2154c0ba8459105e3e1c70a900d096a038c06286cd15ae285456f80110c7a28e430382a9057e3cdc550404580e6116474a804515b901ce0cb8811009601be0d782908097116426582e725b21214025918d1eb10116022807300de2b4c33e868315be0e9c0a1869915421cb40488a39095e3b8c0bc82a900a62b22048c3ab00e727cc194804500e62b4c33e80671b760aa4044c1c90c0901ce03789f30112) (ReplayFast.packedGroup 6 0x12c3fa4067800620b2030c00101ad01760088034808302c40208a8080b308cc05a405583f22512028c3bd0d41013e00189a106f22772026c0030c3d012e1be804c808f000c3e4404380062592020c003224500f600188908077000c0f54039877201f201bc6b50e9a0fb201ac003029900ce34087aa805b035c1a88001009a277200cc683003100ae01d895c803308040138019034e4ab200cc0271332009c008856b25b601045f8844d0a924ab42ce902710fe0f1c356801901fa053c0688a5707c21b4439e908d216205aa013c685002213c4074401981d615ac356830f0a9212b43d492ac802f0a0c0018aa0801b0174546400b809e27ca003c4e303890016002800d0402009c2f18059000e003401385e30bd2001400580a71e4203ec346826c800f003400280070ace167a003c0270032178c2f48033000e05fc33f80b50016006401385e301c60e9420e8050800f009c003802b0032002c00685e301c600b405f85e9006a0eac1d2809723fa00dc01c8017186900e65119225010a326c19292651941005e2d591970c36005c2e38aad17361dea01bcb35163e2cec47e8ae2806b019c01340338032009c2f180e30bd200cc20e8c81006a06541c28906806b0df45344033804e17a401980350756264201ac00b0032009c0198007167617a44ef800d0056178c071802d017e025c5118085192e093c06e40338016001c00680190056009c2f180e3005a02fc2f48033166a276401a8097143e021464b824f00f100d6015800d000e002c2134033804e178c00c80e30b56186c2e3877f0f761dec3c189db001900b64b7897512ba24f43bd87832316110c12a8060804f009c00685490ad6003401385490ad215b47ed8f210056000c019802d257216f41d283a71c5e23dc8aa8661109618bc3474033801a009c2a485690ada153c7ed802b0066000418088f722aa198442583190f6627bc2dd88fb006100ce002800d004e3c842a480030066134401a80ab008900d67788c9c806700142d24027a21a009a015c08b001a0eb40058007075e00140d5856b09921fe2013c007000a002c8ca871d0b4100964ef8003046d005e30d8098801b0034002859e801b00342f4800b000e119c00b8025004e0c042bb812b015e00ac8aa809b109500ae00680070016119c00b8025004e0c042f480af0aea15dc04d88f6804f15dc2f4812b0d06001400583a9075e1694425803d00850096045800d0bd227bc00583010056005c00080050b4a3aac0ec81df013d005e346800d002e4554003856f09a217a433080250ae60314317860d001615c44f780010aa6009c07180450092433c01991c3014100ce8678e00804f002c15d4025800e15c4045800b001a0c0400b9155212617a4233809a802f00342f4800b000e15c404583010ade15cc23388f70e2e026a006c00d0032009400b8553000a01b405a8011006600d4013866703ba2f0a01ac0b50022000c84e80070016178c01a4027a3b23aac4154025800e002c34485710aa6006401b80b4802f00340058007007215c400b8939004e01ec344802504820074437887b108221cc40a868100a900961d2803d004900e605b80b30122163201bc351006b01ac0044019801600f200ac3bf0c362a3a003cf59000b01a400a85b9000a0bbc6654005802a17a403486d90bc6002c00284c909a2197432b800300da29dc047826d057607c411d83a5000e49441e68d3a800b00542f48091002a17a405a8019002a178c332800b08420e9425185e900d2033436c85b9006a10cc05d8003000900d601b85050b3900662ce80150bd2024400c80150bd201a436c82e924a63a4c045858d216600d41d883590a1205ba01ac659074a040a00cc019002a17a403486d905d215ac04590b300720ec41ac82490a9d006600a85e900d2002c36c814505d2494c232926313ca00b41ac83ad074a01cc2b0804a802b01a400580150b360b2c33382e9003249a200ac00b1292167404e80f7002a0254076804700d20bbc005809b04660eac01a409b807a1ff43f3887310820f3c42e40958b3a002c00a80690992409c33082e9109e495400cc00101710056001804503e207d400589490b3a03dc2648069057600543568661186e378c174809524d2026c1178359074a012400c802d1c2242ec0b54019857608bc024835102921a2402680188137027c797818e812b00047ea88f6802b01140fa800b1292167407b82bb03e202a48138069002a000404a8fd511710256034800b204e2524054859d01ee01140fa81f1002a27bc000865b05764aa41528165012a002c15d80e303e2252443c8049219e028404d837115b62b241bb8aaa802b22c432d860d05763bc40798c4b134627643fb8ab7117221e466a80152212058401084f1013e0e9400c406980c60004022806900220e941a88009229e002c0ca8375003101ae1ba806b13bd02662d580990b8d040e97280b481f7295c2df40f7813a152204dc09b151d03760018ade8143292c54780fb14e1026e00191c280f3000c56d40718006185202ac61b0b560ddc7e18a0107660ee415483a315f5002e7f9800b099601e4038809b00f203ac00584cb25023fcc70d80010bd24b9409a821d00aa0ec40e881cd0c020e8a04dc00b18da0b8424b40799eb2002a02bc301016901361ba8008801b0eac05a400b801a))) (q (q (ReplayFast.packedGroup 6 0x5fa0c9c0e902d603b41c7869722761a6439987b70dde1cb40c98103000604cc6d887370552490c0b041938d2e0e3c01a81e70032063406b813b202e0ca4051839119c1029601780a5010105ae1d381350d2e003c0cd86990e5a00d40c9819d016205aa0cec3a7026a03a40bc818e8337003c1d381350d2e03a401781790d321cb40c74193874e04d434b86990e5a05d40c7c69d02fd00ee2a7803a830b154401d418388b200ea0c0c45f007505f62b6803a80b7061401d40298cfa016a00ec0290039051603c814480af19fc293401f9fe60a8200ac1e71015003e1d38103001e447409a8015006a0ee46fe855b032500560c98135001e44740818691002a1e94391876b0f6e00e41dc91290076007c06b82e70276040c348800f223a1e6c3b990130081005600f80d700ae183400a80e30a8202d202bc00f223a040c1d38135006f0ee4952401f8206192c00f809f001e1a4488e8056803f040c348800f223a1e6c0be8041003e00dc09d8181074e04d4979868b0265007e0818691001e44743b587b7003d05f6081800f223a00ec0be91290325015e3b583a700ad0606325860d20aa027a00fc0e302fa4332007c3a7026a040c348801f219e060400280d70ed60ee43db90cd01c6003c05a401f803e06060c78034803f01a40818181026a0ee400f813b000a035c0a684bb0452011402481c10c1a0b920c0c1350076067408140578f6e060200fc103003e034402b80d70d22060c867876b0f6e46840bf4183829a01be9808b270089007e00f8005033d007e1d78103003e00d40c18517007604fc344806e803f0ebc0a683a7026a08f40748103003e066c01d419fa18e42d20cec3af01d2066e1dc879d0327008409f401f88b201bc24a86cd003d06467a9803a831f00840b5418d831a447486390ce831b035c09a8697031700d43b58791151506260688135020621c40bf4187a53e038a0c1c17f075e03a41d385dd0269060609a805102ff000c099417d87720e9c09a40b98032373c00880e900d6079c38b80b909b2323a0bdc68100d62faa0b9c35101950196074805386e20132018c0d101c600142658407008224dc306865906ce01943bd401f80a6007c018417180f203da0b7c3710279027634180e280331a1400c809c82db294c0a6416b8a2e04fa097c0d501d903861a6834b020d037e03c80e0814b15ec01d40198032029406f816b0193004409d83710d0e04f2052c6270152032400c80a48193189c00284cb13e204bc301928108a603242bb920b03a21ab20b5c16d02d603420b6c00502e201020b5c0a908da006431380a5814a180a06fc9491eb223141b281b101bd05a6348804682cf148c065416580f2048a094c079016d034600180d10251034e3db8e2081a301e41b880d100020efa009c01301a5035600980d4804b004c01240bb802602ea053c013014d028600980a080d7004c035408f8026023a005c0130015005e00980168057004c015400d80260032016c0130059005600980148013004c00440c180260302071c01301c5058e00991fc82c3004c157415d8026244a0adc013038d056600981da82af004c1824155802633420a9c013244d0546009917c829b004c40a414b8026203a0a4c0131051051e0098876828b004c1c6414380262e620a0c013158904fe0098a68827b004c555413b8026292a09cc013164504de0098b28826b004c51e4133802628e2095c01314b104a60098ada824b004c55e41238026277a090c0131445047e0098aca8237004c59d411980262e72089c013177904460098ade821f004c571410b80262c42083c01315410416009883a8207004c54740fd802627ca07dc01315b903de00989aa81e7004c4e540ed802627a2075c01312f503a6009894081c3004c4c740dd8026268a068c01313b10336009894a816f004c4de409f80262a3c06680d68117027c04540138006004a046cfd709960dec05b40538572014a00fc45901a2007c046838881b3152401d40618a9600ea027c061009d034e02281f50752045c069800319a20d4402380cb0b3e154c8dc40d580064392069c351008a045c0658fd101cd030e34087a48163423c01d404181c20004020403d8cfa1e62012c001004900be00c803a805300bc0148048803b034c93a4013857600f40098ff301860074058822b00920112061c013218e02c201ec0c3016200040ca803c8027004c058c52901b1004e0588069002502c6058800101c103462b681870a95033630883be812b1b0c04a403b8076034400080cc81a3000c00080791335033603c89d0817f2c9c4f3805502ba053c96580c481772c545888611161902e607581fe80970c8c025407d80fa00d205bc5a5058e101a059c62d1eb610142f8810f047102be00880e6815302a428880968157004406b40a98d0a004405640a781aa2b6a052c0a509dd0286008800113be086c5e3409f8d0a001404ec011013700d404cc5170159025e00880ca809741cc02586ae812b012c364409180961b3a039c4bd0ca61e6c039860d0e1e08543e5408f9596145c562407d897e1bc203dc611254901e61ba837d04e60e1c0044073897a16fc1f8878902a23f9a036c67f0d3101ae5258941010a27a2025c00300d6012c1c08387100200043f6406b86f2012a034c1170089019e33e86988097019c1b888130002) (ReplayFast.packedGroup 6 0x174019806b002a001e020802f0d2e0044097868301c6013c1a686850442001c056404f80320044027406b802200cc88e804100ba00bc00a8697075e05ac1a686830042038c38c80ac806701740088033016a3fcc008804500061a1409780a9009207044f383e71c0a053a019c011008a0b3401980cb0d0a039a019c015071e00440594015802200cc0178035015601cc098801102520ea4035879b0e1e1eac3768015019203540298085025901ae09883a902520044340806b01d100ce0198011014601f407440a3806601f4008805280fb0ea4098407587b60112019c0030065005600c801101ae005409d406b8b1e065c00c80110d0203b406b806b00fa0ca40f380b900e900ce0088129032e04c40418073003200cc07680d7027604fc035832909c6028c0a280ef0e2e424c60140ef803200445f0817b01de3c5c0af84d68147004400c80d70652065c01380a30aa60aa40938dc708860532019c12900e600643408371027a03f40a880fb065200cc051874f05523cfc2218445029b1824068413180220492096c329208243fa039c011024a1a5401783a902520064008807301da035c035803500fa0ca40d2407387520044029812901aa02ac064807300820884042866d065204b2039c69301a21a5401783a902520064008807281570064055412b8006041a094c011074e049609a811f8006188208ec67d254903e602386ef1509020e1d48082818f04ac050c0010251020e06f8003010602841b88005008200641a880630dba04440058691018d0286031800315660dc406f40838142020c06f40a18006037c06a868501be0d44023806301be0d44340869107ca1c6c1b886dd014203e41a180408143029405040f9824a0d4436e86810d221e6c35a83e50eaa1c6c0c4821522be10ec6d940df874a018c09590cf004e037c2b885230069037e03190cf004e154c09580dd82061a445cd87b70335018e05f806300063d3c022811700421a140b480410cfa37e400583710161018e278804509de100c086811d00c6000c06e816d0471037608e80b480c70374022811d00c5037686380dd008a047403884bb01ad037602280030d0a1a2408e80e3008e035c0f6841b0d02047a059c117076102c6081811f236e009a052c0fd04320372050c35700f20d2c06e409180220284090408386a2035a027c04f02761a0c27980e2809f0e3c02780a90106034407680d7129a0272041c0ed031a0534041404f8cfa0e3c07686970206013c1dc86990ed61cb43db8003031e00e409980f9069e14e40c9400d815203b41c7814d0d0a04fc00681310d0602cc1d8400d81ae034404880e3083a00340d985ab0f09024648780de80cf003c076810301221e6c3b987a50e4636d42368067000a02940208027075204d405880390b6102c609a80d102a632dc4988397088605da052c02707720ea409a4081a19e1e943918db5014a03448d08103005e016c058808080b705d402d869d0269029686787a50e460ea409a8db1055236d4052810324861cda052c12b219e02943d28723005e00d41d481350d3a05d40c2844307ea1e2200ac0e9004e154c00a40738d6e1a0400180d7006a014c1b880d503ce01cc0a8832917ba28dc5f14171800205c20c4d29f0736038a07fc0ff0281047e1dd813280bf12b402f407381fa03ec039811e812f138404b407380e604f20c1c4df09d905fe03c81230002011a0bbc1750309054607e8085027903e66fe8102819b033407c810682970fe4020414581ae12ec09d40ff94ea046205fc195008902f60a881130aaa0462033c13b000a0fdc020404f813e0622013c16b01da013c03380d701221a6439a80270316405a013c04f0122062c01340918d221a540178102804f0ecc03380d702d603b4194802700d603a434c909b0dde0aa40d0817507220e8c09a406780ce00640b581030d22013c0028041004e01ac09d81e307ee442c8024067809e0014020816b01da009c09d80e90032040c34880670f361d34377926f0f6e01ac0d08175000604cc83783f7230e110c29d8184804f013c01380d700323d1c002810303c60104348926f0e661edc001813307761cdc1ef860d063e3a12013c04f02d603b4013802f0d2a02448ad86528123192c0a6868301c602a40068083817e0112013c16b01da0ca4325802702ea03a40a581030d221a643d287351b6a02f40bb817f013e185c30c92430552426c0cc8083202e02441dd80ff0e4205120bfc73702fd02f608186910f4a36d432580ed033e06140c183bf088606247bd85fd07660aa41d14027809e02f4013802f02061a443d28db502fe064e08187370307183404f81830c05062e0f1859e804f05ac076804f017a035c34a802703c60ca464585a2804f03a40b58fd30e661a540768c1d202e040400181330776009c08140bd9292013e0748035032604d40ce81a703561e9487b875b020201e40c5804f0032040c05e8fdd09e204aa05ec0d9030602f20c5c19d02d6069c0d5818b01d906ae34a869303220efa0d3c0e9006a05ac076813b19c21bac37786b50d321a44081801919da035a0cec03502d603b40ba819d0d221a543498103077e006406b8329033e04ec03584bd034b02e4602909317c5067e0c18184833b05d4030816b01da00d40ce818b01ad06763b587b70032040c2ab819ba0de)) (q (ReplayFast.packedGroup 6 0x7c015800700262c1400d402b803200aa018c517011e41bc089402b800e00ac017c063013500ae012800700c600ac1d3802f00660d4401880d91be6006a019c02b001a00640074031801a009401583a702b60104078872300060dc40aa80cc805f003401583a700fe009401583a7000e018c0188ee7005e006c011800d0002025c2f98d828037006c0924031822a001a017c02b0996011402a85a51292074c01784cb008a074c02a802b011a3f5c011800d03523a14062862f006100be7eb833305da09e2015c019008204bc012800d0006011c00f82210d220b5400340279c42154c2ae80608047008c012c069000d008e020800d0032011c34880070832006c09283a7025e000c17b801f801a010433e80b08037001c031800d003202b40238003071e055400d80230f3a014a00dc003001a0e3c1e68155000e018c00c80ad003e154c0308f250035007e001800d02aa006402380d3001a0064023869124de010200cc0bf000d00460068121008208840488102801b0104341800d003e001c03180e30022006433e802d015a0ebc0b5834d083a01e400186970b4e19f401e837306e21e6c6f28dc10efa0fcc1fd81490d6a085c272804b0b95007e00f8130801b007c006811f003e003434180e3008200441e5812e801b005400c8011001a04d200fc0450082009400a80070d06038c27884ef25c204341f8801f104a1a9c34a8190804b01040038a4901a1008e2718103026a03a4099855d0469008603180d925c603d200bc00700c61a4428b802b2009002e00380630272145c09b400982ae1a82003c021005a001c004868106a20094017800b00460e9c0ad869906e21c7c03b80168047002c0178025000e00243408351004617d4001837100a6011c09780c10d220f9419482dd0e3636ec09e80170552029c041924300ae02b2005c02f004a002410a8033004e0854340835102b61dac3c8800306e2011c05a812f0312002a019c0090d0200bc1d3815b0ed61edc34c872d00460d440218371000602d40aa81071dc6433415480e324864a7c019402f804a001c0048681004617d400a800306e2030405386950f321d5494883f1005e08542df814a805f001c0048681004617d4001801506e2029c34a87990e36030400b83a700120094013c3510106039a012c1730013031c0128011000219fc011802702b61a6439680790012048c07b92f3040636c2013c3a5004b19fc00380270aa6037433f800702d6008400a800d026a037c01f40238046004406580230d0a02bc011c021005e008c01c80d10cfe00dc3088025013d00de01b8025020500de8c787b70e6e00dc095403981a2010c308803880870d440234039812e19fc9524033823a0102011c033005e034401c867f074e463c3db808300461cdc1d380830a22000c0a0403980020344308804680670344019861102c900ce010802f0cfe03441d3918f0f220564328402f8142032a003c003000d0036008804f001a0102003c3a9000e0d44065802f000e03840198155075e0dc4088868101fa207406886970d0201b4952872d0c1a1efc7714033800e008418480070d0200bc34b879b0e1e1e943c08033075e0dc407e82ab1b56085416681b30016061c0524033800e1a0434b879b0e1e1e94391876b0f220054236819701a20dc40a4803305523cdc77181c3076e00e41d780fd0652087c84d8db3234e033c0438493012900e66d583af01f900ce34b8681075e022407e402f8c42001e00383a902e204d2003c3ad075e04cc01090cf0d2e1e943918db105521dac3db838f01da0584017800702fe490c0284007802a0034003402f871e008401a802f008e063400a402f81ae433c34b869b01ca064c040813a8043006401990cf005e008408180350d221dac3d287b70e4600e41d48135000604cc072906f00b6017201cc103219e009c2a9819a8043000c0108033219e010c34b86990e3e01341b886dd0505008601990cf00861a5c3d28723213e1dcc06d87b7004201ac00c8047025e00e4045404d804200cc10a80b506e23ce40054043804200bc019811f0106032c021850f0159008603e802f0042010a017c033019600cc8678019005e040c02681350772019c09d84cb0032040c09a83b91bfa154c03a802680cf006408191b700cd013600c800f010600fe288813e8073088401f85b500720342017c0330032011c017869700d600cc86783b90026030c3d587230eb212bc0ba8077252246dc030402f8066006402380130d2201ac01990cf0f560dc43ac8003009a041c01783a70106050204bc00302a9022e045804080d701f40358523012d01ae035807c81331a440ad80830231025e019803480fb00cc06540218066143c01080ac80ef0424029406b800a052a02ec55300c100ce0008351003201e400480b702460eec33f8691075603ac036872d254a183401980f70106058a019d06525be1efc068402f8212060a00ac011002a00bc0318098805f00440b380158032004406b806b006601740088071075e034404e802f088a004400a86970c1e400c3c3909f0f3603a4335807680e70cb4973406b8066004401a8011025e01cc068802f002a0aac008909f0f0e01ac6de807080e700bc00a838f0022034409d8161088a3d7c0bc80e9008a00bc00881f5022e433c04b928b1b8d01ae307809c8067) (q (ReplayFast.packedGroup 4 0x1a443d287230ed61edc3c88001000a001c03183b900b212bc0048175253e009c09c814300e603ca008c00300161a6c0078681074e000400680051fe604140a380d1077201ea006c00307560042005c0010006001c005800d183601ba006c0150235002e236801502fd000e00c8001002200140058003097600b2001c00300e1002e0018071001a00cc005400d804a0192005c12f00020044002800b065200b2005c00d000600040088005000e0094362800b17d62f844bf8df480171a44000900505ba0fc40054011805e001a006c003002a011a005c2150b7d000e00390c70003001c0318013001a000405e8695008219f400187a501fe36d40184001802600ac0208001074e0ea41d2807107ee002c6fc8011006a01041fb802b0cfa12e400b400b8026003434880990a2e044a000c001003202d2000c00d0002056c01580410016006c00f80e3074201c200fc023001a001c031868b1d2a179c0aa83cd1be6360a005c01300560034020867d000e05743d5800b0e9e0fdc8c4847501a2110c010401b80560104068918907ee01c2009c013074e0ea400d800300560034020867d000e007c0b79167005213c42778101127603e401d8175034600ce042812e80530104015816f07ee00a43b8837120a203f200dc3a500270064003800300d2) (ReplayFast.packedGroup 2 0xc1d58003075e002c0038001000600240068011000a00740228049045a070415c860900be06042788347012605f417888bd24c2215c2d2400b800e0004001801100dd00260008007218e0034000800300161a6c0078681074e0014348876b0f220024085810f01763fea004c00b0d36000c006800f0d02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32006 : (runProg 6 (evenMask 217) (s32006,get4 s32006 0) p32006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h64 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32006 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4255,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),Z5270,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1744,Z6497,Z1744,Z1744⟩,Z2761⟩,⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R u28 Z981 28),(R Z5406 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1963,(R Z6899 u52 52),Z1963,Z1963⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z440,Z4871,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5571,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2198 44),(R Z7409 u52 52),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3505⟩,⟨⟨Z629,Z5078,Z629,Z629⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5800 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2443,Z7779,Z2443,Z2443⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4338,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5310 u124 124),Z882,Z882⟩,⟨Z1802,Z6731,Z1802,Z1802⟩,Z2850⟩,⟨⟨(R u7 Z312 7),Z4769,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1019,(R Z5429 u124 124),Z1019,Z1019⟩,⟨(R u71 Z2007 71),Z6985,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z487,(R Z4903 u124 124),Z487,Z487⟩,⟨Z1186,Z5716,Z1186,Z1186⟩,⟨(R u44 Z2252 44),Z7515,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3586⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5099,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,(R Z5821 u124 124),Z1487,Z1487⟩,⟨(R (R Z2504 u110 110) u128 128),Z7831,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4548 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z911,Z5364,Z911,Z911⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6818,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2873⟩,⟨⟨(R u71 Z331 71),Z4798,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5474,Z1067,Z1067⟩,⟨(R u36 Z2049 36),(R Z7143 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3372⟩,⟨⟨Z540,(R Z4950 u124 124),Z540,Z540⟩,⟨(R Z1230 u96 96),Z5755,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2318 u46 46),Z7605,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3651⟩,⟨⟨(R u7 Z716 7),Z5157,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5858 u124 124),Z1590,Z1590⟩,(R (R Z2612 u118 118) u122 122),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4666 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z5384,Z948,Z948⟩,⟨Z1914,(R Z6867 u52 52),Z1914,Z1914⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z4824 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1104 94),Z5532,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2089 57),Z7259,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨Z573,Z5036,Z573,Z573⟩,⟨(R u28 Z1347 28),Z5778,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2425,Z7702,Z2425,Z2425⟩,Z3739⟩,⟨⟨Z754,Z5199,Z754,Z754⟩,⟨Z1659,Z6057,Z1659,Z1659⟩,(R Z2662 u113 113),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4280,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5276,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z6527 u52 52),Z1757,Z1757⟩,(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨⟨Z270,(R Z4749 u124 124),Z270,Z270⟩,⟨Z997,(R Z5413 u124 124),Z997,Z997⟩,⟨(R (R Z1976 u110 110) u118 118),Z6906,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u123 (R u121 Z3058 121) 123)⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨(R u71 Z1158 71),Z5580,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u123 Z2234 123),Z7453,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3524⟩,⟨⟨Z641,Z5082,Z641,Z641⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5805 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2451,Z7788,Z2451,Z2451⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4361 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,Z5317,Z892,Z892⟩,⟨(R Z1815 u100 100),Z6784,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2854⟩,⟨⟨(R u71 Z318 71),Z4776,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z5460,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7004,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u123 Z3255 123)⟩,⟨⟨Z499,Z4914,Z499,Z499⟩,⟨(R u32 Z1197 32),(R Z5736 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7564 u52 52),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3594⟩,⟨⟨(R u94 Z681 94),Z5106,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5833 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u57 Z2512 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z5370,Z915,Z915⟩,⟨Z1894,Z6834,Z1894,Z1894⟩,Z2877⟩,⟨⟨(R u7 Z335 7),Z4804,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1074,(R Z5486 u124 124),Z1074,Z1074⟩,⟨Z2064,Z7193,Z2064,Z2064⟩,Z3384⟩,⟨⟨Z545,Z4962,Z545,Z545⟩,⟨(R Z1234 u96 96),(R Z5759 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7634,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3672⟩,⟨⟨(R u7 Z723 7),Z5161,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R Z5864 u124 124),Z1595,Z1595⟩,(R (R Z2635 u52 52) u59 59),Z3988⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4696,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z964,(R Z5388 u124 124),Z964,Z964⟩,⟨Z1922,Z6885,Z1922,Z1922⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z367 71),Z4856,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1113 94),Z5544,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u44 Z2138 44),(R Z7276 u52 52),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3454⟩,⟨⟨(R Z593 u92 92),Z5041,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u123 Z1385 123),Z5782,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2429,(R Z7710 u52 52),Z2429,Z2429⟩,Z3759⟩,⟨⟨(R u32 Z777 32),(R Z5206 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1689 65),Z6075,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2705,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4306 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5287,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),Z6603,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2827⟩,⟨⟨Z294,Z4753,Z294,Z294⟩,⟨Z1003,Z5420,Z1003,Z1003⟩,⟨(R u7 Z1986 7),Z6950,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z476,Z4884,Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5584 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7459 u52 52),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3534⟩,⟨⟨Z649,Z5087,Z649,Z649⟩,⟨Z1461,Z5810,Z1461,Z1461⟩,⟨(R u44 Z2459 44),Z7798,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z902,Z5321,Z902,Z902⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6804 u52 52),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2859⟩,⟨⟨(R u71 Z322 71),Z4785,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5465,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z7019,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3321⟩,⟨⟨Z518,Z4931,Z518,Z518⟩,⟨Z1209,Z5744,Z1209,Z1209⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7582,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3613⟩,⟨⟨(R u94 Z692 94),Z5139,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5837 u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2581 u52 52) u54 54),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,Z5375,Z938,Z938⟩,⟨Z1899,Z6849,Z1899,Z1899⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4808,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5495,Z1079,Z1079⟩,⟨Z2076,Z7204,Z2076,Z2076⟩,Z3390⟩,⟨⟨(R u28 Z554 28),Z5002,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1288,Z5768,Z1288,Z1288⟩,⟨(R (R Z2347 u105 105) u125 125),Z7655,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R Z5170 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1603 u96 96),Z5870,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2646,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4708,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5395 u124 124),Z969,Z969⟩,⟨Z1928,Z6889,Z1928,Z1928⟩,(R u57 Z2944 57)⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨(R Z1125 u118 118),Z5552,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z7323,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,Z3469⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5054 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5786 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2433,(R Z7732 u52 52),Z2433,Z2433⟩,Z3778⟩,⟨⟨Z791,Z5218,Z791,Z791⟩,⟨Z1712,Z6257,Z1712,Z1712⟩,(R (R Z2717 u100 100) u124 124),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5301 u124 124),Z875,Z875⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,Z2834⟩,⟨⟨Z298,Z4761,Z298,Z298⟩,⟨Z1012,Z5424,Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z6973,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z480,(R Z4892 u124 124),Z480,Z480⟩,⟨(R u71 Z1174 71),Z5709,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2248 44),(R Z7499 u52 52),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3564⟩,⟨⟨Z654,Z5093,Z654,Z654⟩,⟨(R Z1472 u30 30),(R Z5814 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7821 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4414 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,(R Z5325 u124 124),Z906,Z906⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6812,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2864⟩,⟨⟨(R u71 Z327 71),Z4793,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5469,Z1056,Z1056⟩,⟨(R u36 Z2041 36),Z7106,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3351⟩,⟨⟨Z523,Z4945,Z523,Z523⟩,⟨Z1221,Z5751,Z1221,Z1221⟩,⟨Z2308,Z7598,Z2308,Z2308⟩,Z3644⟩,⟨⟨(R u7 Z707 7),Z5150,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1557 32),Z5849,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2602,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z5380 u124 124),Z943,Z943⟩,⟨Z1905,Z6856,Z1905,Z1905⟩,Z2911⟩,⟨⟨(R u7 Z343 7),Z4812,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5502,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2080,Z7227,Z2080,Z2080⟩,Z3427⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z5019 u124 124),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u94 Z1331 94),Z5773,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2405,(R Z7671 u52 52),Z2405,Z2405⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R Z5188 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6031,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u123 Z2656 123),Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4730 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z5401 u124 124),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z6894,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u59 59)⟩,⟨⟨(R u65 Z415 65),(R Z4866 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5562,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z7367,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z609,Z5064,Z609,Z609⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5794 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2438,Z7773,Z2438,Z2438⟩,Z3784⟩,⟨⟨Z802,(R Z5233 u124 124),Z802,Z802⟩,⟨(R u36 Z1726 36),Z6315,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2740 u54 54),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4256,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),Z5271,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1746,Z6513,Z1746,Z1746⟩,(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨⟨Z261,Z4741,Z261,Z261⟩,⟨Z982,Z5407,Z982,Z982⟩,⟨(R (R Z1971 u110 110) u118 118),Z6900,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u123 (R u121 Z3055 121) 123)⟩,⟨⟨Z452,Z4872,Z452,Z452⟩,⟨(R u7 Z1146 7),(R Z5575 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z7414,Z2207,Z2207⟩,Z3506⟩,⟨⟨Z631,Z5079,Z631,Z631⟩,⟨(R u28 Z1410 28),Z5801,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2448,(R Z7780 u52 52),Z2448,Z2448⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R Z5312 u124 124),Z885,Z885⟩,⟨Z1803,Z6749,Z1803,Z1803⟩,Z2851⟩,⟨⟨(R u7 Z314 7),Z4770,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1020 u92 92),Z5454,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2010 71),(R Z6990 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z488,Z4906,Z488,Z488⟩,⟨(R u32 Z1191 32),(R Z5723 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7520 u52 52),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3589⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5100 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5826 u124 124),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7832 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4554,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z912,Z5366,Z912,Z912⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,Z2874⟩,⟨⟨(R u71 Z332 71),Z4799,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,Z5476,Z1070,Z1070⟩,⟨Z2054,(R Z7150 u52 52),Z2054,Z2054⟩,Z3373⟩,⟨⟨Z541,Z4951,Z541,Z541⟩,⟨Z1231,Z5756,Z1231,Z1231⟩,⟨(R Z2319 u46 46),Z7607,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z5158,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5859,Z1591,Z1591⟩,Z2613,Z3978⟩⟩,⟨⟨⟨Z162,(R Z4668 u124 124),Z162,Z162⟩,⟨Z950,Z5385,Z950,Z950⟩,⟨Z1919,(R Z6876 u52 52),Z1919,Z1919⟩,(R Z2927 u118 118)⟩,⟨⟨(R u71 Z364 71),Z4825,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1107 94),(R Z5540 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2095 57),Z7260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨Z574,Z5037,Z574,Z574⟩,⟨(R u28 Z1349 28),Z5779,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2426,(R Z7703 u52 52),Z2426,Z2426⟩,Z3754⟩,⟨⟨Z758,Z5201,Z758,Z758⟩,⟨(R u1 Z1663 1),Z6059,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2693,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4286,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5280,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6581,Z1758,Z1758⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨Z288,Z4750,Z288,Z288⟩,⟨Z999,Z5414,Z999,Z999⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R u123 (R u121 Z3059 121) 123)⟩,⟨⟨Z469,Z4876,Z469,Z469⟩,⟨(R u71 Z1161 71),Z5581,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u123 Z2235 123),Z7454,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3527⟩,⟨⟨Z644,Z5083,Z644,Z644⟩,⟨(R u28 Z1414 28),Z5806,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2452,(R Z7789 u52 52),Z2452,Z2452⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4362 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z5318,Z894,Z894⟩,⟨(R Z1816 u100 100),Z6790,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2855⟩,⟨⟨(R u71 Z319 71),(R Z4782 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R Z5462 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z7006,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3257⟩,⟨⟨Z514,(R Z4919 u124 124),Z514,Z514⟩,⟨Z1198,Z5738,Z1198,Z1198⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7567,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3595⟩,⟨⟨(R u94 Z684 94),(R Z5113 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5834,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u57 Z2518 57),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4582 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z916,(R Z5371 u124 124),Z916,Z916⟩,⟨Z1895,(R Z6837 u52 52),Z1895,Z1895⟩,Z2878⟩,⟨⟨(R u7 Z336 7),Z4805,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1075,(R Z5492 u124 124),Z1075,Z1075⟩,⟨Z2070,Z7199,Z2070,Z2070⟩,Z3385⟩,⟨⟨Z546,(R Z4964 u124 124),Z546,Z546⟩,⟨(R u57 Z1239 57),Z5760,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7636,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3674⟩,⟨⟨(R u7 Z725 7),(R Z5163 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u96 96),(R Z5866 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2637 u52 52) u59 59),Z3990⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4700,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z966,Z5389,Z966,Z966⟩,⟨Z1923,Z6886,Z1923,Z1923⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z368 71),(R Z4857 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨(R u44 Z2151 44),(R Z7292 u52 52),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3455⟩,⟨⟨(R Z594 u108 108),(R Z5045 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u123 Z1386 123),Z5783,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2430,Z7713,Z2430,Z2430⟩,Z3763⟩,⟨⟨Z780,Z5211,Z780,Z780⟩,⟨(R u65 Z1692 65),Z6081,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2713 u100 100) u124 124),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4307 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5290 u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1762 u100 100),Z6649,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2830⟩,⟨⟨Z295,Z4754,Z295,Z295⟩,⟨Z1006,Z5421,Z1006,Z1006⟩,⟨(R u7 Z1987 7),Z6952,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z477,Z4886,Z477,Z477⟩,⟨(R u71 Z1169 71),Z5585,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2245 44),Z7460,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3545⟩,⟨⟨Z650,Z5088,Z650,Z650⟩,⟨(R Z1469 u30 30),Z5811,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2461 44),(R Z7801 u52 52),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3828⟩⟩,⟨⟨⟨Z35,Z4368,Z35,Z35⟩,⟨Z903,Z5322,Z903,Z903⟩,⟨(R u36 Z1822 36),Z6806,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2860⟩,⟨⟨(R u71 Z324 71),Z4788,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1050,Z5466,Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R Z7020 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨Z519,(R Z4935 u124 124),Z519,Z519⟩,⟨Z1212,(R Z5745 u124 124),Z1212,Z1212⟩,⟨(R u44 Z2261 44),(R Z7586 u52 52),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3615⟩,⟨⟨(R u94 Z695 94),Z5142,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1553,(R Z5841 u124 124),Z1553,Z1553⟩,(R (R Z2582 u52 52) u54 54),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5376,Z940,Z940⟩,⟨Z1900,Z6851,Z1900,Z1900⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4809,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5497 u124 124),Z1082,Z1082⟩,⟨(R Z2077 u100 100),Z7206,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3422⟩,⟨⟨(R u44 Z555 44),(R Z5010 u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u28 Z1291 28),Z5770,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,(R Z7658 u52 52),Z2401,Z2401⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R Z5176 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u96 96),(R Z5871 u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u123 Z2647 123),Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z5396,Z970,Z970⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5556,Z1129,Z1129⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z7351 u52 52),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3470⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5055,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1398 28),Z5787,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2434,Z7769,Z2434,Z2434⟩,Z3780⟩,⟨⟨Z795,(R Z5220 u124 124),Z795,Z795⟩,⟨(R u36 Z1715 36),Z6265,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R (R Z2718 u100 100) u124 124),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,Z5303,Z877,Z877⟩,⟨(R u36 Z1771 36),Z6719,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2836⟩,⟨⟨(R u7 Z302 7),Z4762,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1015,Z5425,Z1015,Z1015⟩,⟨(R u7 Z1995 7),Z6975,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3211⟩,⟨⟨Z481,(R Z4896 u124 124),Z481,Z481⟩,⟨(R u71 Z1175 71),Z5712,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2249 44),Z7503,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3566⟩,⟨⟨Z657,Z5094,Z657,Z657⟩,⟨(R u94 Z1475 94),Z5815,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2489,Z7822,Z2489,Z2489⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5326,Z908,Z908⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6813,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2865⟩,⟨⟨(R u71 Z328 71),Z4794,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,Z5470,Z1058,Z1058⟩,⟨(R u36 Z2042 36),(R Z7126 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3353⟩,⟨⟨Z525,Z4946,Z525,Z525⟩,⟨Z1224,(R Z5752 u124 124),Z1224,Z1224⟩,⟨Z2310,Z7599,Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u7 Z710 7),Z5151,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1560 32),(R Z5850 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z944,Z5381,Z944,Z944⟩,⟨Z1908,Z6858,Z1908,Z1908⟩,Z2914⟩,⟨⟨(R u7 Z344 7),Z4816,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5504 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),Z7239,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3428⟩,⟨⟨(R u28 Z563 28),Z5025,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5775,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2407,(R Z7687 u52 52),Z2407,Z2407⟩,Z3733⟩,⟨⟨(R u71 Z748 71),Z5189,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 Z1614 32),Z6041,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u123 Z2657 123),(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4732 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),Z5403,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6895,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4867,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R Z5564 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2190 44),(R Z7375 u52 52),(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3500⟩,⟨⟨Z615,(R Z5071 u124 124),Z615,Z615⟩,⟨(R u28 Z1404 28),Z5796,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2439,(R Z7774 u52 52),Z2439,Z2439⟩,Z3786⟩,⟨⟨(R Z805 u96 96),Z5234,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1728 36),Z6359,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R Z2741 u54 54),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5272,Z811,Z811⟩,⟨Z1755,Z6515,Z1755,Z1755⟩,(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨⟨Z267,Z4745,Z267,Z267⟩,⟨(R u28 Z984 28),Z5408,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6903,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u123 (R u121 Z3056 121) 123)⟩,⟨⟨Z453,Z4873,Z453,Z453⟩,⟨(R u7 Z1148 7),Z5576,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u123 Z2232 123),Z7441,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3519⟩,⟨⟨Z635,Z5080,Z635,Z635⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5802,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2449,Z7781,Z2449,Z2449⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,Z5313,Z887,Z887⟩,⟨(R Z1813 u100 100),Z6755,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2852⟩,⟨⟨(R u7 Z316 7),Z4774,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1021 u92 92),Z5456,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),Z7001,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3235 u64 64)⟩,⟨⟨Z490,Z4907,Z490,Z490⟩,⟨(R u32 Z1193 32),(R Z5730 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u44 Z2254 44),Z7531,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3591⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5101,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5830 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7848 u52 52),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z913,Z5367,Z913,Z913⟩,⟨Z1879,Z6832,Z1879,Z1879⟩,Z2875⟩,⟨⟨(R u71 Z333 71),Z4802,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,(R Z5479 u124 124),Z1072,Z1072⟩,⟨Z2058,Z7173,Z2058,Z2058⟩,Z3375⟩,⟨⟨Z543,Z4955,Z543,Z543⟩,⟨(R Z1232 u96 96),Z5757,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2320 u46 46),Z7613,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),Z5159,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R Z5860 u124 124),Z1592,Z1592⟩,Z2632,Z3984⟩⟩,⟨⟨⟨Z184,(R Z4686 u124 124),Z184,Z184⟩,⟨Z952,Z5386,Z952,Z952⟩,⟨Z1920,(R Z6883 u52 52),Z1920,Z1920⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4849,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5541,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z7262,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3449⟩,⟨⟨Z577,Z5038,Z577,Z577⟩,⟨Z1358,Z5780,Z1358,Z1358⟩,⟨Z2427,Z7704,Z2427,Z2427⟩,Z3756⟩,⟨⟨(R u32 Z770 32),Z5202,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1666 1),Z6065,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2696,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5283 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z6589,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2825⟩,⟨⟨Z289,Z4751,Z289,Z289⟩,⟨Z1000,(R Z5415 u124 124),Z1000,Z1000⟩,⟨(R u7 Z1981 7),Z6939,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u123 (R u121 Z3060 121) 123)⟩,⟨⟨Z470,(R Z4881 u124 124),Z470,Z470⟩,⟨(R u71 Z1163 71),(R Z5582 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2237 u105 105) u108 108),Z7456,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3528⟩,⟨⟨Z646,Z5084,Z646,Z646⟩,⟨(R u28 Z1418 28),Z5808,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2453,Z7790,Z2453,Z2453⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4363 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z5319,Z897,Z897⟩,⟨Z1817,Z6794,Z1817,Z1817⟩,Z2857⟩,⟨⟨(R u71 Z320 71),Z4783,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1044,Z5463,Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z7007 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z515,Z4926,Z515,Z515⟩,⟨(R u32 Z1200 32),(R Z5741 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u44 Z2258 44),Z7579,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3596⟩,⟨⟨(R u94 Z686 94),Z5114,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5835 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2560,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4584 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5373,Z917,Z917⟩,⟨Z1897,Z6838,Z1897,Z1897⟩,Z2888⟩,⟨⟨(R u7 Z337 7),Z4806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5493,Z1076,Z1076⟩,⟨Z2071,Z7202,Z2071,Z2071⟩,Z3386⟩,⟨⟨Z551,(R Z4977 u124 124),Z551,Z551⟩,⟨(R u57 Z1242 57),Z5762,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7641 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3675⟩,⟨⟨(R u71 Z733 71),Z5164,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1601 u96 96),(R Z5868 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u123 Z2644 123),Z3992⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4702 u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z967,Z5390,Z967,Z967⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z369 71),Z4859,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1116 94),(R Z5549 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2161 u46 46),Z7298,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3456⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5049 u124 124),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u123 Z1387 123),(R Z5784 u124 124),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2431,Z7715,Z2431,Z2431⟩,Z3775⟩,⟨⟨Z785,Z5212,Z785,Z785⟩,⟨(R u65 Z1698 65),Z6083,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2714 u124 124),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5294,Z864,Z864⟩,⟨Z1763,(R Z6709 u52 52),Z1763,Z1763⟩,Z2832⟩,⟨⟨Z296,Z4757,Z296,Z296⟩,⟨Z1008,Z5422,Z1008,Z1008⟩,⟨(R u7 Z1990 7),(R Z6957 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z478,(R Z4887 u124 124),Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z5586 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2246 44),(R Z7466 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3550⟩,⟨⟨Z651,Z5091,Z651,Z651⟩,⟨(R Z1470 u30 30),(R Z5812 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R Z7810 u52 52),Z2463,Z2463⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,Z5323,Z904,Z904⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6810,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2862⟩,⟨⟨(R u71 Z325 71),Z4790,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,Z5467,Z1053,Z1053⟩,⟨Z2030,(R Z7025 u52 52),Z2030,Z2030⟩,Z3335⟩,⟨⟨Z520,Z4937,Z520,Z520⟩,⟨Z1215,(R Z5748 u124 124),Z1215,Z1215⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7587,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3619⟩,⟨⟨(R Z700 u110 110),(R Z5146 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 Z1554 32),(R Z5845 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2585 u54 54),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4616 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z5377,Z941,Z941⟩,⟨Z1902,(R Z6854 u52 52),Z1902,Z1902⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4810,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5498,Z1088,Z1088⟩,⟨(R Z2078 u100 100),Z7221,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3424⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z5015,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u28 Z1302 28),Z5771,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z7659,Z2402,Z2402⟩,Z3710⟩,⟨⟨(R u71 Z742 71),(R Z5181 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1605,(R Z5872 u124 124),Z1605,Z1605⟩,(R u123 Z2648 123),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4722 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z5397,Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z6892,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z392 1),Z4864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5557 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7362,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z599,(R Z5056 u124 124),Z599,Z599⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5788 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2435,Z7770,Z2435,Z2435⟩,Z3782⟩,⟨⟨Z797,Z5225,Z797,Z797⟩,⟨(R u36 Z1723 36),Z6305,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2719,(R Z4183 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z5305 u124 124),Z879,Z879⟩,⟨(R u36 Z1773 36),Z6720,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2839⟩,⟨⟨(R u7 Z304 7),(R Z4766 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z5426,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),(R Z6980 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3231⟩,⟨⟨Z482,(R Z4899 u124 124),Z482,Z482⟩,⟨Z1177,Z5714,Z1177,Z1177⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7510 u52 52),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3569⟩,⟨⟨Z663,Z5095,Z663,Z663⟩,⟨(R u94 Z1476 94),(R Z5816 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7825 u52 52),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R Z5338 u124 124),Z909,Z909⟩,⟨(R u36 Z1831 36),(R Z6816 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2866⟩,⟨⟨(R u71 Z329 71),Z4796,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5471 u124 124),Z1062,Z1062⟩,⟨Z2044,Z7137,Z2044,Z2044⟩,Z3355⟩,⟨⟨Z526,Z4947,Z526,Z526⟩,⟨Z1227,Z5753,Z1227,Z1227⟩,⟨Z2313,Z7600,Z2313,Z2313⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R Z5155 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5852 u124 124),Z1566,Z1566⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z5382,Z945,Z945⟩,⟨Z1909,(R Z6861 u52 52),Z1909,Z1909⟩,Z2923⟩,⟨⟨(R u71 Z361 71),Z4817,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5506 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2082 u100 100),Z7257,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3430⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R Z5027 u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨Z1341,Z5776,Z1341,Z1341⟩,⟨Z2413,Z7697,Z2413,Z2413⟩,Z3735⟩,⟨⟨(R u71 Z749 71),(R Z5190 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6043,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2658,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4733,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,Z5404,Z976,Z976⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4869,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),Z5565,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2194 44),(R Z7381 u52 52),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3501⟩,⟨⟨Z620,Z5073,Z620,Z620⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5797,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2440,Z7775,Z2440,Z2440⟩,Z3787⟩,⟨⟨(R Z807 u96 96),(R Z5266 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1729,Z6457,Z1729,Z1729⟩,(R Z2743 u54 54),(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4278,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5275 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z6525 u52 52),Z1756,Z1756⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z269,Z4746,Z269,Z269⟩,⟨(R u28 Z987 28),(R Z5410 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6905,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u123 (R u121 Z3057 121) 123)⟩,⟨⟨Z456,(R Z4874 u124 124),Z456,Z456⟩,⟨(R u7 Z1149 7),(R Z5579 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,(R Z7442 u52 52),Z2233,Z2233⟩,Z3522⟩,⟨⟨Z638,Z5081,Z638,Z638⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5804,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2450,(R Z7785 u52 52),Z2450,Z2450⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z891,Z5316,Z891,Z891⟩,⟨(R Z1814 u100 100),Z6761,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2853⟩,⟨⟨(R u7 Z317 7),Z4775,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1022 u92 92),Z5458,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2013 71),Z7002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u123 Z3254 123)⟩,⟨⟨Z491,Z4912,Z491,Z491⟩,⟨Z1195,Z5734,Z1195,Z1195⟩,⟨(R u44 Z2255 44),(R Z7537 u52 52),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3593⟩,⟨⟨Z679,Z5105,Z679,Z679⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5832,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2509 57),(R Z7852 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z914,Z5369,Z914,Z914⟩,⟨Z1893,Z6833,Z1893,Z1893⟩,Z2876⟩,⟨⟨Z334,Z4803,Z334,Z334⟩,⟨Z1073,Z5480,Z1073,Z1073⟩,⟨Z2059,Z7179,Z2059,Z2059⟩,Z3382⟩,⟨⟨Z544,Z4956,Z544,Z544⟩,⟨(R Z1233 u96 96),Z5758,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2336,(R Z7616 u52 52),Z2336,Z2336⟩,Z3670⟩,⟨⟨(R u7 Z722 7),Z5160,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R Z5862 u124 124),Z1594,Z1594⟩,(R (R Z2634 u52 52) u59 59),Z3986⟩⟩,⟨⟨⟨Z188,(R Z4688 u124 124),Z188,Z188⟩,⟨Z954,Z5387,Z954,Z954⟩,⟨Z1921,Z6884,Z1921,Z1921⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4852,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1110 94),Z5542,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2136,(R Z7263 u52 52),Z2136,Z2136⟩,Z3451⟩,⟨⟨Z583,(R Z5040 u124 124),Z583,Z583⟩,⟨Z1384,(R Z5781 u124 124),Z1384,Z1384⟩,⟨Z2428,Z7707,Z2428,Z2428⟩,Z3757⟩,⟨⟨(R u32 Z774 32),Z5204,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1672 1),Z6067,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2699,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4305 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5284,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z6597,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2826⟩,⟨⟨Z293,Z4752,Z293,Z293⟩,⟨Z1002,(R Z5417 u124 124),Z1002,Z1002⟩,⟨(R u7 Z1984 7),Z6941,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u123 Z3069 123) u124 124)⟩,⟨⟨Z473,Z4883,Z473,Z473⟩,⟨(R u71 Z1165 71),Z5583,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2243 44),Z7458,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3531⟩,⟨⟨Z647,(R Z5086 u124 124),Z647,Z647⟩,⟨Z1447,(R Z5809 u124 124),Z1447,Z1447⟩,⟨Z2454,(R Z7796 u52 52),Z2454,Z2454⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4364 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z5320,Z899,Z899⟩,⟨(R u36 Z1819 36),Z6795,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2858⟩,⟨⟨(R u71 Z321 71),Z4784,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,Z5464,Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z7014 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨Z517,Z4927,Z517,Z517⟩,⟨Z1205,Z5743,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7581,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3610⟩,⟨⟨Z689,Z5138,Z689,Z689⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5836,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2570,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z5374,Z926,Z926⟩,⟨Z1898,Z6848,Z1898,Z1898⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4807,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨Z2072,Z7203,Z2072,Z2072⟩,Z3388⟩,⟨⟨(R u28 Z552 28),Z4978,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1248 57),(R Z5766 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7652,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),Z5167,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1602 u96 96),(R Z5869 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2645,Z3996⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4704 u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z968,Z5391,Z968,Z968⟩,⟨Z1925,Z6888,Z1925,Z1925⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z370 71),Z4861,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1119 94),Z5550,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z7311,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,Z3458⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5052 u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5785,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2432,(R Z7716 u52 52),Z2432,Z2432⟩,Z3776⟩,⟨⟨Z788,Z5216,Z788,Z788⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z6095 u52 52),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R (R Z2716 u100 100) u124 124),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R Z5296 u124 124),Z873,Z873⟩,⟨(R Z1764 u100 100),Z6713,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2833⟩,⟨⟨Z297,Z4759,Z297,Z297⟩,⟨Z1009,Z5423,Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z6964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z479,Z4888,Z479,Z479⟩,⟨(R u71 Z1172 71),Z5708,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7492,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3563⟩,⟨⟨Z652,Z5092,Z652,Z652⟩,⟨(R Z1471 u30 30),Z5813,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2472 44),(R Z7817 u52 52),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4396,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,Z5324,Z905,Z905⟩,⟨(R u36 Z1825 36),Z6811,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2863⟩,⟨⟨(R u71 Z326 71),Z4792,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1054,Z5468,Z1054,Z1054⟩,⟨(R u36 Z2036 36),Z7038,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3341⟩,⟨⟨Z522,Z4941,Z522,Z522⟩,⟨Z1220,(R Z5750 u124 124),Z1220,Z1220⟩,⟨Z2295,Z7597,Z2295,Z2295⟩,Z3620⟩,⟨⟨Z705,Z5148,Z705,Z705⟩,⟨(R u32 Z1555 32),(R Z5848 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R Z2586 u52 52) u54 54),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4619,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5378,Z942,Z942⟩,⟨Z1903,Z6855,Z1903,Z1903⟩,Z2910⟩,⟨⟨(R u7 Z342 7),(R Z4811 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5501 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),(R Z7225 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3425⟩,⟨⟨(R u28 Z560 28),Z5017,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1313 u30 30),(R Z5772 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2404,Z7660,Z2404,Z2404⟩,Z3712⟩,⟨⟨(R u71 Z745 71),(R Z5185 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6029,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2649,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4724 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z5399,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6893,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z398 1),Z4865,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5558,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7365,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3489⟩,⟨⟨Z603,Z5063,Z603,Z603⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5791,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2437,Z7771,Z2437,Z2437⟩,Z3783⟩,⟨⟨Z799,Z5229,Z799,Z799⟩,⟨(R u36 Z1724 36),Z6313,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2735,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R Z5308 u124 124),Z881,Z881⟩,⟨Z1791,Z6724,Z1791,Z1791⟩,Z2848⟩,⟨⟨(R u7 Z309 7),Z4767,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1018 u92 92),Z5427,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),Z6983,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z486,(R Z4901 u124 124),Z486,Z486⟩,⟨Z1182,(R Z5715 u124 124),Z1182,Z1182⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7513,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3570⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5096,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),Z5818,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7830 u52 52),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z5363,Z910,Z910⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6817,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2872⟩,⟨⟨(R u71 Z330 71),(R Z4797 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,Z5472,Z1064,Z1064⟩,⟨(R u36 Z2047 36),Z7142,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3357⟩,⟨⟨Z529,Z4948,Z529,Z529⟩,⟨(R Z1229 u96 96),Z5754,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2316 u46 46),(R Z7603 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),Z5156,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z5855 u124 124),Z1579,Z1579⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z5383,Z947,Z947⟩,⟨Z1911,Z6864,Z1911,Z1911⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4819,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R Z5508 u124 124),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z7258,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z5034 u124 124),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u28 Z1346 28),(R Z5777 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2423,Z7698,Z2423,Z2423⟩,Z3738⟩,⟨⟨(R u71 Z751 71),(R Z5192 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6047,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u123 Z2659 123),Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),Z5405,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,Z6898,Z1957,Z1957⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4870,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z1143 7),(R Z5570 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2196 44),(R Z7397 u52 52),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3503⟩,⟨⟨Z625,Z5077,Z625,Z625⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5799,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2441,Z7777,Z2441,Z2441⟩,Z3789⟩,⟨⟨(R Z808 u96 96),Z5268,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1743,Z6489,Z1743,Z1743⟩,(R Z2744 u54 54),Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32006 ok32006)
