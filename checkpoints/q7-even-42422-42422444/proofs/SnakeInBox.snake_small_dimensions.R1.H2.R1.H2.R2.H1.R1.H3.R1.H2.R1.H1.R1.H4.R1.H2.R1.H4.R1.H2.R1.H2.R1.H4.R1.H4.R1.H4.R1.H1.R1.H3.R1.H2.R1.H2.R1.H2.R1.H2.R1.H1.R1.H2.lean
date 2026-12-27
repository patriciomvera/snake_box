import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704900767711243) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 963856089681149980) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1053958868554301524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726093) (lf 6789077440436839301140) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 1035922479140667403) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 1053959967663112232) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 1103472079396962336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1121531563521802424) (lf 6789149499130388987926) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027071633) (lf 954868679756480523) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 105560632983604) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 6272523563778688778248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457321) (lf 6789167522324991524902) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 126453166243942) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1117021358502264886) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960776274080) (lf 6051198665889813790732) (lf 120960776274080) (lf 120960776274080)) (lf 3424597))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 954857684640038952) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712325) (lf 1026940569324912730) (lf 1712325) (lf 1712325)) (node (lf 131407411994799) (lf 6789122476433113088020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552966797) (lf 116557561364532) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1117021358502264872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1103483074916057126) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 7969903249436533407766) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 1035940071326973963) (lf 3557007381) (lf 3557007381)) (node (lf 1387139475112869908) (lf 117655261069364) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 6493929528659879837704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375413) (lf 7969786166841337839658) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236557) (lf 918820090991149084) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 1116994970223247418) (lf 12953575583) (lf 12953575583)) (node (lf 195719848542276) (lf 6272568601973985820684) (lf 195719848542276) (lf 195719848542276)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 3624206347) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 136347495333928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 1103469878763061256) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 7305658332095684329492) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 136347495333899) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1103489672657010736) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 116557293158484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813353) (lf 102262098051126) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224275530) (lf 7969714090555602108424) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 8781532985775163473976) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084556) (lf 963856087936040988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 981890279399964736) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 7231844329804901122060) (lf 16040911047) (lf 16040911047)) (lf 3506539))) (node (node (node (lf 319495) (lf 126450682626059) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 981890277923356712) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7969876226739257507860) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 9329049654) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 105557411676212) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1103500669115629636) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326235) (lf 7969822190140798730272) (lf 3326235) (lf 3326235))) (node (node (lf 3825475605) (lf 119854284357643) (lf 3825475605) (lf 3825475605)) (node (lf 8120705081) (lf 1053958868151468086) (lf 8120705081) (lf 8120705081)) (node (lf 1810589) (lf 6789194527430081380360) (lf 1810589) (lf 1810589)) (lf 3244363)) (node (node (lf 12819112095) (lf 9150422815860589019164) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 1035940071998275660) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 7674611223571009454092) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 85770967105564) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 8486529180390187106332) (lf 11208532131) (lf 11208532131)) (node (lf 14430101703) (lf 981902374027870294) (lf 14430101703) (lf 14430101703)) (node (lf 15906480301) (lf 7969669061156398088212) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143965709) (lf 94567329038380) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695816810634) (lf 1035947767908483112) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 1103473179177041956) (lf 5436465227) (lf 5436465227)) (node (lf 16376496348) (lf 7969741119849947774998) (lf 16376496348) (lf 16376496348))) (node (node (lf 1812127763) (lf 1026926274868150283) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 1053954470104891444) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748119) (lf 5682263782215928414216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244331) (lf 7231952430489609371686) (lf 3244331) (lf 3244331))) (node (node (lf 120407194837147) (lf 128650377510923) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816283967642) (lf 9150503897146556252218) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 6789068428839538032652) (lf 7181492323) (lf 7181492323)) (lf 3359063))) (node (node (node (lf 1335443) (lf 85770967580700) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 1035922479140667432) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777873) (lf 9150639022727563657306) (lf 1777873) (lf 1777873)) (node (lf 16040911023) (lf 7674566191972782178324) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 119852807651339) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 963864884029063212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103492970520854566) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795))) (node (node (lf 85771907383428) (lf 1117004866834595916) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638441930791) (lf 1117012562409111604) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 7674521149379438624776) (lf 14564384981) (lf 14564384981)) (node (lf 3506485) (lf 7231952435987167510576) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635348) (lf 1026906483658653724) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 6051225687487578062860) (lf 15369789605) (lf 15369789605)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 105557411561483) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427555) (lf 117653515976744) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416439491) (lf 1103483072902791176) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 6789194534027151147028) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 116557292929078) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 134701986332720) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 7453376403172240179226) (lf 3326223) (lf 3326223))) (node (node (lf 117658348609670) (lf 1117009263874179083) (lf 117658348609670) (lf 117658348609670)) (node (lf 66524816023607) (lf 963875879145439286) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 6789140484234552836104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178821) (lf 7674755362948341383224) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 85769423585308) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1035933474928508992) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 6125057699778824273932) (lf 131407143526599) (lf 131407143526599)) (lf 3285391))) (node (node (node (lf 1368199) (lf 9060614184) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 981896874993221672) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495239061920055308) (lf 1103512759985618956) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798679) (lf 6789095455934860443670) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 864793387331960843) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 125351036895284) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 1103500669249847366) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077))) (node (node (lf 5973155861) (lf 1035953267681312868) (lf 5973155861) (lf 5973155861)) (node (lf 16644571321) (lf 1035945568885194806) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 7969786148149640167432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440973)) (node (node (lf 1318945) (lf 9150503880653881835548) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 1117004865827897420) (lf 13758931077) (lf 13758931077)) (node (lf 131407546245323) (lf 7453277316283856453644) (lf 131407546245323) (lf 131407546245323)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 14027382981) (lf 1026938370301657174) (lf 14027382981) (lf 14027382981)) (node (lf 62129856929871) (lf 7231817312605183361044) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1035953265466703912) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 2015422) (lf 7231952421693516349462) (lf 2015422) (lf 2015422))) (node (node (lf 14161191059) (lf 105560632983563) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 6493920521460625080328) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440941) (lf 7969822193439333613606) (lf 3440941) (lf 3440941))) (node (node (lf 120409073868947) (lf 1117021359777448042) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 9150548933142830039098) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 7453151215494289850380) (lf 15772459235) (lf 15772459235)) (lf 3473755))) (node (node (node (lf 1089541) (lf 1116978477548142603) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1053967664647323748) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7010501419716539875348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647185) (lf 126453166161972) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 1026915279751790636) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 1103512761730449446) (lf 14027448525) (lf 14027448525)) (node (lf 3227913) (lf 7674566195271317061658) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 963886874261880843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 126451354222644) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 6493947543058389352456) (lf 16711885015) (lf 16711885015)) (node (lf 3424567) (lf 7969822198936891752496) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397525) (lf 1116978477548240924) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 954868681635692608) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7231817308207136849932) (lf 1892455) (lf 1892455)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 116557561364520) (lf 13221601413) (lf 13221601413)) (node (lf 126455515504774) (lf 128649974431784) (lf 126455515504774) (lf 126455515504774)) (node (lf 8043708269824413548682) (lf 1103496267042521096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 7453313349478921994260) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 119852807667723) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1103492971728814136) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231))) (node (node (lf 5972877333) (lf 1035945568885194763) (lf 5972877333) (lf 5972877333)) (node (lf 35737953542185) (lf 1053947873035026486) (lf 35737953542185) (lf 35737953542185)) (node (lf 990912328639266970) (lf 8781388844198808289288) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162439) (lf 972878680890736696) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 954848888547098652) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1116998268758130752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999717) (lf 6272640659568023879692) (lf 16711999717) (lf 16711999717)) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 136348502523944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 1117004865827602472) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1103475377126588436) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 7231844335302459260950) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 963872584167505978) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622121) (lf 954865381221548084) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 1103512764549021776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3309861) (lf 7969759141945038684196) (lf 3309861) (lf 3309861))) (node (node (lf 5973155849) (lf 125353654616164) (lf 5973155849) (lf 5973155849)) (node (lf 1531963) (lf 119854284357686) (lf 1531963) (lf 1531963)) (node (lf 14832836817) (lf 7674674271766769500168) (lf 14832836817) (lf 14832836817)) (lf 3178833)) (node (node (lf 106113677910173) (lf 8486457122796149047324) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962027) (lf 7674674273965792755724) (lf 131407411962027) (lf 131407411962027)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 1712327) (lf 9150621006130030886998) (lf 1712327) (lf 1712327)) (node (lf 13503521126143398363182) (lf 7969687075554907602964) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479126669) (lf 105557411659787) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 1053968763756265512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 134701181026340) (lf 7449731143) (lf 7449731143)) (node (lf 925761) (lf 7969822184643240591382) (lf 925761) (lf 925761))) (node (node (lf 12013756563) (lf 1116998268757737483) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1117009263874179124) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 7969660047360073564168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 7969876236634862157862) (lf 3178801) (lf 3178801))) (node (node (lf 8043618171440365453450) (lf 136348770959472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 9150611983537613340730) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442787) (lf 8781316788803793485836) (lf 15772442787) (lf 15772442787)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 3489988619) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 119852807651368) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 9150639029324633423974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7969732111551181389844) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 9060614196) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 8633941012189639344172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027432081) (lf 1103490771766001706) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 6789149501329412243482) (lf 3195149) (lf 3195149))) (node (node (lf 5838659603) (lf 1026937272601968724) (lf 5838659603) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 136347495825460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 6125039683181291503624) (lf 16711885013) (lf 16711885013)) (node (lf 3440955) (lf 8781541988576371720240) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 774704905331245084) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 963875880890449984) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911075) (lf 7969687071156861091852) (lf 16040911075) (lf 16040911075)) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 125353386082344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 102262098051112) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1103463281961631756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108019663920054450) (lf 8781478922788425629716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581133446) (lf 128651921014838) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1103512762938409016) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 6789149504627947126816) (lf 3162395) (lf 3162395))) (node (node (lf 3825393673) (lf 117657073221718) (lf 3825393673) (lf 3825393673)) (node (lf 66524279119913) (lf 112157702848566) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 7674593206973476683784) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 6375596055) (lf 1053928081825644572) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 9150548943038434689100) (lf 55531042021381) (lf 55531042021381)) (node (lf 16644882660) (lf 6494019602851450667020) (lf 16644882660) (lf 16644882660)) (lf 3424627))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1117009263874179112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1103496267847827476) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1116994971229945914) (lf 10805715081) (lf 10805715081)) (node (lf 35737416572945) (lf 954868679756480564) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 5682227753418909384712) (lf 1761367) (lf 1761367)) (node (lf 3260711) (lf 7674638258362913259556) (lf 3260711) (lf 3260711))) (node (node (lf 32437673631771) (lf 1053968765702455398) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 1117018059967332406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14765719760) (lf 8781623031379431981064) (lf 14765719760) (lf 14765719760)) (lf 3293521)) (node (node (lf 10805813393) (lf 8043744272225569259548) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 1026937270790029396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071986469458493610) (lf 6051207677487115059220) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9060024331))))) (node (node (node (node (node (lf 286725) (lf 85770967089180) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 9150548916650155622428) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 9150639019429028773972) (lf 13893165251) (lf 13893165251)) (node (lf 15906726061) (lf 7010438369321756573716) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 1053936877918584843) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 117655261069352) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 1103473178908606496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 7231871356900223533078) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 963875882433953856) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 6493884492663606050824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522857) (lf 6789194543922755797030) (lf 3522857) (lf 3522857))) (node (node (lf 85232590957989897410068490) (lf 1117019159478976519) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 136347495825462) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (lf 3473749))) (node (node (node (lf 1204363) (lf 1026906486276390940) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 963864884028997672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777861) (lf 9150612001129799385178) (lf 1777861) (lf 1777861)) (node (lf 16040943823) (lf 7010483405318030360596) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 117656804573236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 136347495825448) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103486373450989606) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 7969930271034297679894) (lf 3318163) (lf 3318163))) (node (node (lf 5704491029) (lf 1053954470104891403) (lf 5704491029) (lf 5704491029)) (node (lf 11363446580124630417428) (lf 1117010363385823284) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973401685) (lf 6789077433839769534472) (lf 5973401685) (lf 5973401685)) (node (lf 3391797) (lf 7453313361573549899818) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 8486421113790339317824) (lf 12819325103) (lf 12819325103)) (node (lf 195719848542244) (lf 6493929530858903093260) (lf 195719848542244) (lf 195719848542244)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 9328574504) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 102258474139688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 1103472077786349576) (lf 129206509478091) (lf 129206509478091)) (node (lf 1666396739890462770) (lf 7674593213570546450452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 136348770959412) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1103490772168654896) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 6789194537325686030362) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 116555749425163) (lf 86871553228934) (lf 86871553228934)) (node (lf 3825655861) (lf 1116994970222805046) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154224275482) (lf 6125057697579801018376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 7453376419664914595896) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 1026906483658752028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 9150566950839874437184) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7305631306099873546252) (lf 16040911015) (lf 16040911015)) (lf 3539307))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 105560632983592) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1103483073171226636) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7674755343157132083220) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 136348502523958) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 112155286749236) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 134703328510020) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3375389) (lf 828750298675085344) (lf 3375389) (lf 3375389))) (node (node (lf 5972959253) (lf 119856096477274) (lf 5972959253) (lf 5972959253)) (node (lf 8120639529) (lf 116555749425206) (lf 8120639529) (lf 8120639529)) (node (lf 14832804045) (lf 7010555456314998652936) (lf 14832804045) (lf 14832804045)) (lf 3260747)) (node (node (lf 10671579287) (lf 864776897878818844) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9150621000632472748108) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545428901930) (lf 7969759128750899150860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 85765531074571) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1026906484464451612) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 9150566962934502342742) (lf 15503843527) (lf 15503843527)) (node (lf 1067481769849749676) (lf 6051225691885624573972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42333143932933) (lf 1116987273641295879) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 1053962166686400552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 1103475378200330276) (lf 5436465223) (lf 5436465223)) (node (lf 16577847487) (lf 6494019608349008805910) (lf 16577847487) (lf 16577847487))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 112157702848564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804250415303) (lf 5903624711100845686792) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260715) (lf 7305739406784581795878) (lf 3260715) (lf 3260715))) (node (node (lf 102814874558611) (lf 128652189499498) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 954865383100809274) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913024067) (lf 7010429357724455305228) (lf 6913024067) (lf 6913024067)) (lf 3359067))) (node (node (node (lf 1597587) (lf 85769423388683) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 94565516541992) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712265) (lf 1117012562409291866) (lf 1712265) (lf 1712265)) (node (lf 1076488969238724782) (lf 7969714097152671875092) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7527046286980775231620) (lf 119856096297012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 94565516607532) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252525584) (lf 1103496269055787046) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3547567) (lf 6789122479731647971354) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 1117004865827602443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930775) (lf 1035953265466703924) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 7969669054559328321544) (lf 14564384981) (lf 14564384981)) (node (lf 3522869) (lf 7305739412282139934768) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635340) (lf 1035913683047612444) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592289) (lf 8043735284817523802176) (lf 4362592289) (lf 4362592289)) (node (lf 15906676901) (lf 6125012663782550487052) (lf 15906676901) (lf 15906676901)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 112155286634507) (lf 13221568645) (lf 13221568645)) (node (lf 95668720124038) (lf 119852807667752) (lf 95668720124038) (lf 95668720124038)) (node (lf 129206509461699) (lf 1103489669972656136) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007219) (lf 7969786154746709934100) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 116557561364534) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 1103512762401538096) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 7674755346455666966554) (lf 3211543) (lf 3211543))) (node (node (lf 2214780949) (lf 981902375839809622) (lf 2214780949) (lf 2214780949)) (node (lf 3825655849) (lf 981890277923356726) (lf 3825655849) (lf 3825655849)) (node (lf 120960977617098) (lf 7305649318299359805448) (lf 120960977617098) (lf 120960977617098)) (node (lf 3195205) (lf 7969903268128231079992) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 1116978477548339228) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 6789140486433576091660) (lf 135805726941383) (lf 135805726941383)) (lf 3309935))) (node (node (node (lf 1630343) (lf 7516520459) (lf 1630343) (lf 1630343)) (node (lf 10920724715757726105608) (lf 1026932871938015272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912724082885) (lf 1103466581033435156) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 6051252714582900473878) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 918836583665713163) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 128649974431796) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 134703462727750) (lf 121510330785941) (lf 121510330785941)) (node (lf 3522845) (lf 7969741127546529169444) (lf 3522845) (lf 3522845))) (node (node (lf 3825475593) (lf 1035953265466703883) (lf 3825475593) (lf 3825475593)) (node (lf 2031801) (lf 117655261069366) (lf 2031801) (lf 2031801)) (node (lf 1576312102422429726) (lf 8781442887394336833544) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3457357)) (node (node (lf 2214830097) (lf 7896161312436369653788) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 8412679184486756958292) (lf 15369674949) (lf 15369674949)) (node (lf 131407546245291) (lf 7969786150348663422988) (lf 131407546245291) (lf 131407546245291)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 918820095219302428) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1053928082228723740) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 9150611998930776129622) (lf 14564253893) (lf 14564253893)) (node (lf 62129856897071) (lf 7305604288900155785236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000834017446539126980612) (lf 9060139060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1053967664244621352) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 1949886) (lf 7305739397988488773654) (lf 1949886) (lf 1949886))) (node (node (lf 10403111059) (lf 105562445316160) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1035944469373550644) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068102) (lf 6789068426640514777096) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457325) (lf 828753597209968678) (lf 3457325) (lf 3457325))) (node (node (lf 6862900449933387776138) (lf 136347495825415) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 981886980865081402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (lf 3490139))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 112155286732840) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 9150639028225121796196) (lf 58829174317131) (lf 58829174317131)) (node (lf 7583965233) (lf 7231862348601457147924) (lf 7583965233) (lf 7583965233))) (node (node (lf 385035) (lf 128651921014836) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 94565516623916) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 1103478677137915946) (lf 14027448525) (lf 14027448525)) (node (lf 3293449) (lf 7969714100451206758426) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747780) (lf 963886877818667092) (lf 116558702747780) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 1117019159478976564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885015) (lf 6789095448238279049224) (lf 16711885015) (lf 16711885015)) (node (lf 3522871) (lf 828759094768107568) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 774704901304713244) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 9150539929242110165056) (lf 106115288670369) (lf 106115288670369)) (node (lf 56631493189671) (lf 7305604284502109274124) (lf 56631493189671) (lf 56631493189671)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 117656804573224) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 7516635176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 1103500665089097736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 7674674278363839266836) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 119856096297014) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 1103496270263746616) (lf 14698602707) (lf 14698602707)) (node (lf 3408153) (lf 6789140497428692369440) (lf 3408153) (lf 3408153))) (node (node (lf 2214780937) (lf 1035945571368353878) (lf 2214780937) (lf 2214780937)) (node (lf 4362543157) (lf 105560632983606) (lf 4362543157) (lf 4362543157)) (node (lf 120410617757850) (lf 6494001586253917896712) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211591) (lf 8781623057767711047736) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 963856087936057372) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 954875278705459276) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 6789149493632830849036) (lf 1892581) (lf 1892581)) (lf 3482023))) (node (node (node (lf 79174032212100) (lf 136347495235595) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831894059) (lf 963886874261880872) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 1103478675661520916) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 7969714098252183502870) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 981886982677020730) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 1053944574500094004) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 1103512765085892696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162407) (lf 6789194542823244169252) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450144256008) (lf 1117018060974129252) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 34638576050203) (lf 1117012562409111606) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832836769) (lf 7969822176946659196936) (lf 14832836769) (lf 14832836769)) (lf 3211601)) (node (node (lf 10805829789) (lf 8634031075386093895708) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 981901274516242516) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 7453340366678639755276) (lf 131407411765419) (lf 131407411765419)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 963856091493089308) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 94561624227880) (lf 1351717) (lf 1351717)) (node (lf 1777863) (lf 1053959968065929302) (lf 1777863) (lf 1777863)) (node (lf 13503516619794991923246) (lf 6051252713483388846100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 112155286732811) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 126451354222632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 1103512761596231716) (lf 7449862223) (lf 7449862223)) (node (lf 211114286514240) (lf 828744801116946454) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1026938369496236084) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 5903633718300100444168) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244337) (lf 7969885243834116915238) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539877081226) (lf 774704900767809564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 9150620990736868098106) (lf 106115691405471) (lf 106115691405471)) (node (lf 8634112179769926238370) (lf 5682272791614206427148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244383))) (node (node (node (lf 1409392645) (lf 9328558120) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 125351036878888) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 1117019159479058534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 7516618763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 864785693971841068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 134701583679530) (lf 14027432081) (lf 14027432081)) (node (lf 3244301) (lf 7231871359099246788634) (lf 3244301) (lf 3244301))) (node (node (lf 3691241495) (lf 1035944471588290644) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 954865381221548086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2040025) (lf 6493974564656153624584) (lf 2040025) (lf 2040025)) (node (lf 3473723) (lf 7969849224932702535736) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 9150548936441364922432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 8781343810401557757964) (lf 15504007367) (lf 15504007367)) (lf 3391851))) (node (node (node (lf 1105927) (lf 125351036780555) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 1116994970222805032) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 1103472078054785036) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7969849205141493235732) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 128652189450294) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 9150638997438796218412) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 1103489673596534846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195163) (lf 7969741125347505913888) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 1117010364392734806) (lf 5972877321) (lf 5972877321)) (node (lf 8120639541) (lf 1117004865827602486) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 7969741112153366380552) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 6375858207) (lf 85769423601692) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 9150566957436944203852) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925227) (lf 6789167508031340363788) (lf 1925227) (lf 1925227)) (lf 3473779))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 981902372551442472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1103512760522489876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264353848) (lf 6789140491931134230550) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11879456905) (lf 1116994970222805003) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446953) (lf 963875879145439284) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775721031) (lf 5903588682303826657288) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 7969786163542802956324) (lf 3309863) (lf 3309863))) (node (node (lf 32437539397651) (lf 1053968763756265483) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 126451354222646) (lf 105015911276715) (lf 105015911276715)) (node (lf 14765719712) (lf 5534689831825006821388) (lf 14765719712) (lf 14765719712)) (lf 3342673)) (node (node (lf 12953329821) (lf 8412679153700431380508) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9150611997831264501844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062978719843958954) (lf 6124994653782087483412) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 126452897726475))))) (node (node (node (node (node (lf 548869) (lf 85765396856843) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 981870488190664732) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 1117009263874408532) (lf 14430036163) (lf 14430036163)) (node (lf 15906676941) (lf 7453160227091591118868) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 94567060602924) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1117010363385823272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1103478676466827296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007261) (lf 7305658333195195957270) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 981890277923356683) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 963882476215304244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 6789032397843495747592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162411) (lf 7969786164642314584102) (lf 3162411) (lf 3162411))) (node (node (lf 87421711769747) (lf 1117019159478976523) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454618) (lf 864793390553235514) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (lf 3490133))) (node (node (node (lf 1335435) (lf 1035913685531148316) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 981879282806915112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564237449) (lf 9150621008329054142554) (lf 14564237449) (lf 14564237449)) (node (lf 16040943791) (lf 7231844334202947633172) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 117653515960331) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 94561624293420) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1103489671985922086) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935))) (node (node (lf 5704687637) (lf 112157702848523) (lf 5704687637) (lf 5704687637)) (node (lf 1387137825643986964) (lf 1053962166686400564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901719) (lf 7231799291609604079624) (lf 8120901719) (lf 8120901719)) (node (lf 3424565) (lf 7674755355251759988778) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 963856087935942684) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 918839884616663104) (lf 12819325087) (lf 12819325087)) (node (lf 1603336999258325028) (lf 7453160222693544607756) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 102263909990440) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 112155286749224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 1103473177297993736) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023669) (lf 7969741118750436147220) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 102263909990454) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8634031084182186917932) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1103496269726875696) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 7453277323980437848090) (lf 3260687) (lf 3260687))) (node (node (lf 963857191810515078) (lf 116557561593940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 918839882200645686) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 6272631650169745866760) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7674737348549831868472) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 1035913683047710748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 1026926275673751616) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 7674566187574735667212) (lf 16577781959) (lf 16577781959)) (lf 3162479))) (node (node (node (lf 1122439) (lf 128652189450280) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 1116998268757737512) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495239061920104460) (lf 1103490769752735756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 6125012669280108625942) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 136347495350283) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 116553870131252) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 1103512763743715396) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 3825377289) (lf 1117012562409111563) (lf 3825377289) (lf 3825377289)) (node (lf 1573049) (lf 1117009263874179126) (lf 1573049) (lf 1573049)) (node (lf 14832803997) (lf 7305703361494888349704) (lf 14832803997) (lf 14832803997)) (lf 3342667)) (node (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 1053954470507790412) (lf 14295867589) (lf 14295867589)) (node (lf 1630361895557480490) (lf 8781415867995595816972) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 85771235541020) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 9150611967044938924060) (lf 12013838499) (lf 12013838499)) (node (lf 15503909063) (lf 8486529212276024311894) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1116987274648551468) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 119854284357672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1103478676735262756) (lf 6376005711) (lf 6376005711)) (node (lf 2015470) (lf 6789194535126662774806) (lf 2015470) (lf 2015470))) (node (node (lf 10403094675) (lf 1053947873035026443) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 1117004865827602484) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311441649815) (lf 6051198663690790535176) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309867) (lf 7453313359374526644262) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 1117021359509012586) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8486466146488078221370) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 7231790286609372577804) (lf 6913024035) (lf 6913024035)) (lf 3391835))) (node (node (node (lf 1597603) (lf 85771236016156) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1777801) (lf 1035953266137808996) (lf 1777801) (lf 1777801)) (node (lf 7584211025) (lf 6125057704176870785044) (lf 7584211025) (lf 7584211025))) (node (node (lf 139275) (lf 125351036878859) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540220432) (lf 1103500667102363686) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761))) (node (node (lf 116558702747794) (lf 1117004867103031372) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772698647) (lf 125351842578484) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 5903651732698609958920) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359031) (lf 7453313364872084783152) (lf 3359031) (lf 3359031))) (node (node (lf 1279038238836817932) (lf 1053928081825529884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 8412670166292385923136) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 6272586616372495335436) (lf 15369543845) (lf 15369543845)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 112159514787880) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 125351036895272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1103490769484300296) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 7231952420594004721684) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 117656804573238) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 8486466138791496826924) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1103489673193881656) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 8781559990880253329434) (lf 3227927) (lf 3227927))) (node (node (lf 1543675913) (lf 1026938371845161046) (lf 1543675913) (lf 1543675913)) (node (lf 66524279136297) (lf 1026926274868150326) (lf 66524279136297) (lf 66524279136297)) (node (lf 120960977617050) (lf 7453223270889304653832) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227973) (lf 7969930289725995352120) (lf 3227973) (lf 3227973))) (node (node (lf 4228128799) (lf 837755296490635292) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1053947873438023744) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7453223273088327909388) (lf 135805726941351) (lf 135805726941351)) (lf 3342703))) (node (node (node (lf 1122313) (lf 9329049640) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 1035940071326973992) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130306155323595) (lf 1103472078591655956) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 5436088337) (lf 5436088337)) (node (lf 26941189365801) (lf 7516635188) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307415701) (lf 1103512763877933126) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 6494019616045590200356) (lf 3277089) (lf 3277089))) (node (node (lf 5972959241) (lf 1053967664244621323) (lf 5972959241) (lf 5972959241)) (node (lf 16644571321) (lf 1117010363385823286) (lf 16644571321) (lf 16644571321)) (node (lf 1576312102153994270) (lf 7231952413996934955016) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490125)) (node (node (lf 4362346525) (lf 8043735265026314502172) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 8486466160781729382484) (lf 14295801989) (lf 14295801989)) (node (lf 130307900137643) (lf 7231952416195958210572) (lf 130307900137643) (lf 130307900137643)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 954848891969896476) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 9150638988642703196188) (lf 15235080355) (lf 15235080355)) (node (lf 1630405) (lf 8634112172065223917654) (lf 1630405) (lf 1630405)) (node (lf 61030076833839) (lf 7453178241490100633620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017453136398098442) (lf 9328574516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 125351842578472) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 991345) (lf 7453313350578433622038) (lf 991345) (lf 991345))) (node (node (lf 12013723795) (lf 1116998268757737479) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1053958868151468084) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 7010429355525432049672) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3506477) (lf 8781478932684030279718) (lf 3506477) (lf 3506477))) (node (node (lf 8043492070650799079562) (lf 136348502524016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 9150566947541339553850) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 7969660049559096819724) (lf 15772475619) (lf 15772475619)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 94560953106443) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 116553870114856) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829040083011) (lf 1117018059967430756) (lf 58829040083011) (lf 58829040083011)) (node (lf 1657386792661942320) (lf 7305649324896429572116) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647179) (lf 128649974415371) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 837764096207568940) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 1103483075184492586) (lf 1712335) (lf 1712335)) (node (lf 3326217) (lf 6789140494130157486106) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 128650377510964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777877) (lf 7969687068957837836296) (lf 1777877) (lf 1777877)) (node (lf 3359035) (lf 8781478938181588418608) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682651) (lf 8412490002516081475612) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115624272048) (lf 8412679173491640680512) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 7453178237092054122508) (lf 61029808136231) (lf 61029808136231)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 117653515862027) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 136347495350312) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 134699301978120) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 7969822183543728963604) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 125353386082358) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1026915280557473836) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1103500668310323256) (lf 14430134419) (lf 14430134419)) (node (lf 3490073) (lf 7969732118148251156512) (lf 3490073) (lf 3490073))) (node (node (lf 3825475607) (lf 117656804786262) (lf 3825475607) (lf 3825475607)) (node (lf 66524816023605) (lf 1116998268757737526) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 6789149491433807593480) (lf 1810651) (lf 1810651)) (lf 3227975)) (node (node (lf 6375596059) (lf 1026906483658768412) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8412679180088710447180) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040039) (lf 7453232280287582666764) (lf 2040039) (lf 2040039)) (lf 3359091))) (node (node (node (lf 1138699) (lf 136348770959400) (lf 1138699) (lf 1138699)) (node (lf 58827831861283) (lf 1026937269984591912) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1103483073708097556) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023639) (lf 6125057705276382412822) (lf 2023639) (lf 2023639))) (node (node (lf 11879456909) (lf 102262098051083) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 102262098051124) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559))) (node (node (lf 10330573028833030750228) (lf 1117018059967332363) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1414164371814629418) (lf 1035953265466703926) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832771233) (lf 828737104535552008) (lf 14832771233) (lf 14832771233)) (lf 3244369)) (node (node (lf 12953329823) (lf 954848890426392604) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 9150566961834990714964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071986469458690250) (lf 5682272796012252938260) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 981870486713761803) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 837764092583575592) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564253833) (lf 9150639020528540401750) (lf 14564253833) (lf 14564253833)) (node (lf 16040943847) (lf 6125039689778361270292) (lf 16040943847) (lf 16040943847))) (node (node (lf 95118293049477) (lf 116557292929076) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 1117019159478976552) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 1103475378334548006) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 7969849206241004863510) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 1035945568885194804) (lf 102266595197074) (lf 102266595197074)) (node (lf 1108003719927611542) (lf 6051207670890045292552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309873) (lf 7969930279830390702118) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 85765396955164) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 1053944574903140410) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 6051207673089068548108) (lf 1876069) (lf 1876069)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 3624206343) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 126450682724392) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 1117021358502314090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 6789149498030877360148) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 9329049652) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 9150449846254446313516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712273) (lf 1103483075587145776) (lf 1712273) (lf 1712273)) (node (lf 3326221) (lf 7453232287984164061210) (lf 3326221) (lf 3326221))) (node (node (lf 5838725143) (lf 1035944469373550603) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 963872580610506806) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 6789122469836043321352) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7453367412465659838520) (lf 3506491) (lf 3506491))) (node (node (lf 720662262378037388) (lf 85765531271196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 8412697187890150195264) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007335) (lf 6051252709085342334988) (lf 15504007335) (lf 15504007335)) (lf 3441003))) (node (node (node (lf 73735) (lf 125353654517800) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1103473177566429196) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 7453367392674450538516) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 9060614198) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1116987273641852972) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1103490773108179006) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 7231952427191074488352) (lf 3244315) (lf 3244315))) (node (node (lf 5973155863) (lf 1117010363385823243) (lf 5973155863) (lf 5973155863)) (node (lf 4362543145) (lf 963886874261880886) (lf 4362543145) (lf 4362543145)) (node (lf 1810645) (lf 747672311242735624) (lf 1810645) (lf 1810645)) (lf 3162443)) (node (node (lf 10805829787) (lf 1116978477548355612) (lf 10805829787) (lf 10805829787)) (node (lf 11953940561512599404548) (lf 1026932872743518284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459)) (lf 3539315))) (node (node (node (lf 614411) (lf 954857684640038923) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1026938369496236072) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 1103478675795738646) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130745) (lf 7969732112650693017622) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940553) (lf 1116994971498381370) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 981890277923356724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 6051162634893771505672) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326247) (lf 7674674287159932289060) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 126452897808486) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1117019159478976566) (lf 105015911276699) (lf 105015911276699)) (node (lf 14765654176) (lf 5682263784414951669772) (lf 14765654176) (lf 14765654176)) (lf 3375445)) (node (node (lf 12953329809) (lf 8486466129995403804700) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504384708614) (lf 1035944470044786772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071985919098699946) (lf 6272568606372032331796) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136348502523915))))) (node (node (node (node (node (lf 155659) (lf 85771235524636) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 9150566931048665137180) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 8486484176279750525014) (lf 15503777987) (lf 15503777987)) (node (lf 15906676909) (lf 7674521155976508391444) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 94565516541963) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1026940568519524392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1103483074513403936) (lf 1695823) (lf 1695823)) (node (lf 1941725) (lf 7674593214670058078230) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 1026926277217255488) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 1035940071326974004) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311441748167) (lf 5534689829625983565832) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195179) (lf 7010591501604692099110) (lf 3195179) (lf 3195179))) (node (node (lf 102815008792731) (lf 1117019160754192486) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 9150449853951027707962) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939)) (lf 3539285))) (node (node (node (lf 1597579) (lf 1053928081825431563) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1026915279751708712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613961) (lf 1053962167089184858) (lf 1613961) (lf 1613961)) (node (lf 16040911055) (lf 7305631310497920057364) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 117657073008692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 954857684640104492) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1103490771497566246) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 6051252716781923729434) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 112159515082828) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 119854284357684) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120901717) (lf 7305586267904576503816) (lf 8120901717) (lf 8120901717)) (node (lf 3473717) (lf 7010591507102250238000) (lf 3473717) (lf 3473717))) (node (node (lf 10477894764999764770828) (lf 981870486713860124) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144299262110) (lf 9150503900445091135552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 195719848296484) (lf 7969669056758351577100) (lf 195719848296484) (lf 195719848296484)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 105562176487464) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 116553870131240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 1103478674856214536) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007267) (lf 6789167512429386874900) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 105562176487478) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 954857686519414828) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1103500667773452336) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 7969822186842263846938) (lf 3293455) (lf 3293455))) (node (node (lf 117657878806662) (lf 1117009264881107028) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543159) (lf 954868679756480566) (lf 4362543159) (lf 4362543159)) (node (lf 1558295504352788506) (lf 6493992579054663139336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 891813887597920312) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1053928081825628188) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 9150611986836148224064) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 7969714092754625363980) (lf 15503777959) (lf 15503777959)) (lf 3260783))) (node (node (node (lf 1237127) (lf 7516520455) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 963882476215304232) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495237412451287052) (lf 1103496267310956556) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 6272586621870053474326) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 136348770959414) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 117653515976756) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 1103496271203270726) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693))) (node (node (lf 5972860937) (lf 1117012563684425818) (lf 5972860937) (lf 5972860937)) (node (lf 16644571321) (lf 1026938369496236086) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 7453277314084833198088) (lf 14832738461) (lf 14832738461)) (lf 3375437)) (node (node (lf 12819095703) (lf 8486421093999130017820) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 9150639015030982262860) (lf 15369609413) (lf 15369609413)) (node (lf 13355938164155175485482) (lf 6789194529629104635916) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1035913683719208988) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 8634103164865969160278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 6789095454835348815892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103483074781839396) (lf 7449747535) (lf 7449747535)) (node (lf 16510730430) (lf 7969786155846221561878) (lf 16510730430) (lf 16510730430))) (node (node (lf 12013707411) (lf 105562176880704) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 963886874261880884) (lf 105564995944592) (lf 105564995944592)) (node (lf 135804250415255) (lf 6124985639985762959368) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375405) (lf 7674674288259443916838) (lf 3375405) (lf 3375405))) (node (node (lf 120409073901723) (lf 1117021358502264843) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 963872582355566650) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 3624304680) (lf 125355869642914) (lf 125355869642914)) (node (lf 972891882010476680) (lf 9150621013826612281444) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584210993) (lf 6493992585651732906004) (lf 7584210993) (lf 7584210993))) (node (node (lf 253969) (lf 126452897726516) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 963864884029079596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884099088) (lf 134701315244070) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 963886877550231636) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307680295) (lf 1117018059967332404) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777879) (lf 6125012661583527231496) (lf 1777879) (lf 1777879)) (node (lf 3408183) (lf 7674674293757002055728) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305586188) (lf 85769423487004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389089) (lf 8486457142587358347328) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 6789095450437302304780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 116557292929064) (lf 11074117765) (lf 11074117765)) (node (lf 126455045701766) (lf 126450682740776) (lf 126455045701766) (lf 126455045701766)) (node (lf 129207314768067) (lf 1103492968507588616) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 7305739396888977145876) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 117657073008694) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 963864885774172204) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1103490772705525816) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 6125057710773940551712) (lf 3277079) (lf 3277079))) (node (node (lf 3825393685) (lf 1035945571099918422) (lf 3825393685) (lf 3825393685)) (node (lf 8120639543) (lf 1035933474257109046) (lf 8120639543) (lf 8120639543)) (node (lf 120960977551514) (lf 7969732104954111623176) (lf 120960977551514) (lf 120960977551514)) (node (lf 3342661) (lf 8781587028970692018232) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 864776894657511452) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 9150639008433912496192) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408241))) (node (node (node (lf 2751602697) (lf 136347495235591) (lf 2751602697) (lf 2751602697)) (node (lf 1400875) (lf 112157702848552) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1103473178103300116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040055) (lf 6789122477532624715798) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 954865384912748602) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 136347495350324) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 1103496271471706186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195173) (lf 7453250307880231714852) (lf 3195173) (lf 3195173))) (node (node (lf 5973155873) (lf 125351842578443) (lf 5973155873) (lf 5973155873)) (node (lf 16644571321) (lf 1053962166686400566) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 7453313342881852227592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539277)) (node (node (lf 10625612834976808796176) (lf 8412670146501176623132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369543813) (lf 963886876006727764) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962059) (lf 7453313345080875483148) (lf 131407411962059) (lf 131407411962059)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 954848888546885643) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1116978477548830748) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 1035945569556414550) (lf 13356277897) (lf 13356277897)) (node (lf 110620845065368920025317422) (lf 7674539170375017906196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 102263909990452) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1117018059967332392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1103500666968145956) (lf 6375989319) (lf 6375989319)) (node (lf 991297) (lf 7674674279463350894614) (lf 991297) (lf 991297))) (node (node (lf 14161207443) (lf 1116998269764829248) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 116555749425204) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068054) (lf 7674512142180183867400) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522861) (lf 7969849215037097885734) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539944263818) (lf 136347495825419) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 1026922977138868282) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 666609716973174796) (lf 15772442819) (lf 15772442819)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 9060122664) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 117653515960360) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1053968764158951526) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 7674584206371291693076) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 128652189450292) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 9150422824656682041388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712333) (lf 1103489672254357546) (lf 1712333) (lf 1712333)) (node (lf 3178765) (lf 6272640667264605274138) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 1026937269984591883) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 1117021358502264884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 6051252706886319079432) (lf 16711885013) (lf 16711885013)) (node (lf 3391803) (lf 7969849220534656024624) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 8633850931400998748188) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 8486466149786613104704) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219110) (lf 7674539165976971395084) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539303))) (node (node (node (lf 13221798021) (lf 119856096297000) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 963872580610506792) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058123378647646346) (lf 1103512759717183496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1728691) (lf 828743701605318676) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 126452897726518) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 134702523203640) (lf 14698569923) (lf 14698569923)) (node (lf 3522841) (lf 6494001599448057430048) (lf 3522841) (lf 3522841))) (node (node (lf 5972959255) (lf 117655261069323) (lf 5972959255) (lf 5972959255)) (node (lf 3825639465) (lf 1026932871938015286) (lf 3825639465) (lf 3825639465)) (node (lf 14832853205) (lf 7305658325498614562824) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 4228112407) (lf 1035913683047727132) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 8486466156383682871372) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040037) (lf 7969741114352389636108) (lf 2040037) (lf 2040037)) (lf 3391859))) (node (node (node (lf 106507) (lf 94561490010123) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 116555749425192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1103490770289606676) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781975) (lf 6272631657866327261206) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 102263910432826) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 1116994970222805044) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 5534653800828964536328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227943) (lf 7453277329477995986980) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 125351842578486) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564335777) (lf 7969885227341442498568) (lf 14564335777) (lf 14564335777)) (lf 3260753)) (node (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 8486529211176512684116) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690218) (lf 5903633724897170210836) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3178881)))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 918828887084204072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630345) (lf 1117010363386036310) (lf 1630345) (lf 1630345)) (node (lf 131407411994831) (lf 6493974571253223391252) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552835717) (lf 116553870114827) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 128650377510952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 1103478676869480486) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 1053959967663112244) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 3326257) (lf 7453277332776530870314) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236565) (lf 85765531172892) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 9150639005135377612858) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 6124994649384040972300) (lf 55531981545509) (lf 55531981545509)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 9060139048) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7516618792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1103458883646619656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 7231871355800711905300) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 136348502523956) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 918828889500385324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1103486374122078256) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 6789167515727921758234) (lf 3162383) (lf 3162383))) (node (node (lf 5838921751) (lf 1053958868151468043) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 1053944574500094006) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909840411) (lf 7231844327605877866504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7674728341350577111096) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084564) (lf 837755296490618908) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 8486484164185122619456) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 6125039685380314759180) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 188423) (lf 126452897726504) (lf 188423) (lf 188423)) (node (lf 31338833174537) (lf 963875879145439272) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 1103475376589717516) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 7674728321559367811092) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 7516635147) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 102258474139700) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1103490773510832196) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277083) (lf 7453313356075991760928) (lf 3277083) (lf 3277083))) (node (node (lf 2214764553) (lf 1035947767908483083) (lf 2214764553) (lf 2214764553)) (node (lf 66524816023593) (lf 1026937269984591926) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810637) (lf 6494019600652427411464) (lf 1810637) (lf 1810637)) (lf 3195211)) (node (node (lf 10805829783) (lf 837755300114546716) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 9150611993433217990732) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619))) (node (node (node (lf 1155211) (lf 1026915279751708683) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1035945568885194792) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 1103483073842315286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16711884985) (lf 6494001593950499291158) (lf 16711884985) (lf 16711884985))) (node (node (lf 11879587985) (lf 918839882200645643) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1053947873035026484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 6124949611188743929864) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408169) (lf 7969822192339821985828) (lf 3408169) (lf 3408169))) (node (node (lf 85231410240267290920763402) (lf 126451354222603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 128650377510966) (lf 105015911211163) (lf 105015911211163)) (node (lf 14497218720) (lf 5903624713299868942348) (lf 14497218720) (lf 14497218720)) (lf 3391829)) (node (node (lf 864779649745649808) (lf 8634040082585348653084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736550504854511622) (lf 9150621005030519259220) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726117) (lf 6493929535256949604372) (lf 15906726117) (lf 15906726117)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p29752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463f880108e971fc43a546ef8fe21bba34dc7f70d35190e3ee86428fab1f6c32146a18faa190a008c6a100211a7634e80109fbf01847ef424b80d2092a7cfc0831f3d3e860418fa088a3021422840ab80fe02aa053c07f014d114e042845288af021422b424f80d2093a126c069049909460348250851b020c146428581060a12143c083050d0a2604182889ecf020c7b3428b81060a2a278c65f09e1050e03381428293019c0a440a580fe0292051c07f014502a603f80a8828f019c0a3414580ce05122d7c65d0b5d13de32f84f689e7197c27944ef8cbe13ba27ac65f09e91a0632d86809eb302047ac4195810206520c9c08103250666040819884a701a4129508785d2404a842c1df1fcf019c7f350838b2e00ba840c6010d1141fe14f907d8e4e1c4e3e98712a0eb019c83a4fd38c120ae2385c06703be3f4a36fc0790dbd103e035840e8dbf060c13d870b0dbd41ee32786908ecb1d143b246d98d6e1fbc36c507980ee038414b803d011d41de034907583be050a834c06920d13da60ef80d88e0f1c1c13d46c581063da205dc6c501753fa602280651fd141ce0248f84a0e301247ca4073803e006403946f38de6024a7e9cfd3028541be03381451fa7005c7e9506d85ba0c32835c631095941a62e1824ca0cf1d4435646a380ba01f4351904ca0cb1b6c3a950638fae1eca830c3c51fc13f7e1658fdea0bf040c82d505d8ea61d7e3f8875ea0b7020c16b80d888ab021422a4459810a116282cc06905b20362829c1d300f2414a82bc0c520ab035c184505382120cc47fd50518066024a827c0c506194136244805d078a0fea825c05d07f51b0e36180baa0931dc425646c38d861ac403846c98d9202ea823c28f0611411606080d306113f862ee843e8d7f1afc05d47f39fc209023ebc7f30fae190a821c05302514106358871a8e871f243a1503f8182034c1864feb851e0c12366c6cd0db91f7e00880bb1fd61a82386c79f0e191d363ef874ca07b082c15d475b8e8a1d6a81dc3ad061940e67e590148de71bcc05d5037809e0aa481ac20b04591b0636080ba9fdb0dcc05d8fed02fd3dd605d84af1eea1afa819c10b0fa140c635886ba84ef0dcc13b4fd780d23f5a817c07b04ed40b607f83b320451cde3f987368e171f24385502b80ca011c7e9501980ca4062814c67f06dd409e07f830ca04b1dec3a286bca0470b6418649f3824204944f9424b85b2092a810c7270e031f4c38046a98d521e127ebc2d91fad407e298836a8f1b1fcc3c647e58fce1f92363c6c701751dfe3f9877ea03b0c54190501b862a0dda80cc0fb1ffd405e0fd83b8a02b0c5418f4fdb81e63f6a809c4a101b11a9607886a4a02305f480647d180ce1f42806c31520191c1e05d8feb0e0d1c163f78704a01f081c2da82468def1f7c37b46b18fbe1ac27fdc05f01763fec0a0500d863e3f1c1bb47358fea1cd235cc7f10d711c6638c82fe9fcb190c7f287a4a00701ec0308207200609e437a900b8fe21c1a7fcc1fb07791bee03090028de71afc3f786b68d4b01fc02280a28d471d6c05d86a50d911a7e37986fb0d3e1a8c35687591ff1402636180ba9ff33fe4038500781760fec36187558fbe1d52802c6fb0f3e1d62801c207048140061e2850108013ffe02380729ffb127406c46cd8fbe1b327fdc6cd0fbe1b0a38ec6a30e393fe600283fa9fb701fc0dc8fda9fef0b947fac06904953fce3e486de9fe31fbc37946db8fe21b6a3a8c7ef0ea13fbe05d8fed8db63fae3f886c0832f02040cb4fe981e201ca7f3c10b02851b3e36787c90df13f963fa87d4846b020c11a4fe38d461bea3ddc7f30f753f8637d80bb0d461b1a11ac2e1051108be11780190469066e040819a9fbf081c11f419b8226066a7eec2fd0e3302ec38c87ef0d7d3f6e02680a29fb301a41728fd78412092a3e8c1e702851a9e35387d09fab006c016822c9fa703e40394fd18102066a399c65f07ca158c27746ab8d561cca7e3cfc70e693f3e10982150cb11aa635487ea9f9b05f40d44fcb8fc61c8e3f987229f933e24017472d8fea1cb27e3c7f50e413f1626184e49f8704fc19b4fc1862608e419a47d98fb2190a7dfc6e50f031f9c3c0478b8f161fd43714fbd8cde1a3a36ac6a90da93eee33f85809f731e4c3d1873c9f6f1df47dac7f50f153ece0fd85809f6315840e04faf8efa1e263fa87889f5b04841904fab870a0e1c18c82869f533e8c32c4fa786423e9637287258fce1c927d1c0290056166a04cc567013207e40e04fa185c20a127cfc2df050d3e762b1860507e211fa7cdc6010ab2111c23f4f998982138a7cbc39d07093e5603280fb00e5146e1e5851a9f27021425183cb08b13e4608581289f1f04a401482329f1b1d5c3e486ce8b8b16ec2e286589f17032c068802e9f13083410786589f0f157c2404f8581f23e0e03280728f2f1fbc3cb4f81821604aa7bfc55f09093df630486889ef7196c33786809ef303fc1d9830c9eef12ac3a88f758fde1dc228dc0850946114228ac51b0c9e14527b9c5750d113dc620885149edf02141e4846b093a11427b6c6090c923dae2b386889ed30b8c1444f6784220a127b2c4370bc51e9e3f987a69ec719247b0c6091ebf157c3444f5d886e151a7adc4b5097a03627acc11b03293d5e26784d1005d3d5618b838f06e9094e10882df04a5) (ReplayFast.packedGroup 6 0xa9405351a581fe468e0f080d8a3430ecc183519f85ae0a8c8cec20b0509466e0f082db07620e9a8c3c067230d466622f845d1b1946468c8836ca32f1a5c8cac6991879464e34c8c2aa32319c4298918f86ca1a028c6c69916a1462e6ca815b1af546262fe860108a1461e0358514a30b129c346510b820203cc6c9433b8916442c1ff4333866618ec19d51838a7e10e28c0c053025d05fe0e8810902fd45fe818808ea2fb020c17080d8a2f73e4c28d91798c0217da23cc47922a5004600886aea2ef0c0c304809b057545d61618205052209e28b9c50d22e3078c0898144a2df07941bf82e1074d45b61bf8fa0a2d70234234911d03590c3e15980f5014d0c1e18780c3060d45a62b380a103890cae788832b1d11459e2c285a2a2cb1ec43d251638f4e168a8b0c55d0d11457e2ae84eea2bb134c2a64133821a064a096c133002e04b28adc4cd0e65456626684eea2af14dc8a751558b421e8c3de515381ee029a8a8c72b063d453e2ab84cd09e1453622390f4a2971dfc3d385a10c7a138a8a4c4cd09e9451e26584f2a28b0fac27b5143899613c28a0c7b90e1d44ee1f885aea2533f1c80e512585060e224c2c5910be925fe0fd83b692f71564223854a92d7156c49ec18d0a9924861f3848491031d2c3b94861899a152a208c411225225fa208c97f08221e443df876b00fa01dc306913912f644ec490846710c2157449e83d712d6175c892486188221e443df860d227225ec4bf898510c2180c440513b92fe157c300898490c310443c8871300ee01ec14e82f510c144e603e807b0bc5449e0fc81f301b1257e389873a8ff70ba4315441192fe44e4208895f224e153c2a586490c9e1a4434682e90ff618ac25085790a7644923fdc1e505d21fec03a807d00ee01ec31180d90d1217ac6ef80f7223215f2893c97f2276449c34685e9130b1a548538984a27f049c0d6513d8e2e0a7a89dc97f2252129431582e9224e1a424a8c62b0bd21a22208d13900f201f48908547127a12fc26289510cea14a42898579082213ba89cc07900fa15542ae895f224224f289bc7350dc544d614185f6a2670a0c1c15131862a0de2897c20b050d44b603e807b224544ae1ce8690a2531a34893c66f224b1a544c251238b0e1792890c4c30a8d447e03c807d00ee069c232911d8ed61b9a88dc0610eb21d547f190090012090288cc07f01e6036288bc017045944562ac8550a0c7418c2db511380a202921cbc373072d44460298232a21f1ae43a9510d87f6442e8338070a213017c28087db1f1a0502883c65d046544162ca85f4a20715840e24045808a0292880c2dd094218aa87fc11320e943f6269854aa1f719d434750f983c6050a87bc5ad07ea108c2ab84f0a1eb134c2aa854aa1e704340ee81b1032543c6071803f08c6024a857c5ff215d046e0c981970236152a841c1030611172e2cc90828b9317242e58658a1df02ec3ce856ca1db158c875c65f0d1143a603f81c2a1cf159434450e58a1a051a7f6c07b059a3fb2383c07b059a0dcc38350e38f521e3c2a0430585b60c12870c4c30a81437e081830ca1bb123435f50db8046050a86cc06703ce036286bc0290251435633a8690a1a718042fd50d18c461a32867c7d1002e3e0a866c1e705b60eb41d350cb85ba0c12864c2dd06113da60338f68a18f034c0ff50c585621a22861c3b1217703fc85d50c18a7a060a85fc2db207542f61d8830ca1770b6c18650b98736036285bc3c107f142d627c8144a167180c15e50b182160512843c1e700ce421a857c5910bf542b618a8374a157118c04850a98ac613c2002c6bf0d921ab43ad8071000a0fe2853c65b0d1142962808140a0931afc8245097a12e0e9a851c371074d42861b8817ea13f14340a4509d806e01c284dc65b06d142663508720a12f0ba4346509587820fea849c771095542463558642a11f03dc23a80a6a11b180c15d508b8d6201c2844c1bb0d110ad602782b508fa029a835c1d50d7d418623e8688a0a719d434650518e5a1c82825c2b50d11403e0238f82a00b04bc2b281c0a00716ac34450019fc61acc0384fffa00a0fea379c0770de51fce03087f29fc303bc83546a389221a8a34fc0630d3d09de03d82769f1f03a425547f7891a12ba3fac07d1fc11fc603e90608fdf126c2b747e785a2414a3eec063201d1f6e24990008fb3014c7c747d38916412a3e6c07720a11f2e16590028f93014c116407180ba01c20bfc07902fd08fe030823e812701dc049427980f609e20c0c0790301060e03c818287fb018c1fe43fb80c60fea047c077011d10ee03e843a87f3018c1fc440180c610021ffc06307fd090e0308242848f0184123424180c20902122c0610489050602f8140887301f421c443d80fa10f2048c0770121025603b809484f701ec13d443f80fa10fa3e2c0671ffd1ea63f387d88e631f9c39847a38fce1ea235fc7ef0d7d1a763f7869c8ebb1fbc3e247478fde1d7239fc7470e7d1cae3a3872a8e2f1d1c38b47038e8e1c0a375c7470dd51b5e3a386d68f271e8c3c947858f461e123b6c7a30ed91ba63d186e88f7f1f4c3df47b58fa61ed23b5c7d30ed51eae3e987aa8d431fd435047b98fea1ee23d8c7f50f611d163a287cc8f431d143d0477b8e8a1dea3a7c7450e9d1e7e3cf87ca8de31e7c378479d8f921e72376c7c90dd9)) (q (ReplayFast.packedGroup 6 0x23f60f0917c91ef1a1c479c1c1037e013405348f1888e120a477c58722aa177a473c60f0b12177a462c60901420aea448c3e107de00ba436c1af1f7e139a1a6c0510155032e0b98825019200947fa81730196021404185d9215e18ac44888e110da26044cc898b069a08e47808f0d0bba3c52448c0c9004a3fd434a898711ce21d44c888c30472183c1a08f1490af161c2d18503a2a21eba013c0270a06213647b88fc901f3a3478183311e4d140e01388c502e6436c042807f00460054040880d0bf2203c478884d0a6e23bc09584c1024604fc2818df51c0a479c29f85730a9e23ca426c1731ef5009e42680269047048c8ef4027901a215c013817321b6224441989270abe25144118966928b224440688330192020c012808102fa24b44c882711d7e399c1968ff51d6d24b6042807f0c0212dc7c34927a1b60324042807f01060094040892d011a249c138899123c2259c0be8945049a24ce2ca861d0bf9249e03f8083010236b40be91e112cd22861c6868e911300947fa4857804e239c426c173104b19bc29d86808bf314c48de4027804e1a54470402782e622242fc80269037132c409c6750a2d17e6406881b0cbe458434a88a100fe02044b1817d102609c44c58601124e02342fc8dae90271a5404180811099009e444880d1026206c0b990db1046009c34a8083010220944b1898b02fa09c4426cebf0bf30d3443640278d2a032c064808500fe009c04180250102249c4b1808d02fa36b44a28271049a262c30e8595231217e2416c4b70b012096042807f0c0224ca40fc60d0d25204e0b98889101a021404185550abe20b41388825103e204c21b91bf1e45209613880830102215c4128ebf069a213242bc08500fe020c0468ddf1bb610dc1a68856905b2224406855f0aaa20b24a2cdaf1b360cb46d5482d810a01fc01380150106020434a882d131625144b18927215e05f404683f512e20f5c6d844818ace12024a5c73f02fa0dda444c695111124ce25b8480923b14d427748d38b46233e3d5872691970c4c7d648b186260c82455c55d112f14a48a148959c3606846c048458a4e19ea412c81302fa24720b9c17306d5208e04280810a9d206e34a882c8fd71e143f5867a82e705cc406c1fb2009201e21b85de8dab161c13885e08a8310dc2a04173819200947fa90db02e61b54403880d02422252406c015017a3e0c45080810242225c41d88ab02fa203409f8151029a229c2968d34901b020473282390baa22c2403c023002a04a406480251fea203440387ff0a72232c40d813f0aba45142ea88230466209411082391ce91b560b98023002a04a419e90db01060204422880d101e201c18b83210e421cb429c86d51036232e2658671228e105428c46d5862e1b52450c0850102155c8ea4845914205cc0118015025203240128ff5017a3e0c86d807f0102232c42285370aba450c478813f1bf6341c8f3825d076637fa465c8a102e6008c00a812922ae252a450c1730046005409480bd1f060cf486d807f01060204462889511420c5419087290dd2232c46781530a6e3462467c1a902fa455c46948cb8a3e055c8a781a902fa234a0b9c023002a04a405e8f83067a436c03f8083010220640b988c5101a2254465831506421ca43748785114224cc8f591df119e021426190f511a524ce4068085010207a40d4817d11a6155487a8551119e12fc7d748a19bfa479c1d78e02903320640918121114120664038125103105ce0b98023002a04a419e90db010a020c04088ef1032228418b83210e421cb44a590f512661b56336813f1bfa0cda0b9c023002a04a406480251fea02f47c1833d21b6020c04091e3101e201c3ff831706421c84394872d0f0a05cc36a8d151a0e04fc0ab881b09ca130c8e1881e9a2b0c5c0a9816d1bfa0cdc31c84e48dab38746858df70662097471183ad1c3d05ce18b833d100e0c8439486d50046005409480bd1f06020c04081e9075e05cc29d8d1523c9478e0118015025203240128ff5017a3e0c19e90db23d2225c422831306421ca436a878523da07a41d983af02e614ec68a8dfb04ba37fa68ad1e302b60cc4722417382e634541988d0ea3db021403f808123ce04fc47890f511e6130c8f5c4e502ae056c68551e98046005409491e11295479e6fa8d7b034237da4a5d0db067a03240128ff5129614c486a83af0a2a10642bf51e59bfa380a8f1cd1502b6396a4a5c317010602048f283210e42478c6fe813f0662252c0be8e0c9bfb37f41b98df4a3cb020445588a702fa04fc6fa51e3862e1cb439a837702fa252c7e1c66d1f85478604280810aaa153a8efc4c11f5f148c27245038cda04fc29181230a063ebc27251dd8b0e09c421b85e4a3b713948ecc32123af1cac3c3500580fe008c00a8081200a06f28eac4cd0aa1474e34381c0a3a313147ae50db818e436a2dcc5b90cb1473e03f80150106009434491cda20e0af28e5c27106f217843df873aa3931eac2d051c7843e459a8e2c5870b45470e042808109a6154a8e0c5890f5146fe1a687fea37b19c43404db7834a067c6db48f78d2a23da6e3c1a31b8d46ee02880a6a373085c10c8658a36f082412651b589220f14200905d087d46ce2da83fea363114c22c855922b946be03e84930d7d46b616881db201146ae12c8203044946a602691a781ea) (ReplayFast.packedGroup 6 0x1d9e45d87670a76496a3b3c29b11764984456807d00ee3dc423287670f7244b445a860310ee0bdc44c868700f2229444f83d70af607ec402812322d5229614d88bb0c0621dc17b8899114a1a1c03c84cd229e457c08f83d322d62014933c1fb0af549963d185a2a4c322ec14d807d00ee17fc30288b5113649843e0876d0c6718cc232526191760a6c03e807b0c5e178a452d265113601f403b88a50f221dac2328f71853618cc45d48a59152498444f85350d0e01e403e8547097e13148af924b114a15e42bd90851ee149964549261113e14d43439263896e15e2930c07900fa44843c887bf24c201e403e91210f221efc3b588bb053601dc03d846708ca0f5c31888ad1eca17fc45a52619136181430088ad225a22d292fc52b09dd174619e83bc853722ec41c86951182174445a86030bfe0a6c43b88ad0e22087c3d191670baa10422e8c5d10f861c5c930925f082149862e887c10f261ef43d18695118201e403e807700f6162414e88770c0e1824456889b0b420f4c1eb889f0a76457c25f84cd0a8e22a292fc6950baa23022e8c6950ba2230214dc07700f6180c2ff8877115a087c14d525d873a1a3a92dc6951181174603e88e7225a10442e888aca4b30b641285257843e09ae13591670f4e1bfa92ac029002e08ca929c209049d49468c485f6a49f039c7595191875e46421fec3c107f9493607b80a89d7f129417185f30c553ace8868ebe9c3f081c70f4dc780a604c236cc6d91b8e3aca925c55d09e149260b48d06a48f03ec186524597fe0f5c5f1524384060b4411f404581e20112920c5ad041608c291fc4cd0a993e7e1e1845d0871270e1088f9e936b170c12849b38c02165c22285f49337266c4e189b3044226d24e1c21d043e270a4cdc99b1352088c4ce41b5836a15540ca523d85060ae291dcd1902b23822440c46301c6122c1e088811eee42da440c463007e038c29183db110212aa91cc079021207443ef52378eaa0fe2845c5b5211548d60af8e72a467058c68d523183660292917c4c309c537567f182408ae315c43444db980ee01f46ea46d9834a067c6dc40df834a037c048404180821b62916c65309e948ae14b8092a0c3054c6bf447b88f64182914c7870e560c9a913c6390cf548961d990dea447081c3f95221919e169a37dc2cb0df5484e68e92131a9d487e0ab8d1ea43b1874347521b819e02fc18651eb8cba18147b54edd8cf61a843f04eaf8e460c9a748ce9102a63b726e1d1eb1d5e068c6e151eb834a067c6d94d2d88f61a22684c6090142121267dc3c5087133e667c8d0b19ea06846844cf999f233ec0d18d2c99f306940cf8cf8a21b003c001910c927716142d0484f80ce01948f5413b9276213a09bc13b026e1f7a90cc6070d11482612c825d24120ecc77d5217824a13a290ac06900ce056c0b68e6ca427055c69b521191ba08e44be520f92060bec4aa51f58ce247d2906d099063d482e11085029af3095412c8d688a07140c8b34d7780d601946bc85b51aed48260338065240f39f46a781531da9481668681511a39480e12e81671c5d480669081511a2147fe034806700ca356c8fece8902a63b6a8fdc06900ce01948fd8d1f02ce37ea8fdc06900ca056c0a88d0ea3ef01a4033806523ed47e618982210b0a459c3358fe4a3ef350c73ac15b1ce947d603580670996146249dc93b047223228f9c5d7046523364a788cd0472214a8f7cd1b02ba34f28f5ce2123d647bc68991f182aa341a8f7c06700ca05848f6c14b1a4547ae0338e2100ca346c685814f1a793886710816b02a6057c7004e21a3d638840ac8df6a3d705340b28e6ea3d3091c3678140a3cb156c0c681bea3c70e741dc51d58cde0eb434851cb8ab61a228e1c125203a1ca43c291dea37f475c80e51bd84ba09647795155a2aa0d0c1a58836a2ab20fc1ab8892a2a33e0c00c8ff49d7f1a7c12046d981c607540d1853f21561b6475f51438406422e1698240a00b15942774fb187f602e41204faf8956422c3ba4fad85be0a9c1844f8788e23c9e1e484509d7f041c0d181809d6f3f3c7fa4ea38a7e060a733c1d102120502732c05f03b21b1a1e7c3cf0cb1388e05f80bd079201540174e1f8596091a702c559088243f21aec35d06a62902701c52f0af2461c7ad4dfd83fa12ec2be4b118382440c0868fd093df12942f783cf08a5206e29488ab0af6421440d494ba24e249a470c7bf0f2118ee3dc87208c73198c33286670c7618e431b86950d2e252c3e1873f16d643541c688e116a60e745b88b410aaa45740bb837691c32d4c86a905305d20e341d0839d16f6238446e8b410c4e18741ba837701b22dfc138817702fa07f455989db012e3ec24a5cb6b21aa414c30682e916222d4c1d08b7b11c22374313861d01b22dfc4a581fd0bbe10dc4ed8b590976249a4a5c39d16820e344f7894b0f292c46829860d16f62dc430e90f516fe10c42ef49ef85d218341d0839d16f6238446e8b410c4e187406c817d16fe472c2f08f5d156609bc8bb8b58913b1cac3f6867a902b2054090812513dd20564e181231621200e44e8803024a205244ec123024222726face351c7213fc6fc4ddb80d2093401280d89b5f149409f8da71d46117c7504dad8f1606aa6cdc6730d1934d629c87329a2b18fc19149818b0e16824a2c6390c76476a493c5610af9))) (q (q (ReplayFast.packedGroup 6 0x1a0c8e6492380c246b248fc48d0ad90cee074833a923b07648844397859a0e5a486c48f1fc11a8e07486a2836b07740da49098c0648f247ac03d245523c612f91bc86c30754751435d86c20d72475c55911e1237e01b91aa916b12648d948ad81c642aa43ec2db234909de16682768fef03b43fb47f5892a1fd23f8c4910fe11fbe0ed87ee8fbb0b3c3ee47db80c61f6a42dc55d1239209e2ad88ac9003155c42d47cd8426093a3b7c4891f3d1d9e16c89b481bf00ec06f471f8ace34222f6c2dd1ef117a60ef81448617044c87c42ab81f6433a14dc0dd0f9908662ff8984834f14b48fa40b585be3d9a059c5ed08e60ab43b788b5014d02b605681a70bfe25bc14d876700ee01f403d8603110e088c14f87150eda119c1eb894300fa01dc3b3807b110e0a7c38a876d08ca12a440040ad834e0a6c03c807d00ee01ec4c4887d0432377c6da80ad1386221c6dc830b0e76208447a837f1be61a4433a88df22e20cc46d240ad80ee01ec03e8ddf0ece02b405a80b3051e181c15582a712de373438f8de8843321f414d81a70ece116c343807900fa209c443830b0dce1cec3c8882111ea17a4415821910d6258422b854722420f241e684c5128613bc29589568bd301e403b81ab035a049c0f4811f12860a2424e857c8513115422984cd079213d210cc07900ee270c47480d7094a128c1438289005a086422b818d0a9a36ac6dd8db30c9e17a2474c45508a600b41e6893d051522d600c801b050e035c22948a58d0e1a34349864f06fe153243fc5b51d6521f614d81a70d0e21f443f8989114a1d9c22d868700f201f48dd80a9014e0134443830b0e761e4441088f5115a25842a39121097e13d44a148ad831a153a452c7670d0e1a0c05680b5016601f403b807b051e181c82582b3055a25bc7778f1f0e3f44b411087c105fe1db438f84650ef612ba43ec29b034e1a1c43e887f81ee03cc2be487d8ece116c03c807b104e02a405380190036115c22980d7050e21ac44388f506160c5439d837890d71a1c0c6854d0cae0e22413c9890ece01f403b860712de44b43e0876d08ce11941eb84a91002250a410c07900f644c2400c68710f51dbe06180c5050e00b422946338c66353412e8ef68c67095412c8d668bd316d42e78410861701dc03d8713053e087443541a78536069c2f4830b0c6601e403d8699121a23a430185ff062a20044af83788bd31d9c343807d00ee17a42ff876f08ce1194254857910421a6443f476f8bd217fc301876f0e2e1a64400c07700f621e447f89088bd318cc41387670d0e01e403e80770bd215e42bd84a903d2119488e81aa8bd318cc452430b8c661a1c185818d0a9a153c32b83890bda17a2185c76708b60c2c400482187ae22b2400c6330bd31a64486430b8d0e01e403e807700f62004254857d061617a42f58ddf03663b02185c687100212a42be81f90c0601dc03d868d0d26194432683a3061621f41c488211bca18c46ec487d80f201f41bf85ed1d9a18c476248018c0601e403e807710021a346cd86930ca2193420883a310fa0dfc2f682531b6a3af47658ecd0b6a454c07b8ec9002623dc24f88fc90fb104403b807b0bfa0e248bd88211bc237946ee849d0b6a46246e8802d049920862fe86030d0e06cc2be849d22a6006c8c448018c0601d403c807d00ee01ec2f485eb0c4a188c7928ddf1d82454c07b8187002603623b4c6510705069e14d86330ece1a1c03c807d00ee1da42bc857b095207a408081f503f611943b786eb116a21f40d381ab104d069e03e80770ece12a4232876f0e2e1bac22d868700f201ec30185ff015223ac08f81a71042200447fc223053d23ae03c807d00ee13c427b914f1eb23dbc6da48b588b60a6c26e812d116a180c054812500fa01dc03d8d850bda364245ac82713e6447a3b4c6330a6a21f43b488ad0bfe229629d88a4915b14ec45647698a3e1d9c03e807707ae119c3b48781242d21f63b3868700f201f403b807b127e180c2ff887d126e088c14f87150dd21db423284a90afa07a40fd81ab102d22b634a8974914b1a544c7487f8d0e240443dc5350af121de0fd892690b7063491f463380fa01ec3198876906b08247fa46338ece01f403b87c10eda1194254846707a61a6434a87c30dd618cc3438079106a216c4ba891907ae252429a84f70b02047c0fd81ad1061216e03e80770f821db423284a9109714ec2bc48358c0e175c447463380fa01dc03d88350bc61f0c3e087170eda18cc14e483580ee01ec41a862f053920d603e80770e2a1db431684648ecf01e403e807700f620d42ff86070c0a248c492887b1096178c47385e50c1a104431f86730d1e18bc14e870f0e6a0de434c876711fd212e03b807b0f861c5c14e82f5109520d641a807700f6247c304860110fe25bc4b688a5053a0bd442d48a580fa01ec38787b910ef178c473860d1b36104241ac07700f620d443b89250c022624443912d044644f43e148778c12249241ac8a5106a180c43b48a580ee01ec111829f0e1e1ee489688ad0b0a104434a85d5114922b603d807704460a7c9328710914b263c300892a906b21ec3008834913704948ef48838442168a43bc609124644b42c387bd0f46168c110884a906b220c89685870f7a1e8c2d1822110691d9e1ce88ea853722ec14d87671136182443b82f51071) (ReplayFast.packedGroup 6 0x463a271cbe709c5473656e8223167146568ca8bce97cf4aec5f392df0ac2380a8d3c9170d3226528c9c5610a6217e48c8857a954f2a9c10f8a349f6f1d7c3b9482d8a7620b2271cbe725524aec2b084e303f60e741dc838305ae0a1c00c801f1f6e469c09781c49f6f12c443b44e389c619cc33786610132464c4358de125ea2f3c2c38abd16aa2f2c11193089bc319bc6f08f9f8d322c0a6f0c66f16712f9e1d281870709138e8e692dd09c621ac7db93111bc22b6c5e78be717020f5c7cf92169bc3161c6f08ba715822f649798b5aa6232fc45648c031766161c9798b649f6f473496e84e326262c346f08fb689c702646148bf515a6302c5ed858709820f5c27187830f56169410f8a8ea5bb158430590a6a39b4b74988886b262e473497ac69925e94c162c392f2a5eb30f456e8c1f260a2e0c2c392f4a5e719b49799216a39b4aec988886b262e2af45e78bbb0446161c5aa89170cda0c4c3ea87ab22ce2f2c25b92df23994c5e58193158d322ce2989cbb30d323012988c0992327464c5e1528f96e64bd494752dd8a764b7296fc3a31d920e0a8e6c68d124e189c893486b898613145f84099a57615840c68385251a063c41391cd0746007c435809925be0362987c56509e123864708f5c86b30d641a78ae8a61b0dac1da53038cce4c0a8ecc3d323b14c2e1a9835d16054c261898fe522cd4c1e81284aaa60b2ce490b8b828e8f1d1c35b4fed9fda4b9a981c313068a3b72980c7e10cf54836189834524194bfe137860d0bc14bf68eb84e6a5a34b443905299a532036297dc5d50c554be6189834324b54bde05d879d0ad14aa601492a8a5eb19b4979c31321314bc6189834325b14a1e1109286a5df1314976c3130cda1ea2975c177037d4ba60a68e8ea5cf161c2f052e58446215a92bc23924ad1b4e39186d2a5c71624335860f25c308e42db52df8882153a7b3c4a5079e1162258c4b11ecd3b3601684da9303139c7668980a45f182c3445123844649926f0c43707ae48bc6f0878302ee1efc8918388a5bb19bc8c752db9d9a169a8edc3130986476a96cc12506414b5e0df81c1009a04ba96ac117028d4b4e339868ea5a33ed42a152758626087493a52cf871a25b2966c60d2455496e092925aa53f0e7494f52cb8c1a1a32964c20b25411d2634e874907b94b1e33a912aa5674acc2a352c5843a2a82961c76b0f054b060df81c301e6029a570c4c31eb90d7e1a78a2f06be2b8295fc2f505314af69538382a5770204012928ca2d73a646b9814d1ca90d4e1ad835322d54ae6337912aa56f115495ac4a524554ace0bb90f8a563162430785e0a55f199c3328ae6a55b0e141c38083254d4aae0408083070d3a8609f8ea0a553062c94652a786320c6c01750e9810243a294fc387070a020c328929ea1f343e489552a5873a0eda8b5d16b16a94a8e1c68690a093412424152a185ae0a1a94fc39d1f560e1c171868ea53b0fc494dc3c908a54a660fb83b8a52f087418f529582ee3d728ecc4bf09dd14b6265852d09dd3c962658f24936b26d48ec5293809a028a948c08d1f4d3c962968f24a51f2b4c5e1921716e5006e015801b02514a361c4838505c20a1a945c667113a0c7a1acc34506b22932944c25d1ae14a1e1118a24a50b19541c14fa7862604841a18fa703594a0e4698326a503155c875527f80ae014c27a4a758446087453a527d8442323a93dc4c324f313046055277824a139293ac341063d49ce1eb914aa4e30f5c8fad1f50f06138a474c01b1f05229607980a290d71a1c43588e9094a2292891c26f224547661ce876889d347642745189a3121eb2937c3d70b41063e0c783a520f61532936c7270f56459a935c313213236e2934c3130cd61a82932c313063d15262a48658a39b06348e652618b0e234a92dd1d9113548f633b840d0a2548ae337868ca4530c4c19f831ea42f0c4c19f8223063d47d63d58980a3bf0c4c1a2831e879f0f341e751cd8a9a192434451bd8c9e15328ddc04f0149414619a9051116146ce3d687af0e561e148d5832493e70d544f951ad893a15e28d5c64109cd469607b80a4a3131e14274516b8682299289ec7a30b41447e306838d0d25447626c81910a9944261109166a1f319447cb50f7893a114a6d9c1271b6543ce1eb8f988ed31da434850cf87120e0c0f281948f171e2c89050ab8cea1962824c459093a12127f6c7bd0f4626027f0d0f30af53f1e7dc83789f6f2cdc34b8afe9f5f006c1194f9fa3ae138a7b8c69717993d9e25c80d89eab008406884589e4b19c42894ef79f8e42b2777c4e71d9b1e143d64ec5894a0b8c7624ecb8ce6173a764c2e30d253b16146802d08b13b06329864d0a253af60f18ea3822606526f9c7e30e461dfc1908de98c8213924dac39d136935363358d4c9bcb161c4414de1898644847db84e29bbf03bc8244ddd8e4a1e3a3c5c78b227d376632286889ba3007c067828c9b9b44c47e390148bcb1ea43de85e4909712dc4254dbb87ce16ba6dcc33f116136d61a288b09b671cac4584da5845616ba6b3ca17024e30126a6c7a90f7934260ee80d88e6f1cdc7aa49f3868a2d424e1d22909d126d634986910ce63afa4c4c36b076d261606180c1051a00a40c9496d8cde1a424afc20b0465255e0748fae927b1584588493780ae43da495c1d31fd91c1e0e98706924b)) (q (ReplayFast.packedGroup 6 0x6940cf8daaa75f30642918bfe848b0b44122487f893221fa9d6c0dd00e14eae0e680ed0d913ab6171828c9c4f158c27b4dc18af204042bd4db19b62068c0cf8dc09b6336c40d28eac9c27384c6c74e25a756360a70ccd951c3206847154e119c2206847124e139c4e068470953ab9c1a068470e4b7f9b1a360c6c7849904060f045bf53a9805605129d3c3c1040e12645bf53a5952e29041118a2ca747087410f8b2e95631a5454a4aa5954a2ba410e8ab0954b088410f8aa49113222406c539f84ba3a220b7d39f02de055c0aa8d7282df4e7c691816f1a554e869d0816d02a63a3a9d0d3a31a414d8e9d0816d26c54e8e0ab8d68a743353c0ab8d1ca73f05b40b581531d314e762108580a73746e4142539983ca0dfc08d53978052051a9cac1e911b7157446d4d0782ae341a9c9c21120d1410682082fca72316f432c4fad9f5a1a22875c55d21d54e3e1e2849107f54e3629a924aa537127494d51f1862e0dda0b0c16103d238848f88d3ca717276c34a89dca713052c0aa8d889fbb01ec16182911fb91d3e3a786bca70f084416f8ff4a70b011c097538389460f2c2075381a2360fec9bfc00b001e1fca9b2c5ff26c94df624d861aa22b111c88a537b8aaa15329bcc10b028d4dde1738250a6eb079c0a451ada35a152a9b9c12711614dc6189834524b54dbe30090a69bc7015c6f1524f858a493a7d5c3850c960e1c0418f6b0c0218247d54ffd83ba02040808ffca6db07740c946c380ba1b0a9b5c497216d4da624584ff216d4d9e24883c507f142960ec90a4a6cb16442fb523f8aae48fa9b1c1531cf93cee1988f3aa6c3039c038535f8b2a44d29aec64f12d508f62f984528477034406786030c5504de11e823b026d4d6e18a86a08023004403845338a66461a9a6c7e30efe3e62901d13505064a1289ac6032269212e2af884a872f074c1cb482d8abe20b2762c5f31d8944ee302913a91eb038447a48eb8c0223aa8c6c55522b945662ab9158a203042c2f4481b8aba206a09bc05f026d0c6618c83829fff09649014b7f8b6a3ffc8454b3f86060c0406c48d98aaa15f2340cb3f0a762364340857e96a319bc34682e912d923665bf88d92699236e29a857a91b32dfc9ad86810baa2364880862b05d21a641dc8b5091b34d6c46d88d916fe2cfc7de84bd26a246329adc4a124562cfa9acc6730c521a3a9abd1010d254d56093901c96df0404809468196fe46345b786810d213e967e68fa520394d3e08c81949f7f07f49a84681875e1a045b7c66f167f2cfc5c04b618882152a59fc69516fd1a060fd89d9073a2cfc46c88db03fa4d440fa81e90d1a2dfc25284a10d02046c2bc854f0a3e2dbc7df934f16c13efe261812309ca3efc7e646818ae61a049a653538d224d461d0839f01b14d3e29b934d8d2a2e029a5c4a10d1945ae91d916aa69317dc05a85cea67b4cf4184448380fe02142415347810202142a853458c9e194408e534383f6440a9a0c4c309cd4cfe0ee8fd0a66b07140e0810d23014ab602a812e837b07840de4a31805e062c956435d86ba28c28f6ca39086e28ca790c271053134f67108d3d23da344a779c36f1de50f8e1f184cf09e93bc60408083071137ae7e881c09bc7021499a4dcf9b9e3c846f582951df5373e6e78291052e378a6e7cdcf05263bc299ec2d705ba17da99dc27106e922b601f88aca6730d2c1ab8aeea47748ec0b2814f1a554cde0f28fd0a22f00a488b5335879200ba91ad2351c5634640a98e08a46b4ccc91a8d2aa667052c0a68d40a6630b84146532f8bba09e2996c3cd08a14cae0f3814487a3195c32a83d0a6530b941264a3186b60d8c5185279830a06fc0ef811c90d721ac93c8bf4a64f06242a6531b8b6a2a72478d31b1a9223c47735325843a09a2991c21d20294c7e08b8658a11f0144847530589a64c1298dd31f26354c86173824ca63f098c12a8d54a63b0284240531b9e0623c46b05319863a1962988c561214d4c2e08781110cb14c2630186889243159c49053058ab6152a981c1150a311c1e1038706a5eb449c06c809712794bce1af930aa173197496f435f86b60d7a1ccc39921714b7e30192dd8ac21a2296cc09706060aea010c0130042019403583f5085d4aee26b8452a44330142918c1ea31f008c8c74ba98a4e149434b8ba888db11b43444099813212dc28f92ba89c7488418f40998132197c2b0922f09c612dc95dc5610af13dc634a8f70a5531a5459a528f95b2088c599520d8446088451643d187a24a9a4c4c5870bbd138e29a809989c6026433c81fb073a262255cc4c3098230224f9c4c114f5026627189f30132195c2718ab90d2e1a545a98b0112d648342618bc0a51704fc74c4ab997ce138a4f9c69715fe2ae45a8822313e60c4c945520d8b0e4c0a5e6c7e30cf5026604c84e3251e1a5c31c8b0117622f045e68abb0446130c2c3920d16a54a3e34a84e2a42f1a5c34a8aba97cf1a54564c6971761138e2718be70c9615849178ac9063643541d183a50ac2463c7014ac99592464e25b887695930c4432b896b232a4c5c5648587232621ac1a992d906a61c8435081251289464e60584c1251d2b265f88ac918062d945d98bf5098a4c125f3c561214e2f9c305518f802a04bc8744fbba32643525f3c65117ce07ec1ce83b7077215847de82dd061212ec7dd4be78a76) (ReplayFast.packedGroup 6 0x48e603d82cd2011417e16282cb1b0e417c6c251b5885a365285ec2c105860b141648d851b064e4c6cc50739b0e098c07782c90c62094c17f82911b0941be31884ae8ecf03e48858cf504c61c2601b928c84930924109821104120adc1c1870901fe42f2384c21104120af430186090d0e084c1c482b71b0a09242d8802d005201a40e281950a7a1c246c9810321ee22246cb8d9121fa12840a28d991af6177428091b48e1308440148d7f051e36142d883710402122c07687671b320b3c3844767842208243b382b68e13018c03d902f0e12402c3aa86c107fe072c27c8f85828a35ea112c4971b2d01ce0398d83058a018c21684271b2a36341e0815d1b1241cc7c28d81006210ac10182551b26122c077936924721d4c3ac8d7d20161bbc7f1823f0662362c11283af22de3612039cb7f1b3203e417385c300e609325bfc70b1af62dfc9fb8d8696ff109c6c6849920de10b46ca90b70eb23f8c8388d8116fe0b647bc815d1b112dfe1fb8d8316fe0b4c2da820304ae091c6c48331076642ec6c553f7884e36348378499085642dc6c987550c6203bc3ba84aea5370f046c6506f89f210b46ca84ff1af6077c837528d81d201c23aec0ef0eba1dc424c84aea4470f141e18d8f082e36328f7c07b244545b612e8cf522533b842158d929dc316d424c80ef0c621c6467a842d1b2a4fdc3ba875507fe13ec6cb471981de0b4c12e887e88d711ac94d437b858a01843f986c70e320804103879f051e361430b916d1f42176c1bd928c8ef31e7c3bc45bf8b7e35fc83a8e6f822635166be86cd83aa365a2dfc1c9061635f2155c41f1b1e109c6c6807b05a601842da849907821c2c6bf82ab1b1610ac1fd8d451b2508961028291044a40bc2dcd129203505fe73386cd02fd142e2df85b88a0f142c28386589a8339bc6a08ee102b239ca737d1ef02b605c47374df782b6059c0b68df69b4703047c14295a7fa0a541488da2a7fb36741498e78a7f72ecc4f2812716054c9e28886589d23156c9934e719d2205ac0ac8e709cbf466472f4e63a7f6398c2308d92a7f7118c22e8d90989f312c9ed8c4ea7f319741048232a7ef122c25753f580ae0fd29f9c65b06de4bcc63153f18cb60dbc9798c8e8263013409853db80a2197432f93daa7df1dcc3af843aa7db015409853db87924f6a9f5c65b06ce4bcc66a53e78cb60dbc9798c74895b409425653d78cb60dbc9798c489c4327c409289c49a7b04640c941619c4234f40b08d0b029e346a403c589100d4f56260852109c94eae30293aa9c33130c09184e48db31b6470c49398a4e24e29d5c56307e2120a92fc3eb24bd45162ae853522894c8e00a80250465244e34b8695122541f603f808321193a9e14a82931c5d384e3048f6a9c173ee42a34dc3898a49a26dfc07f010636fc15d4895912a382a6decdbd1d4e068c70d4dbf80fe005404180250c0e08cc15b417ba64641f4790417982f205ec3ef4d03834636fa680cdc31c2533f668093ab19fa0a4468153ab85260a546a350658192031c01383a69a8b1d6c9d5491b92361a644cc47db8fb641941b04d019a02351414b8d5e863b00b4015831ca4fb131421b92ed0f7a177a916c56307e248b489d4dd1857a0afc6e8905aa1d316440158283063644d48578389094a06442284da58106021485743f38c0e0fcc6d2490985062424778c2bd1c0703d40524ac38b2608a489d4aa78cba48623dbc65d0f6d28865108b1894eb1a545804a2187ae2c32492c64b004a020c00a807f1de2249401349f781d2039c66242438406096412143338a320cca3dbc2af045d1aae31f831e82d31aac32e865f02d22882355c65d0cbe29d228cc6ab0f6d05a61108ac28097196c0b4816300960dac643404b8a3e27dc293851902ce058c0b490e9023e197432f868324fa3fa483980f900964f9c40a93d727aa380c0ff80d7154e2cfc15f4aa78cba197c4cd8121154d4f9e7f4865b03f64fac1b78c630856107c62dccd31102333a025c0f918b6012a93ec16702d2310632d927c93ef059c0b18169188227da025cf8320e6012c648527d86d6312262dcfe920e6316c215841f192a22046494c41823e197432d865f18824fac1b784e1190e312453c8b1917f641cc93e49f7a7ce27da9f5c65b18820dbc9f54c4183f64d0c7f48c40a7d733342138c48a5332cfc94c45198cbe146449753e98b0a3f967f285a09c071a1470153e78cb6149c092812313954f5e32f93d70a4e27ac0908b0e9bab1d6410182c51ba94f965d993e38d2a2ec29f0c2d3058a332a9efc20327bb0b1412053db88e20fd29ecc58524d14f5e32d8b230cb6197c5f8812714054f56322864903be145a9e9c65b06d24bcc66649f78cb6197c58c812113ed4f464fb8125139543a608f86850cbe43a228cc6450c92019c0358518a1d343a440c53cf862a09c41bc53cd8c0616542fb52e18cd64b82810d02126494f2e3d88720a1cf197c87353c984420d041898856a78f4c2c01753c5873a0ed2450c60d11414f0e02680aaa783158c1f884eea77f134c996433584720c5c19a4d2780ba017c0318d269e73122c2478f38a77b017407382c301754eee33b8eb78a123ada9dcc5550ac206529dbc68705754ed6455855d0a524ece02a84ee8a8313142a045498a920e229d8c10d0222153292fc4cb24bd091619482449b57)))) (q (q (q (ReplayFast.packedGroup 6 0x363a24fc01d0046071c06d839701b212846c940b1822635f40e9838d1f1a360c08a80b9003a008c01481c71b321fbc06d839701b2364c24f849d1b1e365c6c885b50a7e02c43e3876326fa1fc48ccc5db20be3612058c3971b26365c24e8d910a7e02c448fc79d0ad51fbe6cc81131afa074c7c68d8300c201e405c9415017640243ce875522f613e43f788b51b1d1fbe27c81131afa074c00e8023038e365c3f7891f0a7a14fc6c98d910962146a8bdc1c70291417e1c2828c9fb310fc1b893fc8cef31640e381490cee4e4205cc0b905823e360148ff48dc305047c6936681730b040158017003a008c0e38d8305a60b441628d991b16361c82f887d272635fc67a91b1254e02e4315917b087b316428540b99b2e360c1658d8505a636642f98d910bb60b446c591b106fe35f41b882c51b0e071c01182c120be4e4c67a801d10fa35fc7ec8d930172041429f83610dc21d9421f843d078a46646c7841302da36528d8cd83058a361c0e380230582417c1688d8b003a03641658d8500523e8418183a6a2f7045ca0c505f9b060b4c6cc84a51b22365c1658d8505a2362c05c80b7058204140148623051a0dc41bf8d7d0a7e0d8437087a10ad53f661698d99038e128482f4fcfa4560db2283c4a50bde46c210ac05d0a3e12341cb81c70d7e1dc47c78fd92316116c28d853d21de4bda109d22518b2084c10a85071b3208446c28415083e363467a929b22f6134c7e7851123154a6e24784a91b22398c7ec85dd07864fba912c02d081e4e0ca0484871b2236649128d83042236142ee841f082a33d46c6919907864fbc7c75225890e48927bac1cf1ee9489620f841519ea36348cc83c300723e3c4ab877304b21d7c6c0843b041617746c24e6785a614042da8e66a343123c16a90089fbf01ec1cb825f06523f7c37b89231b2d45466c590bb83ae40ee2df8d7aa05b05b46bf501384ba4d827ecc39709523644731848909551f9e17480fb20751f2e16e901288d705b46bf87cb1b0611ac8b68d868f970f0424c85b107f61d54031851f0f96361c07382631b02462c7ec8d8b270e16fc91c8d848f9705b48168d7e88d701cc67a8c591b0611ac12f82591b1236048d082b11ee511ae3068d830b6201cc67a81711b123de48d082d7051e4f346c287cb274e17746c6846b1b210b3e16781db039e362c6bf90c121750b3e24c82cf00f648948a885b50fcd454603d82cf0932018c1cb86c90eb6071c8a8522580c60e5c364875b038e16c48a8d41307fe35ec877c4f9029143061d883ad1afe05ac6c450b38bba186a75bc2cf265d1f9e92c8d828bdb019c6bd81591b1217b4830439781d203b475b41c7838e363c1cb841f19e90e5e1cb93968b9b10546c64397a82e071e8608d930b9a360c03081c709161f9c6bd81e703c6077c6c58d7d1b2e35fc168807901da402405d86bf0eaa1d0c3b8915119ea12ac87784fb1b2a42cc6cc929b0b62108c6c680391cc61b0c75f8239072d42ce8a890b2a36b00e46c650ef8b9a360c3f38d7b03ce362c16881c703c635f403c90c11b26077c6bf80ed1b2e018424590eea2a343046c9848b0fce35ec0f18d7d00f2071c2e68d8300c2077c6bf80ed03ce362c16880bb0f3a365c2168d9509f6247a3f3c7e71afe054c67a915123691f9e8608d93091617346c1807303ba078467a8d7d1b2e362c07485010fcd45468608d93091617346c184ff02ae35fc03981dd03c233d46be8d8b01d21f9a860d0c1085633d2860c429272d41a6146845906e243027b4c0eb01ce3ade6bf807319e917362e6915119e9173683480d318b248949cb8d9904a23da42e68eb6a0d341a4a0e8d7aa83f171c1265069a0d23664859d22519e941a683480c100323e0c8598cf52833054c6bd50b3841208446c28213283235fc0ee81e11afa0e2c6c58373216628766c28d811b0e0adc1488a1ca2a303040699150a83303040698ff5003208247c18cf5244a50646cc541d80e635fca0dc157236941a60699068a833360413190b31b0d4eee7fa8d828eaf13ec9b5856d0f3a1d5a912d225272f36548c5816d03be35fa912d397244a35fa9cbc0d318b2054c6bd93971b0609449dd8f68a72f50540a98d7b0836363c07281c700ba079c6c582d503c635f403c90090eaa4e5c94dc42325360fea9cbc5b5282d4896a0a80d303be07740f08d7b1afa365c6c58159272e36246c192250fce1404a0bc41b1b1d505624d8d96a72f054c6bf81591b1204d48c5805f01a64e5c912c0e701d2361c9128d92a82714041ff539783c2362c16a8d97093607746be8079038e034c364874528264e5c30c4397872e3612a09c0d31ef2361c31884291b2542ce06a80c101a6170c864862b04a642caa08d38700f63612a07c2a30611503607486c2a8173e0c67a5409894e103a9cbc5b104a13da69cb8ff496ff03fc7b4470b89120f0c21d4073883e363c5bf8d9900e6361c2f68d89085a3654385815d1af501ce039870b1af54fde2d882df1b0a017c91c87550b8e0ffc6c751e9a7ee35fa003c007001247a2733c2470d9e399a6efc6311bbd4c7e08a931ea80f33d4a02c0ff20c1500e0a99401828635ea9ffc4f90a023e1287fc1d903aa073c6bd8d7d21fe35fa7bac48d1ee91de620c8d928c2f1de430b53fd8bb60a329fbc1571b294e4e03280fb01b14da60e682c70d7d) (ReplayFast.packedGroup 6 0x16d4123800f07f50dce13d8d8f00c235ec082801d0046071c06d839701b2364c24e8d97123a36421b0c3610052093a1b0c0291fee16c46c585c30b7a09ec6c78d99093201846bd81d100f2017c05c8105005600a40588d871ed23fd49c386c10d8e035c6c286db0f3e0dcc0c1853d24a211648598d9085c30b6c1708d871b0a3da412e91ee855709748098003047d09ee0308d7b04f633d420d918a84f701cc20e91e883a71b3c70f40bb81b24e4ca0340b185b23e32030c0b9020a00ac62c8113022a045c6be8079016239bc0e98d9905ba0ba417182e71b0e362c6c28d831ed20dcc03082ab0176363c6cb85071b220d842498fee817702c40e98d9905ce360c1718d8501720b746c38061022635f41748d8b06e63da47378079020a09ec0c18ff3044a02ea13dc0170162030c0e98d9905ce360c16e8d8701723e0c67a80611ed239bc0898d7d00f214f413d86af0d8212442458d911b26404c7b791b484f714f405881d31b320b74174811502260b8c1c58d7d1b1636141b980170186361c1738d8306f6287410380b91f0633d406b802b0052402c3a5827704f60a3c2ed823108b216742d68d911b1a0f1421b803907b90dee12e940a8557074c6cc8117022a10f20e9c37b0dea02c40e98d8705b2360c03081131afa0b5c6c282071cde01e405c94150d8210fc6c7908b055601bc67a443f8162074c6c382d91b06018473781131afa01e405c837b282a1b041cb877886f7044c6be80b103a6361c16d8d8b05ae36141b982d91b06081c73780d701720414015900b0db609ec0c185db0bba14f422c8d9083a7074c6c18115022e00a433b824e83a7074c12e916d06f633d20e9cf691b2e126c0e98cf522520dee20f8d8e83a739bc03081131afa01e405c90090eaa1b1c7f181c703a6363c2da908b001e43bc20041d39cde044c6be807901721b0c01c85cc839310646c740b1822635f43668023003a071c0e980d9039235fc885843f1b322dfc6c38631091e144406d80b11b163e346c181131afa01e42e2837a839315bc6c7843f1b32072424787788393044c6be81c90b8a12546c8843f1b321444011801d038e074c06c80db1f1a360c030807901720414015802901761b1c7f9879f23de186c6c285db20d117162b78d8f092a36440898d7d00f202e42d893830a1a105420c841f1b2a365c6c68d93042a33d22b7c43f1b321444011801d038e074c06c80db1f1a360c0898d7d017216d424c85c4892b10fc6cc8511004600740e381d301b2036c7c68d83022635f405c84950ade363c2da85c58b8a35fc0e493808b8b036c039887f19e915be0e98117022a00ac62c856f0b8a103a2b7c43f1b321254011801d038e074c06c80db1f1a360c03081131afa01e405c84f91b2e075429f92f6887f1444011801d038e074c06c80db0162362c7c68d8300c2044c6be8079022e045405c8105005600a462c868b0cb2365c0ea86df1b22124c29f80bb0d923fcc3ce876506c215bc1b884f9087e0a346c291ef0b6218aa21fc5db0b2a10fca0483c51b1d1446011801d03a602c46c58f8d1b0614446c7841f083633d46ca825d1b0e21f48164511804600740e381d301b2036c0588d8b1f1a360c03081131afa01e405c8105005614446cc85b522da12646c3939310fa040c67a8d7f1b26097c0e48d8901761b1c35190cd1fe61e7c6c88371030614f430d85db08b114460158113022a045c0e98023003a071c06c8c591f1a360c28587ef01b602c46c580611afa01e405c868b0cb2365c0ea86c90eca14446c886df8bde1fc2288c3c50a7e10fc2ed862a83a702c46c58f8d1b0601840898d7d00f2045405c84870e0e074c28886df1b1e247c6c2916d1b0e0aac67a825f1b120e2486646df8a223e346c1870703a6361410384870162362c03081131afa01e405c81050946129c6cb8d911b32075429f85dd0d921b7c3b283710fea488c67a825f04ba36248668d868a233e346c1870703a636140898d7d022e1f1c6c784a3094e365c2a98d911b32075429f85dd0a222a2a3e3cf8d1b061c1c0e98d85090e01840898d7d00f202e43e3891f9b3212946cb8d9103aa14fc48f80ba8f8f121c0898d7d0172365c2da81d523dd1c1e1cb84b51b25074e0898d7d0d9a121c06280b11b163e346c18061022635f403c80b901761b1c80486c91fe63f8c3aa876503a6366438384a31b1e16d43e3800f0782422c6c6916d1b0e109c18690c119e91f1e24383fa8e0f044c6be80790172121c7c68d8300c202ec7f9810500523644288828d06e20d846cb45119b22121c03c80b900c21b243b285db0a2214fc6cb4511890e10fc1e283c30b9a363a0e9c487020a00a425384a51b1e365c6c8853f06c20f147ec40b19f1a360c03081131afa01e408a80b9020a00a41c681d30162127c3e38ff30a22121c25384a50d92363c6cb8d910eca14fc1b083c506e6466421f45118162045c08a8c590a1602c424f81131afa01e405c81d31f1a360c030802b022a045c3f786c90eca1f1c7f9838d020a00a462c8d970e0e364429f836106e6361482f85f10bb6196421f83c51b1e1444a0447079afa1c1c3f8c45908a615642a6470780c2176c2f987071b091fbe62c8d97092e124c6c78d910a0f502428393268f8f02c424f81131afa074c7c68d8300c201e405c80bb0ec7365c24684970ef2)) (q (ReplayFast.packedGroup 6 0x21443182491b21092e6c2807b072e01cc67a805d05ba0b6c6cc8d8b22a24682124c5bb0b8217f46cc85dd10c908561228d868397361c20c816b816205ac6c78059038e364c1248d9104963614041905b20b2360c17080671af601cc67a81cb0d460b446c583ad0762213a0e5c1cb03ae0852125cd8f00b201cc67a8d930492364415382cf1b060b2c125903b0d450b3e0b581c700d20b6444442a7849236446c78d93054e408c6c142a780b201cc67a904d0ea6402c10382cb0d4641b46cc91511d6e0b6c7f542499b1e364c245807319ea0e5c0b5805900ba001c0e3808520b2360c12482e11b0a0c3483682db1b32362c8a892390eaa1bdc1ff87dd09f209de1988f84849305ac0e3808520b2360c6c7807319ea09246cc82dd0bda0362125c48b00e633d41cb805d05963acc12f8d89075a362c8a8833124721bdc70f424980e633d400381c705a60a9c12f8d890766091a122c2d7281d05ae6c780d704920c3482a848700b201cc67a824b1b0609146bf80e50162364c1678d99094a09dc6cb8d910eaa01f4491816b1b160eb46c442cf80e633d416982a704b236041518d85059e365a122c3a900e633d41d983b11b12362c12f82d10652091437c87431b2e076c1ca42a780e633d41cb887e84ef01cc67a80b1094a0dec6c9424ba0aa1a1c9c38fd7057909266c780d708120c2424380d700e633d402e8007038e0a3c21f830d054e0ac46c28d8100f6081412c82651b0636247bc83ad1afe07146c580e5039a0b34363925904961c341248277080110fe62c8688881301646c7807319ea31640588d93081243242528d91209a1d6c35a928d006e43146c04409890e363c0398cf500b202c46c983970d3e443462c8d992116360c6cb82cf1f5a361210ac43f1b15016624f8d8300b241b46cc85b5042a363a170c2d70619085624f8d8300b241b46cc82d3038e01ac20c8d9305c2416c6c28d9700f60852170c4a31b2e364403e821480b3127c6c1805921920c246cc82db05ae16d46c78d851b1601cc67a84190836364c6ca848f1fbe05b46c483b31afd016624f8d830b6202c46c982e11b1e01646c2807b0596100e6cb8215882a363420d8d9500e633d487f821480b310540358073000e071c151905b00b2100c20492251f150b8624f8d83016216c46cb82e10bb201cc2838cf485c3364c2458397051e01cc67a8007038e16741138d810b5a0a8c6c68d85078201ec8608d8b05c2248a283d0c112d9089e12c8203006e4a3411386f10d65127e2d892588487090c24ac037200110fe1d88d7e85ff0a4417f407380e635fc20e941b1af510f63aa90b507f1107600381c7028510060c98d7c8717122c84a43619b1e360c1628063072e121c00381c71dc236642528d911b2e01f41e2836086e736642528d911b2e0f1403e8063072e121c00381c7042236141618361a1fe4024170c75527fe0fe213dc27b094e084e109941e84f709ec0e38dda851b0e5c17282df05ce362c6c28d9903ae01ec8d0427b800e071c07f8247a80635fa112c0070fa2462a0e9c007038e050c8c540bb85923da49298d8322da21fa05cc5910b5d02c605884291b2902c62158cf5205a10a46ca807319ea001c28f9075231501860e791ae8047040c3e5400784f6363c1128d970052001c6c18ff71b16001c6c180b11b0e3da40308d7b03b209ec6c785010052093c9fb8ff4800f01846bd80070662091c6c540078176361c13d8d8f004636642da81d300c235ec0ec8501017204141b980071ff5091e05d8d87004601846bd832d1b120eb47e741d384f6363c0308d7b020a0b5c16d8d851b160cc40e990a4804702ec6c380611af6076413d8d8f0a02008c6be80b9020a071c16e849f048e3fec14683311afe362c1d880ff074e062c0ff4247804635f4015802900f601f46c282471b210a3605d8d8705ba127c0308d7b03b209ec6c78501017204147fd815327120cc467a87e71b1502ee0308d7b0176507467a41838be63ab205dcf6900c235ec0ec827b1b1e14040118d7d017200ac014825d017616d46cc818300f601f46c28d9105c6091e25285f3051a064422c418380c235ec05c81d902b2362413d8d8f0a0204147fd815323160cc46bf8d8b075e40a205dd11b26fe1002011c247030636640308d7b003a008c0e382dd093e02ec0c18d9900c235ec0e8807904f6363c02f80b9090e12943648d911b2e1d6c1e2850107f1091e6c38f6900c235ec0e880b900f2017c12386c90f42365c13d8d8f00c235ec28081d10ad9091e13d82251b1d060e1b08d8300c235ec0e8827b1b1e02e42da849903060e2c6c38f692252091c67a833105c2362a1c5c18304f6363c1b08d8300c235ec16b82db1b0a362c10383311cce365a0c1c27b1b1e0d846c185b500c235ec082801d0046071c0c180db072e3da41b980d91b26361c198832d093a362c6c48d971b220eb485187da830709ec6c7849906c2360c2da80611af6074403c805f01721b1c3648fe30eb6091c0c18d8722da422c007813f0801060e0308d7b06c2360c123832d1b120cc46c5827b1b1e12640e880b900f2017c364875b0d8e1e7c36086db0b6a041401581c7075a0e9c1b8861b0306176c29e924719ea0c3486f80c51b2611641bdd04d1b21091e13d8d8f093201846bd81d1017201e402f86c90eb61b1c7f183611b06) (ReplayFast.packedGroup 6 0x36bc59b46f1966a07f436fc69915fd0d568e487828693168c46786c6867f0cfc5808b3906922bb219fc33f16a60d545c1433f867e0d145e846d3a1a24d4a283c21d043e2cb214ac507052a3682367d1171b8d1b3612882e507051b1e18a83248d570884351d26d064d1a7e76c8e8102a6355233bc43711c2177a321c58524dd186e3008f6a817317fc05c461184ce35622f6c3170fad177601f83db0e9e02422e6c2230f4e1c8c35585a28b8b0f5c27145bf8036166c7d18019025116f62c286690c85138e18a84e282d716440de8605017223ac105804f055205aa2ddc5c326ed15be33985198c4e1a32288c54b0331141e04382951cee0a5c74544a38186431a24fce2102460484589449381e602a2243c6730d2111ae84b8690887f146c217841d893a1142204c4932305100e0e0804d037d1006029804f03850fde13892b0872f0a0c87490b9219d0e5619a851925c10e4630190a686f704340ca4373809a46921b0c10d03ba065217fc0f305bf013405242cf82420d0c0ba86d311610aae1109282854f17ec15e84a51f0d0a363228f7c84f709ec1468d3b04b23b5a146c26304aa34e213dced11a6e097476742778c060a0c15e424b8f4e1c8c68a85a28493088442b42478c120afa11fc52f0a2908961128123024a2722112c9f502422c5a10aca1702422ce20b2c4b71efd053e0a78e071d2e0594694414f829e345c0ac8e52829f053c0a68d70816345ac05882151c02059c691421582b60544689416f82de3502109c3e51c4d074e30385ae8397148487941c98a4a19ea0e3c603050617ea0dec44721a505ae05180c301ee3e6c143415d8c124c72058d23b02ba05c49244085891a076c35f407385d2468a02cc1e50379002607690dc800f18048824005883a35ec0398cf520c2001c00280ff217a361a003c763083a35ec0398cf502a635fc00381591b120ebc814918a800f10746bd800500e633d402c800501b601cc67a805d083a35ec6c581d70012402437b86bf0d5a001c6c183310555001e20e8d7b1b16075c0398cf500ba001406d80090d7e1ab40618007038e500c6bf8835010a3602004cd8b083a35ec00280c3017e001c03d807d001236146c880b11b02082c6f18d8d039205ac3568ff1039620d46c141cb866208fa0e4c005018601cc67a825d277505ae002807319ea001c0e380bb2216091a058c41d1af6362c0398cf504c650446c18331108102163b3800480b350146c3400580b202148bd8059000a02160e58d7a800b02146c580051b1e01cc67a850d0449021685d80598162364c3b180051b1e01ac02c80851b060b140398cf504ba3da400381c702d636140e48d8d007202ec36186ad00fa00247f88d91047e128c8be837a8393001420a8d8e82d71d8c02c80851b060b140398cf51ed2017403d900900e633d402c80851b0609740588d930d6202ec6c680051b1e104c0e940bb80724a32058c1c9000b02c41fb8059010a360c162807319ea09747b481c70e320d842458d990176361404182e301b2019c6bd81cb0ff2000e02e90090d86001437b8003027e08fa05dc0851b0601cc67a80590e3236641fb83610176362c174816b039635ec86c80811a89072e0ec8d9682d702146c1820700f6122c0398cf500b20b1412e8f6900ba001c0e39009000a1bdc27c823f027e3e1205dc0851b06081c03d848b00e633d402c82c504ba3da402e8007038e42ec80480050dee13e413b823e810b01cc67a80591ed2021416082e71b320b7c6c282e51b1605ac6c082090176364c03d84031b1e072c6c6807319ea01647b4808505820b9c6cc82df1b0a0b946c5816b1b0202ec6c983c124a601cc67a805d000e071c2d887d302861d541468d7a817702141728d8b05be36141738d99058201647b4807319ea05ac6c0821304ce362420c84290842363c6ca8d8d08d602ea109c2df1b0a01ec1728d8b05ce36641608f6900e633d420c84211b1e363424c803921761b0a0b5c07b00ba00dc1318291040a01c435686b30e0a1c748ba902f02d60bf41c886110d7d072e02b85ad0465021604280b18162364a042c059010a363c24581cb0b62170c6cc82c90c621d7430c41cb810a363c02c82eb00e633d40e391b71b0200dc131928d0d661c74839824d06e6376a0b5c2c305fd02162e382130b8e071c2538dda80b301cc67a8d8702d6072c6c980591b060b642e3827a80b3072c6c98d8702d601ac0e3824b00b2123c2448d991b220b7404280d880b3092c0398cf50492097c6c48d8702d601ac0e380591b320b7483680d902e60eb495540599b0e016410a8d850596072c6c9839700e633d402e82a700f6402437b8e1f049605ac0358007038e0b3c6c8808501b20b6c1bdcd8b06625002167cd8700b208546c282cb0396364c1cb807319ea0174153807b0d921d1485942a780e633d4124825f1b12361c85f9150849708546c28207059601cc67a81cb1b260e5c6c3816b00ba035c24384a3094e365c6c88d9921fe01ec363870d208e3ada10ac07319ea092412c82151b0109260e58d93072e361c0b5806b00b2071c124905b042a121c25184a71b02365c6c88d99040601f48a182d31fc60a9c3f942498396364c1cb8d8702d601ac02c807319ea01740e38d8500f60b2c37d86f71fc6092c12480d9090e1b1c6cb82a78b7e39946bd42499b0a))) (q (q (ReplayFast.packedGroup 6 0x19402d81091aa634bc67f91f705f20bc403c81d120f21adc6ab86be8213033c59d8917019a225c6ff9027017e07fc0dc81b1033a241c0358065110a09546b28d3109fe042411c833106da358c2ea9191129d042608481d100ca01ac6b28917028205fc37086cb0da20dc4319900b0db61d6c0c088b50a7a35ac7aa8ec50bb633f46cb8d5e910b033c59d8917019a225c8138907017e07fc19980651a8e0bec179836d00ca01ac6a585d5262222144be823b0b6a35426ffc917019e019c03291fb1bfe409c7d18255240937fe0b3815b04b237e244bcb3b120e033c033801f1f52409c44b8fa302ce056c6ff4fa380ce01949004897803e241c48b8fa923f6033405f8b3b03fe158419982fb112e26542ea9210912f0ccc48b82fb0a4a149c90788971281346e7d189069677241c0338065003e3f247d48b3b1a353f2690d891700d2019c0328fad84f64e840b6815726c6095468f4fa9a2223e8e2eb836e8043157c0104f9b80d2019c9cf8e8e9f33245c0348f8d02b63bec12c8f049f1b01a40338e7904b239fa6e7ccfd1b9e056c14a4f8b9fe21ab48094d5d8a7a11426abc06b00d201946ae84971aad21c62ea88709ee719743038f729a37019c0328df71a3605446854d7780d201946bb8d5a9f0f01a4032826304aa356a749d1ab064139c61998d3f8d2e2652123c0a1048d349603480650026007c6b48f0504b247cc77d491786661a64434490f80d6019c7498e9909f63a6a485c1251b71241e1998697104a469a481ce711ad9231e12d8d4682ab39c469281551a7d0cce19988c7122d0cce1998824918f1a54487435587ae0d5243dc55d10f5211e2ae85788667243c34a8917108e0ccc2eb890686673e1c48585850d2a245c2998903245618344b6838d067a231c09f92e104720cca7c3c6950baa245a7c2c06b00d23b2e2ca861d1d95163608f84f68b17162c2c64f798a423e627b7c2631ab53dae32c838127353da6252868c9dc34dd44b64edb8aca13da714c12327a936f622f829a912b36f444a4dc59b8a068c0d08e289b8b00140cf8dc49a130204684411d8c92192c08e4dbd9b7a06940cf8da89daf1a142bc4ed19da237c40778de69da303840718f2e9d9f1c5c7904ec9811a001248dc91312352f1e5e3869918693ade24c83fe8c33123c16486310c313ace17982fb15b93a9e244845f095640940494ea38d2a2f1274bd1c50f561fa49134e8b8a6a39de2ae84f69cdf3d5c27a4e1f8782387a733c5c30d1d388634a8a629c3f018c24c90069c2b3d4c3188f309c0f1a545d24dfd8c1205926efcaa3145a0bdc5324ddb87920f9c9b284529b8f123c8374daf9b8e4fb42d74da1a5fe1a3a6ccc1c7094a44d26cbc207059609e26cac6030b320a042fb4d9382b63b6a6c8c071106a00d40024d8f8506423211ec4a504793636430910f21e1362e03c906a9b1312240768061212534f62ec841b1ef50df60f2837d1a79361e81c867a9b0b0e741c14d8380ca011c9e34d8189a6145a5aecb5d0a46149c5b64b5d96ba14945b24d7f891e377a6becea7000935ee03d82c320113566111850290cb219482e93669a8b0f5c8c4926e9a8313140be86769a77031406a81fe9a6f13440944d29a782194c89d43ab82fa407439087290e6a1ba480d83ab1f99348e8eb8fc49a2f147c0928afe9a2b18748824cfb83c2435258fc0e3163d33d62c492e098b30f9c05c4b7f894a11425b0c1e108d52cee6fb81631a0d2cde13793cc966b08842714adf95be27340938b3a963f117c58f4af18242048c5784b258996457a58fc4890de52c5634686f98d2215e437c857a961307a42bd4b038d322e8257fd1bf1f892bce53a8b0295d74f4409181211631287669e8fa90325092618a8248938f2e2c491c9df024e2bd2490c4150b5d0b3616882cd1e010936129824d05ce4d9248fc9ef0a9524768eb832491c3134c8ae86750d2242ac0f28d3c8a2314442a846f982021be245bc497282522ce03d93bc911315548d6486d8c0a248204cc59d013121962488cfa90c7117438547458aba1d12146c55f0519218624590b6909f15545b0483580664eb23fcc4fb26d51fd62af8dfc8fe7155c43042ff83720bfa1b0c1b106c11fc626593b48337078c0cd47ef873e3b223f3c15126651f76117823304164eda3edc0f322251f2e07992308f8f014c7e44783825204b402a91588ef3157c2c0476785c617cc89747658aba14dc2bc447f8abe181425b83e708fd0e3e172825086ab16142908354868f0d1c1c7874a8e930e347e1458d8b0a16343a4476383ee0ef219ac66b06690d561aa8f988ebb1c4c150474b862e3f0a3a2c53709e11d0e2b08fb28e33047c9754707827e148c70447058ac2499a09cc13d02721f7a36fc58525c106d60da92a90a762cda0dacb35116622dc0da8dc10af615e438286f924561b7a382cb3512da1b7a37cc4a100e51bd6292928a836b2cd40da857f0dbe2d4491584a125f51bc686a807320a506d62aa855f166a06d495b86df8d2a2cda0dac55d0ac204b44e38b1502461bc42ba81e9166a157c5848555164a1bd404380a5002e06d437c90f90dbd1be626189c715e605f44368e1708ba385237ac55d0ac204b44e38b15024615d40f48555164a130c59a855f1612398c27387870dd63f345798aeb0d322bfc89590f903ea4b1c3378ea3163e) (ReplayFast.packedGroup 6 0x25361ce92ab1171252e0be92d0928f1e943dc92e6928319cc895492f8c0243b2494c4c527b11be637c868c923b1574266914f1fc24dea48bc69303c20e9a487c1df0291241e69d862a91fb0ebc4b648f9a4263b540ad8e6a90cb14fc43248e387621a4246ec8dd11c6117c22e8dec91c73cf42318dee91bb37c47a484611e7d235e832887c91ab18ac34948cda66e1a4228cc36b12fd070e33a8518821304240e148c986d60ef245fc36b1ff122e633786f92455016623580590d2122d6451880901b203dc8814013802639ba457c0131a111be600986f88f8f004c3e346f180261bc2369c0130da5228e009894a912f004c6f140238026008a039c01300e5224e00992989123004c9a9488d80264af2442c013167d21f6009935090e3004c7df486980262dba42fc0131ff921660098a3087a3004c1e8439980260e62429c01325e912c600984b0907f004c4484837802623f2417c01310f920a600991189013004c89340d980260362401c0131eb500be009802e8ffb004c7ab47eb8c1a0e3487d47cf8f761eca3b6c0130cde14c458a423b847644d23b2cf7d0c3602623b1d37b2576153a383c78527a9046e08d854e8dc3004c43b80231ff11b6e9398bcc8da3004c339856f26a51b2e30490a68d6f233c8e345ef923a49da2f5c38d2035172e2ca93488b3f159c9b7458d824a0d0c57f4447888e4712299c12d18d512a66c387e30b3e452a234c60901420af2223cecf0f5d10d618b86670f5110ce21b88ee87b7004c34883a126a62cfc3b143d980523b321eac17d011a06b2199c64f21a24cb217dc67324390be61419285038d02ae055834d009e02e2178c559088e06f49cc854e85c31554329864d0a9617bc34642cb8476196214ac31b025108ee00985ca8463004c8f08b14840f140497b41a78c3a4d7a0bcc6250d1d0516895864f0aaa26d42a5413b8ce6121c346838d0c1a0dd431f85e0827318746cd4109a67e0712068c6051efd033e17f81b9025204b40888732819b0dfc0cb40bf8a023632037c0ff05c101a698f814480cf0f041ed406584aa3112020cd131a6634146b68d6f008235d202dc6030bed008629381231a89007e71d8d1104b238ba009d1550025007604682a08027007c010869500b6255403285250a6a0424033801d002622e403481fb105204a40908e09027e2372034c8db00cb007c010869511ba042400f80210d2a016c4aa863900d207ec4a0852100ce019400e813f00de48d40b791ff1a564604904886880df10a4037406992821484034406f803e008434a805b12aa25042908639021201bc0fd806980d220a2037c01f00421a5402d89550afa250406680bf00ce007400993b90ac2157c414812b014a2374091813f23cd01a63f58e2880b714bc8c3401f904a14cc00f853b0baa01a402d88a3115e20dc449823900dd01a609d892f00de232202dc01f021214cc2ea853b00260074097806700ca049402d88cd24b6148c18992351a3220fc1d9825d1a49016e03491fb1c89007e2ae85d70a7217540d380cf017e019c0328013003e08cc02d894f11ae217c4b488af00de4f24110813f12f234741c8825d06123e3202dc55d0bae14e402d81a701a22164429883f106e1614334831324d23f9439083d30b1a0c82068c1090aba175c29c805b034e034446a88930b0a0aac08f81211d1620242108fb281a308e4037894d23f2228a037c10900d2019c00e8013027e3a248fd806f00d2019c032813f242a347a02dc4bf00b6216a037c1fb0251016e21087648043008429a80210a5e256c4a3805b0f0e1cac45f812506420c4c471405b913622fa010c021230e256a010c02100b501ae2ff868880b7042406880cf017e019c00e80130e0a238c02d84b7014a01ac32f855d0af604fc48783b30d120ebc34986910476193c446924b208618ac2f5829480d720bc47189470a46019c00e8013027e048c0958e0880b70424382882f00ce0074009887b128e04ac0918706804301ac02d85d30af221ec010405b9f0a26344ca806b0ba625cc2c3842110e212dc49484a90ce6016c1eb89471d16047c178405b8b0e1ff4084805b0b421a34382869122561e943d687a711c61834417838d11f21cd43b687cf11de3fb48f884690c6a10cc21a82c304ea0224045817880d710a44ca8535128e14bc4ad84c10a3e3e144c687fd019e02fc035806900ce019402d8013003e21c42e9842312e6161c8fa927107aa0f6449482f9061222341438231043e0bd477c8d471dea3b9473c8eed00de122c165820702710be629a871f10060bc615588be82ff155c8a4410986661a6448381090cfe39c2084c917120e0ccc06780cd017e019c0328013003e04240bf8fa9246a07fc81382f105f6346c11882f90d6e1754988897d047635da35bc109003e241c48b817f1f52019403392350666033c81382f105f634fa17cc109003e241c48b817f1f52033c0338065246a409c17880691f3609740a68e4485e3019c0328d6903034ba4725417f8212245c032817f1a9e3e1c90d8d6882ff05fc48b825d24363e620bfc109122e033c03491ff1dd6409c7c38f048213245c0678b3b112e409c0848f9904ba098c8fb4109819e2cec48b8897204e01a40338065021234840a0cd1f04aa3472084c0cf1676245c06688971bfe409c05f81ff037206c40ce833300d2)) (q (ReplayFast.packedGroup 6 0x2c0e26990aa8a232c0c5c34305860a1a4a099c51108a60354099854c9edf3dbc5f44e118bf617d4312919c9b6334fc1e490ae979736c470880048e6f1a645e546c58e6e1cba11ac6c5046a1a3a7f5c1e10d213e862c2840482f30a147d081789fc7065c0f286909fc32b7434c8abc8897112c31185f486e70b7c1b980c51f8d3f7e21384ee92b314944ac4fd997c2305c0e58bfc8b6f16142db4dab87ae4fa25c2c6951709204e33a88131b5611aa717c6950d2e14945dc42f190b614d471742e185c225ec178907a9ddf18047af440587ae3bbc937423f880a08fa748ce9101b13b3676692209a9715dc6a54fd7a2ca168a778cef105713f3e2aa911c9f9b170c2fb4fc98b4e459c1eb8be09f8f103c2174fbf8cea4342222c44521a53dbe1eb8c048817102c2ca92508a3b145c20d851c9e7716241ca4f178d2a26ba782c69514551aa6354922699f326bc34a89b0912b225467c4e63a40e09648fe4e5fa0a612843fd4e5d9cc6397c72e4d0d9a1a09546874efb875e4352169c25905a539c643e8e70912b225412c8d029d334e1c2dd936482e31a5477c415982b23c440ad8e8082b305c40ac8e889be3503436180dd1be135e630e85ca9a9f03fc99e43cd8c3a4d92196c3cd0a150cae1958d791a9e097477d432b9e0a3dbc7754181865609740c0432b9c8a053474440bf852602fa194c32b06523cec74c4329865a0ca474e432b86563c5a772c8e30af50a8e34a8b5884cf0a8c964425f84ce099412f8ee49f6700d401980049f5318148764fa3a6ea1a427ceca71086e2a3a6a2ca47027e29ca223c2f5088d1d8e2aa876295870b74315452d8ce615bc71d869110e2160222cc55d0a76132c338852d082a144a1f8c12307c716146a24013a45a4eac1f885630c0a0f8c824804f00262b0c05180c501ee11647ce4f71941605f46104ea38aaa15ea409c4d3102538a631e84e6857b148436d4083810601fc15e4913922635fa6d9cdb30f5d38663398b019ad61962564c5870b4247643504abb8b0e3f924f1c3f102fd211e25b88468b930f5c2194135826a172437ac6970a4e4f8a2e4c697026a149434a881b177104d609a8f70869f0884932413596a61a5434b8abb1d461974333834f0cf61f8439687e30efe278c37a8bb11c52048c70c84e517722f0425f86410cea2b248298d6b026a172428e46f58cf20db42ae853524be35dc37a4abb8d2e199c1a7867b0fc61c8c7d1869514c62aec93a8b009f473a8c7cdc65d0c0e4b727ccc24700de11a2751c6971d46199c1a7867b0fc61e9c8e28e21044229d219bc24f11e104d609a92a3066d2d4e34b869516a52b2634a89e31592414c3fd8e19094234ec46c8bc09f1b15846f74f87894620a27c2c03912ad3cde0a38149022a49e2451d1e1114537be33a8f369b8f15546f74d7f8cea1be246bc39d11ad1d962b3876481df03bc6e3456d891a15b20f7c0ed03dd35ae3288d6a91970d0c46540cd83ca0332153c2a70bed0e563358394802301740084d11859235fa075c0eb26d100260e780088adb073c2b64757892e1d5a121c25904852426301890890ff34449d742d385a621fa0f7c1cf03dd3dfe12e924e911b4aac4464b3f8d2a2cfa7adc6951d9935ae32b8d6b26f53d5e258857c96c32d843484f558c9e216a7a4c1fb0ac24d0c08681c09e7f14d43824cfd818233f237ac6f51771228e2b78d9b0c52228a77cc34f1df13cf6086812e9e6f14bc37c4ef986c6294a37ac34f0de935de0a3937909a2492a444c14926ea077c1db43df8a6a45648ad84cd111235dc1ef84529deb14bc76a4eed8a4e2d8a76ad0d5075e15fa767d3030cb13b36292852717dd3b1633982309c4b12d471287fa9d53049c9ea4e798a422802738d357077139be2928b209cd704343c14e3b897a1b42717c64f0df11fee86a87fb20a5389625e840d21aa414c29790870a2938561898b4087db0fb402984f69b57079c3484d039c4a36ac6818ea892d3162421b89689bc7198c6f14dff86b60d3c5174def83ea15f26f6c053005d25a618b89689bc719943338b68923f155448f4d199a320ae2274c12709d1247e326891e9b5b03cc15d4d97871a14626bbc551229d35b630490ec9ad70df43484d698cba35963028f5e9ac71a5c5314d5f919a06242354d57825a00126a8d0d50fea21f23a1c743211e4d0a383d355024e1c1c394491f8ca6247c3464d4ba2a6474a6a3d4090d192e1634b8b8496771a5459d4d3fa6ca42bc31184509a634c2c0954d2f809e014c0e24d2b961606d421b8b269a4b40ac2c084bd201d348653b85211505347612993210bed28c68b88a309a37030c0524d19a3760aea5f5c5250a4e2faa688c5270a4a2fb2684c5550d11341600b80a699fb07c42ad818911e5154626685570a231444086855098d71d5491c4bcd85aa0b2479b4bc5857225e415d44f1a76613c25b7c69717712cfe34b8b0096771a5c4f1494b92964072118c55504612c9634a8697178911262a5884f10ee112422690f6962b18a431380d89463042c36c45ef8982049c2f749959c2a3d324c6c4c325fa4072310c529164906a69ca81a8888f087c223461f8c3e188406c497d82fa3e9a4aac27112a925e6027823292e71e3c7ae496984e2179221ac17d098a3d742c384350f1d256e189850292ab10dc262817d1f8e151a4a7cdad0a8d) (ReplayFast.packedGroup 6 0x3084618927d0b12250461649ed85061da23f0c39d0d25141e0be8af48043141c6f5802716b219cc01087e1156a197c2ae89ed1fc63c142e682230fc61a549138a59135e29bc546851f011a05f42c08da8956b3c14111869514ee29642e28a6e8fc319cc28382210d2a18e43f0855d10362ad42e687e3244e147c37c4ab5956a2b3c2928d868fc3141c33c869504421f842e687e3244e147c55f8ecc97172e3c2908b8a957f15bc86a88d710e212f42bf47e1957e2ad42e28ac6804337cc5ac86731bd619e42838e79043e008432f89ed0fc23f8c34a8af5139205f41b58eb480431a5458589c900422c5a73cc695155537fe18983151485256e111895a9be71a5451f4deb8cf20e7419b90591bd5141e19b8d731b9219e46f58ab120461a5456a8c3117ba282c5bb850724ea09c4046907e9bd70e740a2929f1b9641140ca8029002e00ac950888c9bd314842608edc9b970dac9e24dc982722d626b9c69516591126406856108923a42682c65f1a0927fe29289fe9a0b180c8b04cf584422aaa5f7c8cb133649925e9c22112b50c7618e83ce96b30cdc5a0c6790bb12ae634a82249567088c5144a0f81c63a9a4e1c191247d17d619985f4931b049c7494945884e16ba491c42303a52426682884491e707ec2b088f290b34c2c6d7484583f615847a48dea907f108c9ce44e98cba1a2225ac3ef07c221620e1c1c311210d8e2ff8362866f0cdc7cd84e9096a04d2409c51f0e0912d625a83368e332b8438c8fc48fc31a5459345ed8d2a2c2a2a1c695162d13a62ff833706c7197496e4337866e37fc1b18336872b049c4a28df30cf50cde19b8695072a2d8c57689db09a3049c31c8eed0cf61f8c391877f1bd10e5619b869509d2204c32e84d114ee2c5c5e985430c0e34245f98ff3072a174c5fe43958626300433382390b120e545f784c50bda49a49804395a58e414c86a90290c1a0e341ca45ed898a1f5c871872f200d150e4fa8c01158e49d4046821d0e4e1c4c14f826f04e22e2c4a0929f028a361446a934e89a31a542688a3f09d206d440986670a4e19ec3f187e90efe1ed42e98b310b1233d430690531642242426093d5028a17b449144d189d21a54268866726e61cac3f6884489a3284c4e489af0a8626e429384d08a87272418986670cba181c6848a050986174c50782390b12418c934860d0fc2414c73c922689d305c405c83d30bfe0cdc32e84e90d2a2bb44ed8b63024e150c13b8d09168226345b845438d2a13a405c833715da2d8c4ed812716b2294c211842107a6204c0558ab3043a02344e18dcb0a423b545b544e98d2a199c05c84150846174c1f783d30bfe16446d283370cba35cc27482771de234241378281107e150c55c8db509aa2804290934d0cf536d609392fd26e52ae625f8ecf1571150e189866717fa29dc4fa8b8b17e608e426a817d17de41bc26287390e7a1f9439887930cf60ce427e854289d335cc34a80b90846174c21083d31d320cdc40980ab1b6a13a44d789b9141e134410e82390a423b9c76a8a0089d30c4c29384e89b6b2ff453b8bd3158e27d411c821d011a37226b9c6950172105421183ef07a617fc2c88da5066e19744e48b171ae609dc7788d0915ea09bc1408b27107e05f426a906f16421ce43c08f789ae72c2c4e480ab155602346b9489d94ee4dcc4d7475d8eba1c9a268c667113a49d219bc8130d2a0fac8a285350172216c31c811f097e193c26885d31b6a0cdc2ae8ee4866f19e477c836b0252006402383369b6b294c51f8a9b153e0c4c6da858921313bfe18a8b409bd322c41908de916c535ce09682250009358e7e5922692131e345988b2716422bb46958589098a4acc2f68af4902704d405c83e710250a9e14182a6902704d405c8d6304ee41cc484851f1ae6204c5d44d73826a02e420a89090a3e358c2c88da50cba36c4140883f1ae6135626a8ece9ae724248398ba8921304d46b186791ae509de484805104ed35ce14780b90b3a108c210842706ce4bcc74c8eff1e223d341138d729d9f19d47674d638cf24bcc09a867906ce3a648348d62a0e73fec09a506fa2620de418b8aeca0d71c1421488768c6f4a841d683828043008429386370db541a605c8427060e23c26cec08d1b393ace14082a69bbf3acc6ef506589621212064c0bd01920c3483e417982f20a2a830cd690bb136ee3028dbaa0bb36948234f599fd241c415d4581892649342c04ebd9eb23af428b505b89421a4a82cc2fb0bb141568238692945b26c4538808d1459412633985d8a07304e42ec4eb39d662f447599038928f251c8e2440188024b02823c6250c46036225ac80d03f621dc71d84bd096a39c446b90170d26189418447eb866a1fac36f5043873e4d6281dc4370f9d40e617a8abc9ac71a546b1502f86f2448470cc26f13f310c485749ed899a247c70c49eb93f227ac26289ec908f14d4423440b8a6a14b2203c407081540b62c3858915211f3e47387cf25c51a86350877d104527ce26189f298771a5453b47378e6e30ea4fcc4c3098227e2814c6951715409634a8b62a0471a545cb500789fa0ce2800d00116da19a45be50018cd619b460c49e38d2a2fe2009c9e300253ff6568808d17b13fee1f580b89feb0e840c948d581a603541d088d49fe7300421b8bd28fdf1fbc8ce4fefa1220d1a7f6c5870d41))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a40e0827d0502437c086830d0902388c24244458506363c222882f11190abe0b882ae8db741141dd42af855e464c1254667901a07ec43b87f50da212cc73842af8b3a150c010824b0cf20abc87382b1117d0abe125859d0a86008433c82ae8ccb00b47d74399a5b20e62157c1fb0ac20dac99a82af1ff1198e823920287a30f441c4462791e624247e845ed884210a42774543845e0082125c171049512a62ac9262849712a40e4824b026a2cec2af892f0d2e1a545d883950a3e244c5d444a9967e092e0e4884704960724254824b073a4aac0e488570392092c1ce814525561b6a125c24b0a86189c33193c90bda30ea331d025072a1a5477646278a86092c31393c91e2d189e34a89da8a87189c0e4855f0c12092c2c38665239e198c2a186670d2a2bd43708b208ccb1a545764627804e072442b81c90abe009c12585870bb6199491386270fc61eec3fa86d111aa046c21884410bbe21f440f46e1862e37a2331c55f1afe354428f8e050c4d092e0e486630c1243b4331824b039212a6146912a8497198c370824b039218242af91cf0d2a30045098b9d0e0e0e5460d851f1afd092e4c681c9125a262c34a863909c612a47ad9227072a1f8c5b1872304962272254c9f513be28042908de90952489a1efc6090abe24b4344864b0c8e0f7a370c6e1036926361ce89ec8dc3072449686e093173efc6a846638392211c33147e98b062ac2331c1c90fd22634331839d255622f433289b7072a2b12331c98d0392198c34a892d131526363f481c9036a22f62af90810c8a44aa3f4c1c9004e1fa442bc6630cca1a5456383951371198e0e4855f0b9a1f8c31c86630cf51fa601381c9036a1b8617086db8c4e19962af86638a3e35fc7ad46278d2a13969138b17164e1f8c261877f044a13922f6c527072913467b1885a87bf0a0c8998d9922ee0e620e4c59d03910a8e015819483930f7c0e484d10bda188410d82a306261a5442b8be489a304e41ef81c909a217b61a282a289a3188410d82a30626140c34a8be087bf17b40e4c69703920af633c9039026907260b881c9057a188410d86950cf2134432f855d045e341434482b11b960f7c271850310ae30dc59b86732545138e18a8e1489a3188410d8695045e18e4271862709a20c4c93288570e4e1cac3d587ed0b4e19ec1eb8c010c3a069c56f44d189a22d8a313cbfd16f636cc7e444e38d2a140c8b383130f5a1ebc5b187850e560f5c4c642bd8c42086c34a82bd045e138c68281b5166222f474b44e38d2a18e436d42bd8c42086c34a866322ce1e943d587b10fd219ec15e835b8aba189a15ec6630d2a28fc5768b170dbe0af4306905316410726370835b0dc2138c310821b03922afc189866724ca215c39587ed103627fc33d41c98436206c4e98665156a27648e287ab0fd20722271c35b0c42086c27189cd139d138e27189cda4ca1a5439387ab0b4e0f5c4fa44e393a20f5c27185a7139a1eb496387850396274a567c78503952afe3108ab59a0a08ba370c695139117d632985f48c430cdc370862116492ac6218826f0bf5139e1eb84e694eb197c266891f16011886370835f0d2e18824b9c53d0a35188631086e11c0d188634b8ab10cce25cc3708a7504420d3c393872b0f561fb42d3867b07a60f5c5f386211c5d29d63708a7495631b845a949738d2e1b847104971811a369a4acc61d20a522f628f855d0ce6206c4ac86f88fc30e7417d46e182e20082313c51f117a35fc73745c589aa050a2cbcab91ca90d3e1a0834e81030974040444b8b2e112a222c597088903b60768f74819f013406740818916493a010c0210b8a1b841ce8ab50fc20c0c8cd8b590c3a189c04047e18dc22ad434585c5004219e46df8b590c4e0f6e1b583da81030e741d0887d010201fc8e98dd08f4f07040e2810d266d1b862438b588b8b00842e286e10fc21e9c33c930d20ae121c56146e18b8a0cdc010867919fa1f8430591cb124a1b823f0c337159e1712370c36b0dc1171601085c50d261e9e1ce83a1108a21dc07b915311e6005c99b45c5866e00846e4860b239619143464435a37a1a32010c021066e10d45588df30b8a1a545298a59135e29bc3d38d0510360f7c54f8a83151a161c262817d25da25ca3d3c9af14ee22741eb87271b6a1eac31e85a08b8b37cc1ce92c7028a27b4349860d0d2a2a345298a6f15062a7c2c3927c886b1f844b8843504421a5455f85c50aba1e9c3f192270a3e2e2c340898b0626140c2968c36971708849e48eff10ad2cde5098b9d2022309a3d3c2210f4e1c8c8e28b8e8b8b088412587e3244e3bb49e48c0117ca17145ce4abf866e00843f08971086a1a5411086791a0a092c3f19227157e2b7e68290530d260e345c58315202a140c39087290e6a1e148568b371fb1092e1108723049640541a78ade971f0d3c340443592e21f8419b84350c1a1a5431c8b0b13922bd456781b50b0e1b6c40d83df1642350459346db962e149c36d443592e21f840109053255e1a545908aed1616272457a82bd162e34141ef81b5086a2c9a4b8c679066e25042ec47e1804219e419b8d730fc22ad43068695204625c45bb8acf18622e3c1c683a11e7630b42b78871110a23225c7c48716812b3e33c8abf8c3a176255ac3371b362d023f0c39d258e05143f0860d13da1a545ee8b771822) (ReplayFast.packedGroup 6 0x30bc9478b7d16660c4c4bf8a110c6e253c612817d10fe0484508494f966625fc56c8b7d229a1d2a43fc3250e521ba40d44637802630bc9478b7d16660c4c4bf898717fe0fa419287290f0a0b844c58c2510fe3f122a8c013185e4a3c5be8b330aa22f8c2af9081153a08bc1a085a586d6323a2a8cb3312fe2844090897f15b228445998b7d0626004c617928f011a0c9439387290e261ba447f81ad04de05dc1ce83868a83116c5ff83e9248a0c948d9872902d716943c28e2880272ccc4bf8a1115b2197431b85411872164400986891ad215745f180ab07d202340028daf063604347cb4013802630944bf8a1116fa2ccc56c8b9b02fa2e3c4bf85411872154460c8b7d16660d0c0b5454195b218dc2a88c1912fe28440098c250cba2ccc5be898308221a246b4855d17c60fa40468437153a49d410e87270e421ca4389876b1f6a1ba4150829f08ca15040d782c305ea03b231bc013184a154460c84c516fa2ccc1898ad912fe28442ff860518722f8c21b808d11aa25545cd8637253e07a40bb894e8c6f4a9494f839d032a0ee4014831b0c6d154632e8d6512fe28445be8b330026309456c8be3011a3e9c0be92c71735004e599897f14222b645be801316f646348a68550971f4a445f14b7b80262ccc4bf8ad916fa1d2e60c8a1111961ca43c2882317fe1334170937b0aa32f8c0bb929080272ccc4bf8a1115b22df461c8145173609c45bd8b9d18322e3c00985510686232c21887270e421efc39685e3223e1d2a5c7c145173630e456c8271171e2e765be8b33062625fc508918d02ee0de439c872511952dee32e8b7a971f2ffc5be8b3317174be460c4b7b95b225fc5088be3011a2df459983131ad6247c5818c1906863e9c92d8177247e2ffa11fc23f21ed25fe599919312fe2dec60c8c2f16fa0c4c56c834322461c843968d971f852dee2b089871bdd25fe5f18b7d062607ec56c836318722e3c5ff834317161ce43c78b7b17362ec408f83210e421cb44bf881b183125fe5be834306263f0c1c6897f02ee06345ce4bb18ac222ac0df8801183205dc5ced1d118492e3e5f18ad9171613741b18c3915b21ce43c78b7b17364b1c0a2929f10d64a546124b8b96fa1c9493a8a9c82d70f9c50880b902d6086c612901502fa13143908dcd1f6a27e613789f90a8d2dee18a8271279e0dd40bb838d12ff405c4bf81fb0ac206fc08f81c101ea021c201833d05d62dec56c80a71ad230bc111875d064d2dee2b08aa70bb12dde4ee812716c9261629d88b882130b84304855f0c9219142a6868d0d22079417481090962026c4c288d901fe0aea3a3c3c308c210243a3809096b313b49564b378cfe3a7a0e2d1531e7a071230ac01921ad10ee30a843a96032e0c1578b7687ff42dc1ff8f410b6a3c2256fc65d0bb12b1656293a4958f34bc1164ac5957e4e8c9068aac957f2a5c9d18ad6956b09c4558cef720390a9e2988ea284ef498419241bd8c0e164485c828301720a9c0de827694570bd411c902124e9284e179817a94030bd40bd488384424afc38887250f464a5c31f888282f708740bd49ff899a453c48e8fcf12d61e0a4fac6591f12046444b49df9dfa35c47878f451e9e096498d49d981e646ea4e7c46308831aec3a6875507820e2c1ee85b1088123c60e281c1021a4e1212bc25711e102d605a8eca939b0abc09a49b99aea14fc69949b7984a2dcc11c8a8e932b09c4790914125cd25ee8928655038d24be2c38f5d227a1e3a489c12702fa1b1c6ee912092134b8c9e588b0918f12247db876e917f118c7bb838a913b030c06083a690b703846bd4489891211747c743d987b23e22200d04b0801215e0a38149002e368a427c1e112d9207e0b38fff02b637ea3f3d2351bee207c3f39232903f37dc6838d0a8f77130420247799f5a0caa38fd36d26f51c1e06b904e8dc30f3c87b4653a70e496415b461f879e11422bac5750df1185e1c793771f7917ae11c813f1bf516be24d84991e8d164e2168fde8acf3c2c24b8f12890b45c488091d287e712141f9885a84c3098455144b99b8a3ac46e28db71c2d12163038593045216ba1f9c65307e61ff2240cdad1a3111a62ac86ca888b0fac42d44438412347205ac595016a3f32220c59d0bb10fa65ff812714210c360bb85ea84cb049c53c426186ae2ce212fc25f19ea28aa12fc21f044628fa12bc25704bd055619e815484bf097c4638d4284af098412b82651aa509f60be8b28848f05f480d41f38882046a0b2c0c509723f1a04fc09f07d237f2084c55f268e213c06c40c98e6634dc1094007896e001c28f8109055e04d4300824b02ca0322084c2af000e3d6c28f824b0ace244a064c0070a3e1de2003c2af0496001c06493eb1c25032612582af026a001c12380c90142159c2ce81f30aee24bc7b692550e3e05748c0897b07d2110c222810883e702842b38535266905961f2821303720592003c679055e0db4183813504961674496827d096e0c340f981f90bb23d34798845b0bb616c42ca861f000e45e47a98995088620dc5e6848f0c2e2432186c30d04fb0abc09a892d0cf20c1c125859d096e11a411781f903e60db4300845b0bb2108c21685950c3e05948bc9089270e23c413e4469924e092a186c4b70ef109f66698cd7091a108c21693d31f0a3122123c0a10c02159c7cc8469048e)) (q (ReplayFast.packedGroup 6 0x355407e8f0f00d2026c15492408137355412b87091dcd01a61e2807d00c603f4787848d018a03040618ca10d5a1d44075904d07f23c1c2d884f90a0218ac740868b0be201a2005c0f31db2073c07a8f0300c603f4787848d01b6002c35686b50d621d443bd8d7b013612ac0778f01077e116c11e8f14801703cc76c81cf01ea3c0c03180fd1e1e123406d8ca1001612ac077845b1e2a0cb47808d7b07961d5404d432d847a0cb475f43cb81e63b640788d55078205b478483c388463c4204dc0fd1e1e03d478180ef1e2a123406d84ab08b603cc76c81cf01e2355406280c107f21f4c27c85010b623a0475f8f0111661e742b5853d27521142005c0f31db203c403180fd1e1e123406d87750ee21d5404d80091b16002c34f8eb907f213e48b8409b81ea3c0c0628ca1058e0b241618f071e2a3c042f9809b08a61a2c1e7409b81ea3c0c1618f0105923c540788d5501fa026c78740df81fa3c3c789848d09520f0c78683cb01be374c07880f51aaa3c0c16482c307b63c547808775047a1ac404dc09b08e21d9c78482570175037e78984a907863c3407e8f0f091a037c35e877b07b63c0c07f80fb1db2119c6aa40df9e2612a41e18f0d079602f42a08d5501f603e47818ed905920b0c78a8f01047a17cc22d8f9311ea037c2ac8ee71c7a4ec41058dec8a830f0c78680fd1e1e12342a08f0301fe3b64233c46702be38f22a0c3cb05920b0c1ed8f151e021dd411e86b108b620d4176829a8a67068475c44679db201b40608466878703f4787848d018214cc3ba87730d621d343af86b907863c0c07a80ff01f6374c76c8d5508be037c71e846782da1a7c788850d21610f0e07e8f0f058e0b241618f071e020f0c6e984670ede22b429e853f033a033475c43c381e2355407e8f0f082a3c2401c845d01760f0c43183dd04c6251a299c0fd1e1e036c255845d08cd12a607e8f0f1e26123402f8dd301e203d40798d551e0612a41ed8f0d082a122478444a99aaa017476c80fd1e1e123406d87711b1605b434f8eb922e63c421edc0fd1e1e036c255845b0a3603f47878ca101de3c542e089ef16064e0a02fc0fd1e1e3c4c24680db00ee0f6c740805f03b21afc36487710f4212ac22d846308be3c24786851b0a7a15a427e841388263c421edc0fd1e1e3c4c24680db07b63b6407c8d5500ba12a46c5830b1d7112d60b38e3c895303f478780db0ee212ac2318467882a3c2220bcd5500660174781807701fa3c3c24680db0186117c50784ab12ae0a3c149877104ae3c046c58085233a3ae41bf8f0687b701dc07e8f0f1e2612341ed846700110f6e07e8f0f01b61dc425584631e12104c788841707b5119e02e841f1aa90ffe3b38f0081fb03f408083e981820c321efcd551db21a7c0af8e3d216213e428683ff1e150f6e0b68d54869342c471e430d9db2355434f815f1fce38f2180c2af06b10be64d1812114690b8634c8c1e847f359c59c41d3a6aa1c847da873522423864898415d8986049c93540138e6e0b8411f815d1736004c2af828d03a635a47be8727185e0f7c32587bf18720e0c2c38da085c308fc0ae8b9b00262f8c13f8c3903a61c847da8145258e309460c8437098a4aca0e9c1d314222ccc4658b7c84ff26d417c41d3847e004c0e98301202d074e11f8b7d16660c4c0ae8b9b0026261c1708893018a198c61c86910ca21914326866126ba19d46c28e13184a3064137827f17c6131421b85e50b0e30bc25a81d3048a4c32170c0d5030e0e141c38651050618ac347423f82ba0e745cd415d861a30e4599823f1422004c0ae86070cba35a4684916117c630945ff843702fa0b848908fb920350c36599801302ba181c32e823f142235a46848d0517c630945ff83e902fa0b8480d87390e7a1e043748793268206b4230912085c32ccc5be838d21aa2e2a11fc0131f36057659982e1047e3094009815d0c062df48738bff10261632170ca1105c22ccc1f4823f184a2ffc009815d0c062df4617817d153a0d04110834912261fa46e642e1802634140ae423f80260574301823f25022ffa11fcb33002605743018987047e156c6ec90d107b508fe26e8c2f02ba2df41708a9d248a0d0459a415d985e0dc461c854117fe08fc2188b3308ce12a4330900102ba134c186415d985e30e42a08bff166608fc218837108ce12a480086610026309421b8be30c1214cc72f815c8a673094599837114220fa47f1817d0a663d7a233c4c308ce3092254c58726b61e946f28a9c88cf12fc2608c190cea0c3687e93050d0a1a442a983a1143908fe2a08bff185e30e42338c250aaa0c342a884c1183243d4297918d0af20c2c254823e861b155461c87390f7a26243068b33086a0c3434944679872130c2338be30abe15443c7854702fa199c50845518b0e2df418b89870f5237bc800446789860f5c497817702fa28442b081fb038206fc043811f08ce4b0c2734541985e30e42c38b7d062e004c5998d6d17c61504612881b1832400493e84c50c1a2aec1e98f550d1915061b88535123909de17a9275043a1d72009c97f16fa2ccc1898013185e4a3c2a08c390aa20fa413b4551908e157432f8013245e15060098c2f251e2b645be8b33062625fc31b8be30a821544612881b0e9515464bf8ad914222ccc5be863717c602342a8897d173518de2a88b9b0026) (ReplayFast.packedGroup 6 0x39478580331d7200ec004812d09ba13b491f8f0900720f04094801b009a374c0d087470bba118c786845b083a3c3a004c1e7033a034c0638f13039e042c0728b59028e3c247838eb90ace3c2c085805d194213e4284850f001e374c0268009059646e482f403b80da07a4186403380da07a4185869e8017002c6e9806d03d205b47888f13039e057c71e869f02160394186903306164de487280d31d7213e478585670342003c5ac8f08801f3c1c019807700ba000485b87530eaa1ae4804808f058e0a3c1848f02801b10a4787400b8caa194403681e902da3c4478981cf02be38f434f810b01ca0174650804d061a079c0f18eb926f24394005852b1a61002e2b38f0b09f201e478380d3009a01fc000819d0012085c01783bf07f21d5480482c705aa3c0c78a82a521964b1c14240099e163c044959239001a48da000c0010306374a000cf1300163b6407e8f0f091a036c03b800f09561dcc3b887770d721bb401d81ef0122000401e803300123b9c6aa90711e060bbc04a403b807638f40058ed900be03040ce81a101bd003e07e8f0f08c6003c784403b81fa3c3c789800b1db2123406d803b034a09e4784800f260e0242007c05f01fa3c3c062845b08be3c9c786400b9e26002c06280c1018620a407f8dd31e06015471e800f0dba024c147829301de3c0475c81d5042e0a140d181072141024e00786bb0182030c06288291ba603e46aa803300be03f478780db21e236f40498f091e1a116c793400f80aa38f406080c3018a20a46e980f91aaa3c4c0058755029a059c7408f11022a17a407584f91e164d9c00740558182030c06288291ba603e46aa803300be3c4c00586510cae03f478780bd1942043c1b08eb903aa015407d820d0f8e0efc119822d0b3a16b41478f0908c643c43a783dc81f7030406180c51052374c03b80f91aaa00cc07f8f0301fa3c3c789848d01b6095c77388351be20a5c35782c905861ae478a8f011b7a024c1548f0c80ab03fc78180c1018603144148dd301f2355407e8f0f00a6015412b8ee71e1220d414b80f1a06243c202fc00b0cae03f4787853d00be03c475c854d0d0e156407d8dd30342068c76c8e3d01f203fc781811300a6015412b8ee7057e3c2414b8463143d044e005853d00be03c475c80fb1ba6068c71e923f033a19543288ca11a6103ee005853d01e248fc75c805f033a03cc76c819f1c7a043c09840f1818203ec6e980f101e60c3207dc1131e0603fc07d83e88227002c02f819d023203040c983811e0201ec1be8f07059a3c4c0ed82eb0526066c6aa80f91db206940898e3c833703f47878f13091a002c32a86510cae036c650806d00ba00cca068b1f0de6095c786846313ea3c22075c1150a1a17a202fc0eb1db203fc07c81831ba63c4c0cd80b700be105c785800f801e3c320cdc0db01fa3c3c789848d0306374c0758ed901f2355407f8f03033609e4784800b0ad213e414a8e81022a17a20cdc0330f361e643ce86b10d721ddc41a808f05ea12ba075c1831ba603f47878f13091a002c06d80c103d2066c74082791e121a7c0ab80ea852b3c4c28084fd08263c2a13cc463260e22b20c1c00b0182060c0cdc1150285060e07980f10d3d044e023829481df002c32a86510cae030c650828f05263dac78040eda10a38f2075c4251e21037e1bd8eb880d3106c785400b81fa3c3c789848d01be3c2c0058dd301da3b6407c80ff1aaa3c0c019800f1e1a117c20b8a0f05da255a007c0f91aaa00cc07f8f0301d603f4787848d01b6003c25589570ee6095c35c829b051e0a4c1ff400f81fe3c0c03b806301fa3c3c24680db018a030422d846305523c2478083c91e4e0b0c22985db001e402c38686c11cca0754034400f85260b0c1e4806304f245d4100800f1dce225c26c80ef10b607540ec8eb902263a02077c75507f213e4280893722023a02076c07700c603f4787848d01b603bc004877101da12ac6aa8463084e3c22077c0eb01fa3c3c24680ed1aaa03ec78182c705863c1c78080ef0eea1dcc3aa875f0d72060c78683c508be4d9c20484390a023ae429e8e8106fe066a0c1c0fd1e1e036c06185f3055223d4773820b225e060c147837f0a660252154c45b08c608f41e48f0881df03f478780db194212ac22d845f065a3c32076c06d03d20fa2075c06301fa3c3c24680db1e2a03ac78180ff01f63b646aa80ed1e1a0f1422f84ab1b121dd43b980ef0ebe10ea076cf1501d63c0c07d8d5501fe3b6403180fd1e1e030407682a90fee1dc43cb856d0d3e057c27c8348855303ac78180ff1db2073c07d8d5501fa3c3c24680db018a184c45f8f0901de1dd43cd84ab0ad6116c07ac53d1e4d03be06087551d6e22dc27c8e8102be0d22076cd551db2073c03b80fd1e1e123406d80c120121d540b68f1108460f7a075c07700c603f4787848d01b6030416480ef0ee21afc6c581d900d33ae474081130285002e06f8f0b00c63c4c07e8f0f01ea03cc7818ed900163c3403e80691e2a0b2431880ec80d33c341e280f31db203d478180f11aaa018c07e8f0f1e26183407580691e1103ae2468039091211744ab87750ee63624131874d0ebe0b0c1ee894710c501a678683c501e63b640e780f51e06018c07e8f0f091a036c0348f011af61d541fc84fb078501a60288f0d01e63b6407a8f0301e2))) (q (q (ReplayFast.packedGroup 6 0x4a0a5cc1323f22a1209dc8fd1ef5024e47584cd02fe024c88a412b8dbe459449d400b87d615748a2853500a6002a08cc90f26ea0ee2089caa1022606d208ac1271c91044e1a08b8082232ddc577410f82fa074a086c39b0771041e5528a2f1436088c52640fd8c663ba207dc64b071103be0d686e90e2903b60fe81f5208615bc06c40eba6f24b5479b40e595d6355a06fc171267205c4520834314a9031e6bb8da6815f048c0908ae4814f1a34313864f0891026e2af876c80d701ac59f40918f1e1ce4817406b8136029c0638091011e01ac576408f8c3a410c339808e80d728fc04880c701362cc474c8239017a0d8c0538af5015e2c9c4e4817d1df2026c06385910bfe01ac58b8e11222e1b3c2188199224238343c785ad0fca3aec27092268123026c06385910bfe029c57a80af164e197433c8aa725ba017c4e48aed045228fc0be8ef901be0e3417d8b311a3a024206fc0a715ea0c5c06383770e7204e4398833516610246576836b0121031e77c81b5014e2bd40578b27013601ac58b80c7139205f406f878f15c235a458540df80d62c5c3f28527244d031e04d865d25ba47ac05bc5ab066d029e04d80a7036a17fc32e92dd1df202da05ecc59066d02de59f806b162e02dc29092c7164102de057806b09c9029e59f85db015e026c32e8d651a5601ac58b80af164e130c96392b316421e3c29080a6815f2cfc0a2809b0aaa2a9c55580b7036a2bd413880bd13922bd42aa80b7036a02bc04d833704362c2c32e806b162e2aac046829f0e221c3c2d4863911c21cd43dc813b15da2c8459883170982470205ec0bd0ab602bc04d833700d6197459f92dd03f634bc0fd855b1d4623640e28d4a817b156c553809a816f026c2ff865d1a1102ce2c881c7045208ac874844f005d02be2ac809b0c0a13a204dcb2d055e2cfa035c35b00d62c9c29a89fe812b19e4157833e80d72cfc04a809b1392206c59084c50aba197c0e48b2d00d61e3c053c7e51df2489a035cb0b0a7a01ac0da8d2b1eba4acc283409b967e026c1578b2c8137157459f81fb21ce206c59084c5012a2c2c1b18aa7036a3be491387e30f1a3d740bb88f7038203dc49340958136025430090e681373ea44e68b2c812b3ea41258b2c8127013408681b70251024611c8000811f163c2ff83cd0b9646744904009a77e0022042c4a3204d01a61a5800080cf364c69c4055946e087c5544045808a2c940229217008a2cfc02292f30b9a1f8c02a922680bf157c3104055808a176409a89591c5d01161838ddf045e2b149798ef2807b2024019c68d05d21a42008cdff0641003e73d8d4902a63b4a006c48b08c6003a004c51b0a2500060048ed900223554019800100190046000842b1e1d002e0968129022213ba000c00b00023fa46aa4001807a004400580091db200042b9855f1e220b7c25a403d802200f4785848b0016002476c80011942019c0ff804500aa3554057805f000200440048ed900ce07fc02a80af016e0ea4650800b008a0a3c344904b05663c0c12b90410135019e0058fe900123b640ef8e81002235540ac814d1c7a018e29a812c80ab004401e8f0b0916002c0048ed9194207d40228d5501d2015402fcfdb0926229471e845b002e01440a684ab1e123a043ba83c108790156650800b002201146aa80e9075200f4785848b00c6412c3448ee7055a0acc02a4045808a3df435240559e06095c7ee8f008023002c0048ed900aa355407481b31d7206ec01e8f0b0916018c0008ca11e261a240ea80111e12014415a847d061e029c04d8f03055a1ac46bd8f008023002c0048ed903663ae40dc8e3d00aa355478981d5029a3a040ef8035007a041c03c8f0b0022017c786853f118d017e0048ed9001606ec650868900aa355407481b91c7a06cc75c8107033a00f4785848b00c611cc05984011e02095c49590c31e0d00461e080e9091601c4361895700221ad4160845d221a1dec4148f0d095e12943098f1480ab3fa4005403d80163fa400580091db2017c71e8fdb009a06e417f8d55007a01542688f8080ab01546aa405f9aaa002402f8ed8807b002c0048ed9194200f471e805f829a059c7408f1103be427a01ec47b05fd00ee22f88648017002c78484271aaa002476c842300673c440ac816701d9003e07184ad0121002e6e9800f0066002c6aa846300760a3c87886bd0ef63e3a01dc0091db2430c783800b1aaa017423180e300ee00047c7877106120b040428f128067003c6aa8dd31e0600ec3a6800f1aaa3c0c6e980330077118c35d87610eea0a6c47a890d051e0a4c7738f151e02082c3b382e3050e3c342ed870a80673c0c6aa805d08c600fc03b80091db21d54358883504ae098c0198e3d00a600ec01e8f0b210a015620d8158807b38f40048ed90782122c1fd806710c20f7433484dd09f21614095910122c606c474087b31d72074468885b6807738f402e81050216043474081591d720744688841b1e160f0424583fb10c20f74334858b1fae16da019c0091db2059c0a68f111d0201a40ef90ef10c1003e6e9842d083e3c444408f0a801712347894009800200246aa800b1d02052c8078e3c801700246aa800b1c7a058c2168f10801700246aa80010f8900260f4806d02be05b434f8e3d1e22042c872800b00da07a40b68f111e26057c71e869f0216) (ReplayFast.packedGroup 6 0x29dc1128a3f11621c9c3d58efb0baa175c4168a9b152a190c537414583f615840a29343037e3fa41858161203e1f9a0a2c11f02fe29dc0c48aa3028a149c3c28fc500662a320c4c11f03f60a9c54684c30baa175c4168a9b152a3e84537417f8a521c120bdc343147d051639492f1147d046e26588ab0a521fc43828f910a2d04261a58334811f49641c783b481171874339925d011d022621b817d1f4a16e480e81cd0e4e1c8439487bf1f6a1cd43748f5d0a8a44c40d6863d098e13241398275011602242ef849b0fbd040e93a8aa281e70d040bd40e38daa228499d40d98d2a01aa059c0b30379024e11085a7119e0c8a034c23900d1018e35b834e80b305b467b403da2ae14dc73540338066366c01e8d6b01e601640538033027204d202cc03d01c6016457580a701c600cc6cd92f3007a35ac031836918ea142a02cc0930aaa01643248f7c8127040c01e806301c600cc6cd86290ade029c8f085550212063c06c809325e6046a084c4d3007a038c05380590066121c1c68ec50a3e366c30681391ad2042457593171fc214440a28223178d051618a86c70e421cd499d8c030bde3072084c9e113ca285c4e58a15141a26ec17b82231329040e07180a706dd016601984871b3618a409c856f23c21d8c0f2880300b24784019856f1b3618a424381390ec6079406c8093014e00f409a916f0ce629d403180e311b220a407c92f315d60da40728e511a26391c7248e531f660a4c5074059806615bc09c8763090e19cc01e80a703ca11ac09a916f14ea247c6b5806301c615249798aeb213631d201ec063006619cc8f0856f007a479445180a7020604242378058821300cc0318d9b0c5204e4243856f23c21d8c0f288b4820700cc4518d9b0c52478424385550a9e079440140638066366c0318d6b025a03ce32f84cd0a15018e0798033027219cc45180630c92195c25b86e081e715549d880330ce6029c3f9854f01e604b2031c0331b3618a409c84870ce6029c8f0937b03ca11ac258896b00c503ce0c68d5e812703fc08188d8806700cc46c84291d4501ce7fe8a0280c7006c87b4033a3c21554039803303624dec2a7864f1ed200f2019c55500e64ec4053803316c2193c38f40338aaa00cc327854b26f6018c2bc885f07461a4c75f876880c7018c039403380e615549d880a7046200cc3468d3b025a2d6453a80930c55038e2aa91e11309035e0718278817f03748bf8d9081531a5c98a407380e625b405485d881632bac125881480e702a405880a70aaa078403980c3018a036c0fc8dc1020203e4079889d223a050c29d80a70aaa14f4979836901ae414c346864f0c9a152c9bd938322de349c6ec8109226a182409a8289017d04260538044817f039457580771ca6391c7248e011cae393c72c848f017d035e053862b1b1e011205fc2c303b2081a039c1e1014e478405f807305d212941d3882703fd02fe0f080a90162029c2aa868d0c9e19342a5937b22de02fc06b81ff02fe042402d88c5056e19942294109814e48ac02240bf8d1a193c9bd80a723c2051406c40b1814e47840588707105d02c607f85550d221a4c32782dd0a96129408440a9814e155405480ff154e432c18240a9814e1554054854f0a960774327869108d600cc346916f031a42bc48340a98152029c349868d0c9e4dec8b79365028a02c407c8d6911d2114a058c0a701521a4c0f0868d0c9e4dec0a2817f24560da48299171017e15dc058417f83663e1a05fc0a90aaa1a4c053868d0c9e4dec8b79365028a05fc55380be82ff4a740bf414581ae34ec0c68916817f029c054922b25e60da476886930d1a193c9bd916f26ca04d482991712706197405f819d031a472c48b80d705ca376c2d58ddf13be3ca46f38f3904f102fe9798d3b15d603946ed8e531c8e39247008e571c9e02fc72640a98cba155425280a912a1046e5758ddf1c9104268f088af00e641ec9bd40a98aaa2a9c25291e101861bc4019864f26f645c45a8862505ce0ba475f85551ad2114c01580a90af21da405381350cba4db48e592f306d216ac2168ddf04ae203c52a40a9814e15dc1b4842b0161029e8f08555028a042405380a903f607d443880ed03fa046c06c896d0d221a4c312864f26f64db400b802b0146114c0c485d901a30f9c0684189814e02a40fd8555028a07d408d91e110e21a4c0fe80d90c4a1a44327937b26da00ac229864508d902a6053810911b2062405486928313062425e88d88313042405388d712da06241b583ba8313236408482dd210502a625e88d6814f04240a2855501ae031406a80a911b2127425984a1014e046a054c56f01aa031408481450aaa07ec0f9811b0152127425292b51ed215e4349864f0e3e0ebc1d88029265221ec21691170c42095c51680e4821305148f08555154e06840c481a30212152c0cf80d5093a1134252819311b21a4c01480170f960ec49989255056d067e2aa8145034206240d1854b23c204240db93090c8a1a4434686d310e217cc18188d901ee42320c4c1a123c221dc0c4819f03730e7c4014109828a15540848f7c836f15540a281a10346152c229802b03264db40608dc70da239c20d1c64f09b23fd434841a18aaa4dec2a784350c92135c7b184a52612114a0cfd01720b622120cdc6c716850666823823a8307106c6bc4159890e)) (q (ReplayFast.packedGroup 6 0x1b40278ae713822c1458d8141047206840648b0f02460fc40268e1c81933dec09d8705009e27040158ae704720cf42eb8ee10fce01b40a081a11a06453c382866f22563f8a027cf7b067a1c1409d802b0bae3b84027828502422f4c4fd404f850e079411081a116ce08e470e8e45009b055c6fd40298bae04ec38280290fb208bc92a8609028e01343f3804912be3d62026cf7b005208bc304802b07660aec105809f046500a6015813b0e0a3dec19e802900da013c0a080c9042607441d9804d00c6305c606849f1afa220a0e8c70500520744064c12d008e03220e8c13b009e3dec19e802900da05040f288570e0a084c031849f050d05065738b1d1552495c58d404f9ef600ac3048141057d00a67bd833d027600ac02787050052182423482bf0766074496a917126f234d444a89c113a627f44fd89eb23f107467bd802b00520cf409d804f1ada0742014cf7b005205061d9882c80533dec19e813b0056013c0149379121e09d2014cf7b067a04ec02687050056013c19580290cb6074405187791b9e158c1f291590e660ebc1b090810cae0e141454029805218540a38140809f094c127925304a249640d080190052030c0a38f831b9e0136566825b155100ae38285d70056094c127925304a2496400c80c3051100ae7f4813b0e0a00ac3ec822f24aa19940278233028e0834107804d13b21f9a026cf7b0276196c109846909b619f432c402b9fd204ec382826d00560744109804d019107463828f7b025a028e0e887e680573fa432d81470292005c01580c101aa028c20786090d9634b423b842e84db04ec38281191fd21c1413687db00a2380c3bc426d9ef63fa409d870504da09ec0e8c3b303a109ee13687e68233051c08c80171c0509b600d83728277116413d85d70e0a04b409d82a506160a9c7f484270856107c14d82a7083e10ac7bd84271fd20a94185813b0e0a04b413d85d7067a09b214dc29b00090a9e7bd82a504f61c14096813b0bae47541dc82b50fa10a9609d8705025a1f9c09d8f7b0e0a04b413d85d7067a3fa4213842b083e0014152826d053708bc153829a84db001414781a104960aa41368239137a1aac4ea42b79c8a37ec0ad8d0e803f007c129824f04a206847e980191a350ad60149255049e007a136c06d13e228244eb89c504423abc18986ff02d609b44f382eb0c1208c436542a99a022f2c6c684b88537266c14d42a79a021b645e5888109710a961858514853738e471b8e33110238d214ac2530f9a1b3213dc705023e09ec8a38f7b1032435476a8b5105270e84401427b8bae1c147bd833d07a609ec24f80af102a2f4c2c285a102561e94306872d0f6243ec3f5839d15e226fa13dc4151e4906060b38180815f02bc4e88125137909d613a827a8513028c7e980a4850f386c71c81571bf1058e2af8aa682a3356c0b181511a72243c68f428595ce04844e9427987222a9c60792e3182105ae11083d706461c9c39487ab02d509d61958163003d09ce0ad81671bf1085e10b86410125079611081e480c7096c1398b6b00c63042139c1a916ce220c905826f06220c546c28b3c84b72abc5e98aca8497390c0028e411b1a38fa11dcf191e3a375c6c68f1a82e74aac0b94231857e01243ee422da4aa4602114c23906820002112c1070d45087e17a801c842f0f5c96d84e6840f08e41a0808f000107fe54191f9182107ce8f681b483df071433c81eba44e1f8c391832703cf1a540bf41e5843a2b2a0e2c1c5139a1a542928c10838b3d6c28f81c500161c1471741df8ae62a9a0ecc84b0bb1074e7f5857c83a30cac0a0c01f103e07440a88140803f007c686826304ba38b20e8c81f240104de53f8a4910aa04da0e7c1cf04b64a220e7c6110001019e0338e6c82ab055448141cd99f63b0428a8ed70b8907261899050838f16141a7822111a507166948336837b0be40918125133906ee29b855d159106de090899e83674b3c7e140b39b4a02ca0d4c3411455068e1a88a128343494c329419f87d60fca0c9cb850a21063e01988cc83130c041af417f80d62ce20a2c06d1cc502de2419064814f180c759403f824e05f495185b8801b00fc0064061816e01845318825014d02de0308364814f1a5c551406180c205145518ef9147e029c53b865f25ba0abc54a8fa9016d05ee2b08d7e828b14ec3828061947e00cc0bf817b023e26bc0968a53068622c4390872d062605145418fc30cda04fc19c82d10a6e157433c83a910ce2a342628061129a2962030c34311621c847da817d1f4a252c2a381eb00c21a6a0a2c17f02f6116409640a7814e062455140a7814e063c0a28a52831f19e40bf40a789ba34840538395135d029e26e8d210c72063c33d87e30efe1e3454f856103f6029c54687190cce29ba0c7c18915460abc54a836302fd0626529831309ba496c5418145025a05ea0bfc18914ee2a8c34b8a63103605fa0c4c9af147e04845518ef90d2e149c531817f258e029c52c8aff151905fe5518ef9150614940bf811f147e294c6b188b082ff2a8c4d7824b152a19745418aa314a604fc2928ef9147e0dac9b88121059e380453b81e926ea05242ae92190db505ee52989af02f628fc54183430626232c09087210e521cb437487851f86208c1c68a770e8a455c32b8a8d035205dc0be838514b105ee45585f902f6) (ReplayFast.packedGroup 6 0x1c1401480110bae175400b801b0c2a196c2ae8d0509e2166c094867d261500a602a80110e0a007c27c802925aa42a40334029803e3dec008914f00aa00a409f8e09024228e426280171ada13e406383af1d3a19b438285d70baa28ec51e85851cee0f4c3ed81a11d120cbc7f2402980aa004400f8a2f0242382409e85d500524e5471540299ef6293c0088055145e04842eb8a4d229e292c19e83a903d20ebc1d98fa51cb6392c52182c7052a0e4c72287410dee490c351401780aa0044382801f09f200ac0498017145e04842eb8028802f3dec00f84f90e0a004402a802b012604fc00b8e090242031c1d98e8f0192369c24988a500a2389a064c08d052e28cc73e8fa9045d031e7048e730fce06947f480c681274b540a3890f146213cc854834c802f04fc27c8a190242005a015c05500221c147bd801f012618543e484f926f204fc73e85d70baa03240158a3c819313e49bc813f0c2a17541278e890bae047c19e80c91432289c45882cf0b0a1c840f4855d24d220fc25f915e819318543e4813f1cfa13e406482cf044607a42ae882d14d616044b840c98cfa006c2ea86150f9239f46a38b370b6a3a9406480c30182031431580fd1fd24f0c1f2816481fb369c0468a3307ca158c30080b681934a4c8648da7052e3a3a049cf7b0bae047c19e8a2f149a041c19387270f5617548b38a4e80c71c1400d80110cb6155c3c184cd2612270c09940558022157438287ff1171005e6bb8e0880231c140de812d003e13e402a8011145e267409f8e09028e052448780168023007c7bd84f90e0a0154031889b0f0e1cac0de833d25720042033c01f09f2051c48781191461018e0de812d134635145238a35059e38240f481470292005e518857b002e03042af80a480ab3dec38281bd003e0cf42918a47146a22c418987210e5a06ca026c6690cda293a015cab3152100a61178e091c7204fc083401f803e00a42ea81d88053007c2af804c803f007c014802b0bae29f2015c029003e299c0158a73146e01542ea8a7e80ab04942c28405006627ca015c01f1ef600a451b8a4906260cf4015856500c217542eb8a7f14fa19ac02a8a6700c62a041c88d591445018e2c2860f00c64c3c802811f07a624ec21987af14f61cac400901d14ad018e25f84cd0f5229ec3de880680ab3dec00f80290bae29f40158a3714920c4c19e859f0e662a047b692e5144500ae7bd833d003e00a451b89a50242292445887270f561c8418985d50bae29fc53e866b1ab206ec5118d05150100a600f80291f76175c015404d8c0a429a015c5d503b200ac7bd845910a2013a015c04d0bae3dec092802b1086013a015c02b0ffe013a015c33d26e61c9c39487ab0f0a00ac42e804fa1aa3bd41d081b8809b175c7bd833d1342291453593730e4e1c843d585d514da161449d804d09be49a2026c12523b600cc534402ba4de18f42734029803e3eec33885d50bae28f451d858508b228d40de8029146620ec04d4029880a130c51c8d810616463200fc5d500523dec19e87050276175c00f821b009e08e4015804d24aa051c92987d900aa1f9c0a883b3030101560148f7b067a1c1409d85d7003e086c02782390056013492a814724a61f6415b404d845e086c036804920e21f741c8804d009f2b9c14286a316cd013611c826b163627ec6088c0f02422422014cf7b0bae007c38287d9005200ac09d833d13fa2c745b48bd7181a0484189816b17da013402490710fba13dc1e98092809b04ec7bd87050bae007c3ec833d163a27f40908c0d00522f5c5b4831302d62fb48a78c0724aa051c11787e703d20ebc7d28b8d04fe4f2460a401f9ef60cf409d804d16d22c7400f811f0e0a27f445887290dd21c9c3d585d7181a08840148bd712a61854127812d00363b842d385a307a6160c8ac804f26c610fc47c81af0766118407e404f8cb619f46c1404d803e047c2eb813b1ef60cf4026804f0d562d9a027c04d1ef6007c08f833d0cd608e4027902b20320ee41c681c8809f08e40268f7b0e0a007c30a824f067a04ec2eb8ee100aa019c1d9804f00c501569b18055243e356a027c02b1ef61c1400f804d025a047c19e813b0bae196c15f86870c0619f42df930b025213c425f91f903fe2424607404d9ef61c1400f8615049e0cf409d802b0052175c7708ae7160a2c6c11c804f051e2c8402680550192048c68f8cff02ae019c1d982bf0c0606d430787cf08c204aa091c13b1ef600ac19e85d70e0a3b8400f8615049e2b9c11c804f114e04b402390190ffa0afc34385928193356c213842b083e08ea02ac06d04c6015419583b3028901560ad816d1cda0ecc73f404d809a09aa027cb1b00aa0504026ce751dd5007e7bd833d0e0a04ec01580290bae3b8402683af0766013c0648ae713822c1458d8239003e048c58781d100aa0504139814d1cf907467bd81a1057e028c343842709ed007e4e08005011a2aa40d0801f084e10ac20f824a81933dec382813b005600a42eb8ee1067a01341d7804f076603244fd8b6717aa048446580050e4e02343da8acb057e1a1c13c40c981922f4c4e940c98b0a0484155404f93fa2c745b48bd7181a048411080051bf238c40468331159a0684716404d8e0a04ec2eb8ee1009a27f458e8c0d02420884143404d9ef60cf4382813b005600a42eb8ee10fce)))) (q (q (q (ReplayFast.packedGroup 6 0x4c6339838f020d04ae0da8221186504a6339866f002601845c1812906ce08a41c793770d2504a63378b830ce6004c030823906ae1984083838d042a0722083c66f0cea041a091c9dd136226ec0d48a16823730ac5b98a8f03522b4a088cab7168606a452d410d8cde041e1b5808e81fb4994088819a815b0994520408f8066023a02ac4e300a9023e339866f0bb20ed433983b703f60094047800101fe07a433786510c9e02b400989b701de01a457789dd015e04841848fa505ae0e0c5a1406980d22904189925b088a29e2056c3b50ce602b41db81f5121e03fc047866f004a03f40ef80af065241540e240fd81fe0c2416e8692815f07ec0ef8aa70aba2d7409680af1ca903be5b68b2304522a12072cdbb066d031e0638a8e81a71a4c011857c818f2dcc1a08b2881672d0c57b834114b502b695580ca8147034c1cd8187021a06fc0e08fab23520e1a04dc39d0d26008c8f1407d8156039203dc36b045101e680a863b23b901d658689cb011a2ab2004c0090d2e01d203bc0b3072d01d603c800900ee01d4157896e80eb197403c803312c222ec05690eb25ba250c03a882a80f31a54004407780121a5448840098146026c03e800902422262004c09b014601f403c8077122203bc051809b1092002443c807700f60bd414e409b8136002434c8886813701f40f6807d00f201dc0d586e50e4a026c420807d119620e204dc07700f60bcc063809b0539031e0f6807c813701f438a86e900f201dc0d5407d8146031c08d881080eb01e403e80770f1500260568009020e196c8b04009820e00cc063807500f201f403d80fd0dca1b9c37187250f7e3ed439a81232242151c44f863d098a2084915893111da1834298809b0012179c49f41238066031c051881d120a22a449a81271b72234207ec033018e01e403b812301fa2074454913f1269048e06380a300f201dc4088899227e240207ec0c700f201dc07e81ed035503f6402881701fa202a08dc699105504663c08822818f031c083c0a312321a644cb40fd80f201f48908ddd121503ee892828306360e1c1d281988147028c064c53b0021031e05693108147031c4ba865d015a01e403e8d0912ca028c3c980c90a8e2524262855d12ba376408d40a3932e028c4c7807b0e7a1f0407e9139256223ec3068411073a4b4a063c0ad0146263c89687c1019243ac4a440a3918202b4063888f01f6028c418807900fa01dc3448d090aba25943c5894881f701dc03d865f0cba23044a4897501921c5447f40c7814620c403b807b1a0a180c4a480c90e7a03f447d8283018e342407d8c5f11820644098812718e1031e418807900fa01dc4b291210f2a1bac06340fd80f201ec1bc831711c90326051883100f201dc37480c7a27e2302051c07500f201f405180c7118203244c78d0525be252432380fd11f6208439e8793224200cc4b240fd9b32180c14183988193230405180fd12ea44b43e1873f1042032207ecf9b018f028c44780c7131e21cc460807700f6087407e870f053d03f603c8735279e03261ce88fa818f21cc447836312ea01ec0638ff9067a265c44188c0818f028c16d81fb2106249a051c8c100f201f401990d512ca257426280a311f6382c41040a38ac202b46ec912a812731e4639863118f5020e7248e8d029a3582036d3c51685009606f833d1049005600a8024801319d47df89ed074a3af4004897a80cf2234151838680c709f457b4051a07a0afa016c02d00c500960128da500a1018e30185990502013202cc8850779015618f817e80a31a1c1198082809b17dc5bf85fa807b3efc33a8890805707c41dc402998ea1a2200fc9cf21e1006e10489788023212c008801f09f23dec19e85d5007a15842ae8555025a01340368fe910ae006c2eb8617083e10ac213802900562054028866f0cb617ac5748b5716be397495a861f0622496a028cbf716ea4be4595402b825a08840158051160e2c4c29183d71cc101462c285eb15c61eec572402b815e127c11c813f1d123a147418d9f11023a1a014c12d0055006e026803d0d0e006c014404d807a15742ea884b003e13e433785d7009a199499193f512da2d446a38293085d013600f84f91ef619bc7d185d50c2e00f42ae8561025a028c008403d8af63dec1d78173130900ae6fa80af093e205411c826a8053175c117401b9fd241c42eb8230802f04b47f4902b11e1004600888470022005c2ae883b1171005e7bd801f0022005c2ea804d0bae1c1427c833d00360c4c0198d770aba00a4682802b024222c439387210f5600f45488a89153213147f6403d8022007c2eb85d51a0a00f45438a93205a370a01ec011003e17540268d050aba0c4c2c28dc315922a2a015c9a9135626844d389ad0b0a4b3493e4029845e2fbc2c08721005226a44d58929134d00a639486e90e4204fc090802b007a0234536802914d500f65138029145100ae00281af1a4a0162014c5851b864a1c5128d9d14d1006e0088f7b0baa175c382833d149e06dc014801b007a48fa014ca4d1a0a089200dcf7b149600442ae8705133e29140db883d10820cf4049401780221c147bd801f09f20cf432d8055002e00a408f9379003635b4031802b09d6429c98480ad08ae0144033883d14962914049ca51011225345214067827e2c241674051945e07cc750402b9ef6) (ReplayFast.packedGroup 6 0x403481b313ba02bc0908d4f1f4a01b200ac023009e2a9c02f822b1f3600cc00a802f00aa0e744a083b911aa0c0c122806680ab005404781c5009e008c553805500bd023e00a802f03be14bc72f857e805f008c0278f9b02c6181c0fe802f258e414c86a919b014900be0278023154e19e41b58f9b0aba04b40b88573038a165a00ac023009e2a9c02f822b0aba3e6c0b18607006619e46d2898d002a3dcc2b981f503fa02840cb803d06d604b4444808f268a00bc43e40158cf20dac0278023154e017c32e83b7077a0c0c12280148143013c6d290d10d2221c42bf4023809e35a4061804f0cba00cc19b80f3004617fc2c88e1106660c747c481791a7d008e011881b038a013c079833700ab086c02a4023809e00cc07983370436030c32e8023018a03548c286272696028409d81cd0ae6400a011c0f3004e013c19b821b01861974019813310e2008c3fd83d901421584563402381e6009c0998871074219e407b9053029a008c464414d809e03cc19b813b843615fc28f805582e2015207bc04f0b1e03cc19b80c30cba00cc07b40a18c720282099c04f01e60cdc10d80c30cba00cc34790d50266163c07b41339bc62b0c80b80a081ef445c1ec816b263103ce89580c3818603da026d035009902860e2869500d6138c07980a102760d140998b6281e701ac0e2867903d6361c4e340c3829a013c06183370ce600cc1b1856101e634bc46a8b110307454c43b40f7809e030c19b8fd5009e030c19b821b0cea1944327803301ee157493f8183031234fc2d684f5023e05c40f74189809e030c3f78336830740d46c240f7829a013c06183370cea00cc33c836b077a4a948cf80df01ed053633a81f5009e030c19b81fb0ca200cc33c8fd5222e037c0ca8f9700161fbc07bc337043619e469f81c5157207aa061cd69009d0286035834513b5027e07b87a6813719d41d9808e805f00b4225802e809f013c43b8679009e027c0c181fb101a00cc04d80c301424d2c44840a1809e203404f87050cf2060c01981fb013624f404e80a103121584322814d0041060e1d08518813f013c40681890a8600ac04f839f096221da04fc6790a32013a015c3a1208a00aa027c2af03a200cc18081c9009e047415786790d2a01ac5808a0b172e3dc456a929117b9013e01981d1055e0c040df809f0392188c682811d03762fac49c867521aa013c0dc8871077904762af9262813f0c0415781bf03a200cc82981831a0a180c6ca812d17d606ec4d9892d051a027c7af8fe31f460474017418383a2009c0c141c9814e19e428f85350162278c3548fc483070c040df81d1045e150c02f860103b219cc0c1852c837f2d040e882af03be07140df8847060207220efc40d0a5e145486d852f1c7603b42bf41d192822d020e4c695141601ac1ca8bf8837f07141ac81bb8c42086c02ac679244e1f8c34a872300a906e61818890836f15bc33984bb1121015602a806a83672bbc11c8a40814b34647568019014a01420d5c4c50281066e0cd8bb70d32305a0d2c12723b5066e06480130d2a305a0c8cbe71766175c9f281910baa2eba0c8cbad004a2d1c57c8bd314b90606189802511621c8439687490d2105ce0128fc082d73f5488b84da8113197442c4009801202220b2c0091c3d000e004800282af0024361415180121a7208bc1170a5e48f20a6c571209611e20a2c3d70442009410b41418e6a3ed40be89f9226104ce0938d230649046e10e821e818f14dc00840a7814e031c61580e58a7620940088364818f0394593813b018e0e741578b71184235a419b821b21aa30240798a0523be1ca439587850fda3aa45f990eb244e17fc0e240f3873a3e6c08d40c7964e04ec0998963055e30842af80c701e637bc604413b868a2dc2099c963164e0abc610833701e630247c6804f103614bc5028bf3024e04b42938e5481e72e4c593821b202a1cac3f68525244d039634b8bc0818f197405e80e5066e1954326847f1ece1a32053c695014d030e06180c510a5029e079813b026605040538b95258e2dcc1898156814f04cc09d8967062a031c0a68bf5014e3e340a240a7862a05345fa80a7018e259c50393550e421cd40ab852f02a1055e0a68bf5018e05120a8cdef21aa3894343855f071a15fc85683b104de12020a6c0c712ce067c2ae8535184614b4009920b151d029e4b3898d172a029c6118d0517ea2dcc18980c7029a262c0a2414d9a0a2fd45ed83d7166a2a3a053c60312ce19742c880c7029a02e47fd892112460f4c1f083ef014e2fd401790b909aa281c93d8db516e505360638a8f0b22180c5b985d3002605262d882390886051e1b58000828304cc0a040f381e604cc34a81418d322f0a079c13b026603cc0a04145a4b6302a079c69501e5046e1b1901703f615841338319158d03ce5478ad305ea2dcc08d8013011630a407989411729050634a8ad3151e031c61182f5110609bc2e686ff264a08dc5b989b7279230a430e84071d9504ee0998695165104ce099869901922bf2099c699026600942ea853b0022175c5df8a6117562ef409286aa826714e400881410a72004409d85390022175409985391ef60cf400885d7028a1a645de4145a4160c4c34c8b4a82831a6457e413b8d322982099c699177d016e96b812c802b0e849848303002a411c02d864d0d19)) (q (ReplayFast.packedGroup 6 0xb5402d816503ae059c63e8c73021641da058c0370b62016c05786ad0ea23fc41fd809b0932327c2e18cca815f016c038816d00f632140b380cf18e502961e080370b62191413180e700e21ab43a88ff10ff2026c7338cae814316c402d8c53198e33a4210803704c6039c670807107821ab43a88ff107f6126467985c3195a026e1018fb0812f125c0ab409583b6126c0ab407b80b6039c06e8c60808701ec62580431885023e02d865d0d0608249c38bc5045d014632d836b004a023c666805700b6197432f8683045e199488383f508ea0142047c05b0cba191c322865b0cca009465e8c490072176420c84290b62333c66a808f0002173c12e90131efe1ab42488ff119a21bec65a84b70479023e342868300da059c014408594f20f5c538407b807200dc648406d80a64fe202dc6850cb6197c341802500b601b4096808507660244014406d80b607ec036819d01fe009403d865b06de4f5c8368cd9012a318c3db93f1011e335420d8429199e334c07482d300020b64813408f804a023a04ac65b06de009404a808f19a9025620d8429084616bc66980d71999023e342868302b6059c63f9101005101b60128427085a107c2158fe900da0ecc4098cd480db009432d836f27a64fcc62d8cd480b71a1432f806d00b63fa4478405b8cb60dac012807b00b6023a048cab915d501b632f812d004a1a1432d868300da0dac014406d8cba196c32f80b080b7312464386850cbe1a0c036815f03c600a4085805a811f321c3428683189201b40af90b10051020e32d836a80f7009403d407f816e0082036c06d18fd01ee03d892500de01fc1818645038501fe32e865b045e01f456285a480fb197c003407ba07e01bc32286490a3a045c0a14077800e2b12037c65b15bd01b66248153190d01ae5628c6c80cf16c4103406381c20a5c17e4055834e1762027c07f012e027407d818b030e0662003c04f000e00f62b0805f02722a9c5a0402f8ac2463a003c695000e013c00a806b00be25641b18076800f00f40178695002a19e4035833f16de001c34b921716a62e9489191d7039500be027805f06c600ba027c0150cf20d7406c801500661bd45f386950d2e2d4c59d81a5178100be00a8b24805b01b4031806700aa013c01986730cea19bc330801310d62c340378003005a00bc5868b2f15de190c6d587af062e1c0c57b803b23c60cf417581b314822b14134402f8cde19cc0098b2f15de19840178af7062e36aa016c0630cde019c01986730026015403d802d049a06cc012814680f719bc033806300aa0d8c03a807c80df019c6f0406380ce015402780330cde19d4036886b0cde19cc0098063165e161433a8b2315de1914330817f1f3e180496e88bd13962bdc18b86a080c700cc3378b290cea2c8c577931706c622f44e58af700c60c5c08c809080db19bc0f3806780aa1914033861b00d9019e0378067009e19cc33a862104361a5c00a807b01062d145a48355169d020e34b83450626477c281872917462b3c0cd407b802a2d349b88bb480ef2c9434a8697242e2d4c04a895b179101be02a86450bfe4b74036c067002a013c019866f0cea2cec34a869717522d4c093833f23b62f02033c05500ce3a6403685ff0cde19d4019886b009e193403b80b9128a0f4c6d88423084215fc2bc80030ac20d9c979806f04ae29546da89b080ef00cc053866f00da015403385ff0cea191432892dd00f61a2c0418077070a1da488b86cf206a04348b8819500920d9c0ee816081070094322805500ce17fc96e821b0cde013c33a80fd0e521e14041889b1721020e32285ff25ba19bc33980130c9a043c4ee8149136101ee322805500ce17fc96e80330cde4d941378693071a033406f821b0cde19cc0098661010601ec39080fc80f71cb439a90ad00f5020e03680670cde19cc0098055009e194403b8f970d9e048c1b383071bbe045203dca5b02e62d0a036cd6900cf00cc05380670cde19d443586730026015402786610c8a0094092889b0a461df4777806916f20f8c5ad40698f121cb41898dc3027e0ce42d9850480cf19bc33a803310d619cc009814b16d90156337805f00aa412202fc0150269015633786730026015461e85890cde00cc33a817f0ce6004c4358b8324d21c8402f810315b9017e337817f1f3604a202acd690cde19d402a8c1d009e1a0497c81b480ab19bc019867510d619cc009866100aa2bbc5948b0d2076290202ac5890066015418987d70faa1ecc3df92e31f3a239a02ac03316e62d6c3078589100e10dc3de87c10f521e4c34c831516aa4acc5a1404f807a19cc337801316322d940278a79026201ea027c66f2625010634c8190807b00545f340118022478a017c64d0ca200ba01dc011254900be899868b2269008e1b38228802300441ce912b01364c32008c96d075e2092001c1390006008c2ec40038cde44ac008867f109e48ac065904703ee03e406d862510d219bc47193770c4620a400880230bf234f42118fa30a7204b4001802504ae000411792550c0612049b68ebf005e073c12e8040805f3cbc7998de71e5a3b0c7958e8d0a0200ea001c12d037a00940a780831c02344c7278e4d0002122c1628fb30782000c09e8136804736942c885ff0cba07a400a803325ba07d40fe905d007a17d474c85d7014e004c1b580df01de) (ReplayFast.packedGroup 6 0x46238cb3193e27dc37d8ff10d5a016c32e865f213a01c46468031006a49540978c728003007c00d806f0b620034025805b0cba1a0c014822f24aa0a3c5e28019040200dc4fb800119560b149ee86f71fe21c6c35682fd075200e2000c05b13ee1a0c32e822f178a080400c828f24aa01842d8865f00020ea40218071006a04bc63780930102170463b40438d5a1acc7f8871d27ba0bf41618c9c8003196c341805b0cba08bc5e28201003249542d892f300721ab47f893dd06de000201cc65f00e200d409793e6806f006c341805b0cba00a41178bc504020aec00f806100de16c4006804b18a2311431893dd18ae1bf42e0875b0085007e00d806f001a012c012801f006e310402d865d004a16c432d865f00ba27dc12e8cab00023274116836f18de059c0af8cad1906108c20d83af194a329c6518caf09160e2c0ed8c6a806f016c01280831979006e025805b0cba196c00d822f041640dc14791070062015c0298037198a311c6308cc118e643c423184411986059c20d8cc6806f00dc00d820b220e014c02b80310cba08bc147903700de0034025865b007209746558c5d194a31bc87884630d7a11043bd8ca702ce24342e0841b19e500e6025801b206e082c883805700621974117828f00de196c6288c3f189643c423186bd08821dec626890d0b82315a01bc01b206e012c105910700ae014c018865d045e0a3c037800d0cb6018401b803918a230fc625863121e2118c62b84410b82313201cc65b0cbe00e46338c79017e001c05640398b6218c401c8ca519ca02042e08cde807316c405d86ad0d5e1d4435c838b21e231a42e08c64806f016c6628c4718c2330407880ba8037016c0148c8d001a327c1018c47006e012c4fb8cc50cb6007c030806f0b62197c00d828f213a090c11386ad0d5e1d447f886ef0482237c9f086950626170453c8cc306760e2c3e9866d09820f1c7f24029801a007c030806f0b62012c02d8683005200e46288c450c624f7c62b86fd003617043ad82bf008731349c7838b189d00e6037800d003e018401485b10096016c34189f7007232ac3188cb10036170415f8ca7213a1ab43a8904d071632a49ed8ca4807301bc006801f00c200a401b85b11f164f7a014c5b1001a012c6218c89192a02043188c930b82326a00fc01f0052310c12e8c888053098c032401f80b6311c6468259193d006e03785b10cba196c00d800d00b6018400f8c8d0d2a2b1200fc5b10c6201dc6218c89193602042e08c9280370034025805b18a232ac6628c9513ee097424a93de801b197432d85d9003e012c32e865b0b8e0034117801b18a2310c2e18c570c6205fc030825f043a2b5200dc5c7001a007c025801b0b86196c32e8045075208bc2d88423005200e43188c9b19e6098c01b8ac5008633b4290833a8087197c0b48a348073196c030802504c61692014ccf119ce32541648263006e030c35686b30ea21c749c7806319de4f6c633401b8cba171c006822f003e012c2e1807f008616c400d8ced19ca326c1c590670185006e318806104c6324c00d8c90801b007c2d8804b00b61a0c00685c318ae01446288c4d1896006e1c587590f3e1862006c01f0096003467385c319da18c40308263011e324a006c5c3051e007c2d8804b0cba01ec03f800d19ca00e41c587530eb61ae435a90f1018631a400d8c9a801b007c342865d0cb61a0c318817f00c200941318083191e333400d806d18c600a4090800c80ff196c012836b19a501ee02d868300a3014403f401f8096016c3418cc50b8e330c00f807b00ff4e1c15c407b80b6012c2e38cc3198a007c64680778cba196c32f8076803f016c32e865b00a24fe400d822f198200c4630828f003d014602b93f8809710a402586452695012e028865d0cb6012c64b841901421762025c0950096014402d80a508321084021807b013601fc04b86ad015e32348098c88815f016c0618c9f04b202ba04bc05b0ea23fc404b805b191a3224645825d0df5026e05886ad0ea23fc405b805b012f025c6618c9f19820f0412c809a812f098c9ef8097194a1fe4657407b80a2012c04a80a508321084021807b04223fda058c05b02da32140618c8080ff040441b407b85ca108402d8683057202c4356807b02da016c342865d0cb61a0c0618c85004a07844148ac500fe0112061c26326c102c602d8683057210843a880b7016232dc65c87f9197502de6498c910ff23262058c75100ba016c10280b1198633041e083fd02a213e427f8105265631f2058c65d0cb6098c07382c3052201c4359871d05fa0ea402240a58b6201ba04ac65b0cba02542d885d8812b10646268421189601446218c5300b6311c0528c45012a09546ea40a580a2310c02d865d0cb61a0c25b802518924e1c15c83670a862b1204bc05b19864f7c653404b88520144025807b8cb600942d2404b80de016c322804b188e01ec12a8e67188901ee0258421189601bc20c8c4d00b6311c05085b100f631149ef86fd0eb602563fc8c5480f71914733404b883201bc2d8805b006e012c6618cdd04c6039c16380710d5a3fc49ef8ca70b8633b404a8cea8097108401b806f0832028402d804b19b63304163826301ce338c0ed8096809716c402d83c1014a32fc0588259193e170c665816d190a02dc03d80cf18e6012c27d8cc8816f))) (q (q (ReplayFast.packedGroup 6 0x244063811f00523a2c29a811100624e34327855d0242032c37c402991b6211c08f91450aba007c001860a8017211c042800b099e02c4214842108563b6c06f8109024e05bc8b88029137214fc755816d1d8d049e0d89101024e26e40ad8f510a7e3b1a093ce690a7e3a6a084cf4b1ade05b40ad8edf22023a52058c49d1ab902162b285ec8107157c7ab403182fe040c021800d014200cc047805902fa00c4343855d010600b405881b501b2004c86880cd010a00cc0478003005a06e41dc838d23e21ce4398810900a503662b78d15000300046ae40b182fe00cc04780cd086e2b843c887950f7e1cfc47380130ade03b40dc83b9071a47c404240318066023c0be80a102fe03340188aa7036a001c2c380d9103602c46a0860f0816004a06cc0a101060364261892e824b14f422a41238a7a065a08cc53d1fa1029e0c680a6822f15540534115804a0922015c00f0055044e0128a008223003c3a1410b804a09a2083c025252d04162bb85748067003408380070142041400a817f019a00cc05384370216004c30785c911de020c1e9855d05e1042e0bf89410205041e083802d02fe44ac08141078c0e43aa082c17f131a040e34c8af28203028c03780e3014103fe335815c81c7088c80a87270e421efc39a831501c503f63368fee8033006406f91c3032503ee07d87ad0f0a246c40d852f006605ec6f780f9014e157c261804f07ae139c07b8699019d03ee48d881b0066414c6f780a70c1a157c02780f90b92190c00a8959002503e60c8869900a103de01980a7098605fc19f80951b6a01a2027c0990d32026a003c007009d03ce003811080eb001c03a40b3800e02ca078c00705c103be003812281d7001c1304073800e01ca074c00716ed039e003823e8027001c00940e1800e2b1206ec0072399036e0038d6681b3001c51040d7800e3dba06ac0071bbd034e0038214819f001c9fd40cd800e230a065c00710650316003888a8187001c4cc40c1800e264a05fc007122902f60038bf08177001c60f40b7800e2e42058c007164502be0038b86815b001c5e840a5800e2d6a051c007158102860038b0c813f001c5ec409b800e2e9a04cc00717d1025e00389e8812b001c50b4093800e26ea047c00715ed02160038aee8107001c58c4081800e2d5203fc00716c901f6003887480f7001c4374077800e2b72038c007157901be0038b8880db001c55b406b800e2e82034c0071705019e00389e480cb001c4f04063800e296a02fc00714e101760038ad080b7001c5564059800e272a029c0071481012e0038a64807b001c5014021800e02648f5804e802b001c0da8015142a00cc053803d01be048419387210042206c2ae8c1d098a012c5cf817d1f4a40340f4857b071a2e0428f84870cda01a40094021800e06d400a8a1501be00f409083270e521e148cb8bcf180600844118b9f258e307201ec007036a00f49628ada807b001c0258b9f007a2a9c2ae81130041012e0039197179e011e1ce8107225500f6003804f1542044c0958007232e2f3c0da803d173e2e040e38941002500f60038033014e005450a81b5202a05f4393900d0f560e3488481588043001c01980a7036a005450a805b18050056003803d232e2f3c8f5802100660054023802d009623cc3138185031d012e0038033232e2f3c61e802115b606d400a80c1108a021c5c082771541011e00391971e7e2f3a01ec007004230f434c8bcf006a199c3054021800e003c8ca4015800e46540038561132207ec1ce91e30146034a005c4cd014d001e0038679002a00f4005805f008a3694010403d807a002e02f8047017a002c0034047802a0af2010c8470a6a012a007c561154e07ec064800f1fd24d0c0238f951191003e00781fb01922322007c7050ac2007c15993430562032400d852f0a6a121402993431e9207ec0128b59001e00840aa405381920daa010c21b0042013c51082210109013e5e3804f00a6464c506405380a62e6401980a700b2037c02e4059908e013e02c804e80a70164029405d965e2fec02dc02d007d013e02e8a0d0066037c02b804f0ac22de402d8c1301d604fc1b58abf045e39ea02dc67500b501765ef8c35165e016456b808d16f209dc54b4059965e2de44bb8a9706d6019c00986730d220e842b780ed00b1016e0fd856110ee1a449a5809f11ad015e305803480a72cbc61a8b7915ae2504029404f809e015c56b404f965e069c027898d002606845bc836704522a5a02bcbc7186a2de459780570ce6014a02bcb79073a2cbc347861d00a7004c0d48a9680a3001c602404d84460c9a024ca5f15f6014402685d5009101462eb804d97721a545dd404b8aca067c1f583370bfe16448ac8fd507da0132024cbb5044200940cd850306262d22021c033014d0006000831c8077000496f40398002186a01bc001211100d600092dc8063000498440299ea235d40b68ee2803f0004344401b8002384a00cc0010ec9005e1b5803a801b00047b0400581120012000c0010cba1a0c0068049045e441c1058f58801b005c08f807d001a196c32f8aeb0002196c7f4934306dd005e00086850cbe005c341805b00320afc03e865d0cb601aa00ccfe900010036012800d19a6000420f842d084e333c66a8ccd11023fa4631400d88560006006804b00b601bc2d8801b003e) (ReplayFast.packedGroup 6 0x4413880230142007c02c807507aa1b9c38987bf053a18bc7b2401f802a008c005827100860dc42b081fb0056014c17a802f0f861c5c14e8087003d00be02180150046028421b800b04e20dc41fb8f6500261834339856f25a608d40928f23075a3c7a011c00b04e200a40218371203a2ac4393838d0f7e0fdc00992d30c1a3d9405340118052010c005805b01460314039901d086e1c9c39080090f7e3ed404985df0ac207ec31e854702ee0272002c00b06e2000c00a80070c16009402180290bb200d43398101000a016c06280090125001607180888007037c001803b0062000c0028010803b1a6402540118c0602d2002c0030016021400080c880070044001800b0052407439087290dd2000400985d906c61cd4021800b000a0e3486a802301de00740a084c500b9008e04b81ab013d0076014804307aa03ba002c0430016091c07740018052010c1b886730c3a15bc17d8595071a2ac413780010bf9000e81c802900060d8c03a88db00090046081800b062a010c02285910bfe013c34c807300e20c1c06a804b020e087439387130d4e0a8414c863504de118c2fb90af0c460dbc07a8f28800b00b42c885ff01560012005c00b0046004400b804e80230044012802f00ee05fc030821d0066025400e87110e4a034c1934033802e010c183802f0022009402b8015086e00cc2b7812500c500ce009806102fe0d9c0348295045100be34c802f002e2bca017c699005e005c038402f8d320044017821d00650046175801101a900be34c802f0067005c025402f805e004c01980170086009418380470c3a0054084843700c70d9c7964047804a0d9c79a40338c1a366a017c0430d3200bc0d480330c1a02041ce810d24b900ce0d48699004a00cc393832700520202019c7ab0e261efc8e3811b100e001c00a836301dd008e005806b00de023c01180f30025008e036808f00c6087403582f5016621340c98043005203b419387270e26046c1508065010e1584015801f83823d2408c400b815e002c0c980af0016213406486730ade03b40dc88c88017011c00a801f0016206c019804f0092010c87584c5086e181c003858700461a64040831324fa03dc30680b0804701a4056866d24d5002e00580230d32034a011c03300160484033401f8086005400f8607000e013c065860d0b9203e200fc00b005a00cc00a801f014a008c05487290f824b2c21b80330bbe18fc0128320815300cc005801f0046005405280f9098610dc01687850f26032c87091210212075434882e91f8a4d043ab80a90ba60d4c1b3862b094e3d0a011c0e7004603a2065c02d0d19029604c8023014902be30180af0066263405acd050196007a057c0430c06064c875802d01b20322054c4e7000d00be40d80a9005e3e32054c0a9258e02b440d80c301f6001c6f78d6901ad02a605492c710361a6407c891b019e020402180231afe4bcc28f91da8047157c01140a9a58e03c204dc00d01c1022e04d804320a600a405d8069098a19b4045801312d200541b1809502fa02340a086e30359022e01492d301160e3400a80eb1569026e22d83150052010c1b880070bb2088c33992d30ade0c941c687270e421efc39a91dd06ea00541378001126501ce3068073002a183c058407388b6010c3068371043217fc4b980b500261834307801526ca09bc10c843120a6010c1b180ef08b605f431691310e761cf43b5879308ca151c26280728107211c0414089888e014a041c59d019a00b42af80a915e617640db904301da074c041405786c6015a011c0f1022e00b42b08687062602bc003802301b6005404d80cf032210dc26180f70026163c2b78089024a4bcc1b38e5081ef16246a688e6815f013c08b80f9098615841eb8699015e033c4c0801481b71a6406bc56101320254028833f02fe045c26180691b6a035c1eb800681af008c00a85d30026162407f40cb815e008c00385610d32014406b80f6815f008c0038561013615740678191028a012a011c55d019603c406d86870b221584016808900ce033c04d80af004602ac76480708047164489a81a70b76020400980230095036e07880cb0b22036c0c98699226a069c03485bb0026008c03040db81e21a1c2c885610aba00b404480ab0d32026404a80db1d9201da065c0cb01e302a457940cba5e6045c2ae8561019603c434c806681e3045c2ae810f01f1032e04a810f00a1029e051809900be0284089806e813b100c0534057806a02740058057008a1f842ec40a78ac207ec0c181c0809303c4024409d8016180401040558d3201c2005c01b00aa206c053839d06da002c43d40559f36037c01a8043014e0e941d1839d000e01542ed802f005a1a34306810906da032c0fc8809020a2c542538013009e201c3de87a3013a0f4c49d409d91ba02743e582ad07a1032e0538561005e0e941d188030af9029e00b801b0d261da41378f9b000e01542c380330c1a17843de87c10f2604440bb80a7019603ec08f86770d32131405d411f814a4bbc04f40cb8102026c93e80ca822304441c240cb95c2032a088c6510d2101567cd80550029042625281248197064440d804881931764063c1630c0e003c00b8029008643ac016868d0d220e84091802506d604b47078e570a7e394425280008163366c0094085801e00c2014c0c920d6)) (q (ReplayFast.packedGroup 4 0x2ec262800f00ee000404a8009011a05f44aa808b005206b400a861d0dc605042ec4001800602ec0078077008605fc0058001005202b419f8011002a004c1378069068e1cbc39191232452001c10d80b926ca42bc31180f48027000c056800b00d21b141a34011805202b40d18060800341ac00180bb001e01dc021800b02fe0c5404c833f203a1c9c39087bf0e6a000400a843704e24cec88f85e28003000400180bb001e002c1b885910bfe174c00893831c222482008c00302fe002c19f901d0e42010c26280130cd24d6c00787270e0201dc030821d00260cfc030830701aa042c2d9836f1e55000600180bb001e01dc02184c5001605fc18a8099000e037c06e804d00f21cac00a85bd00260004022400f80060014004803b002a3e6c0038587015a010c262800b02fe0c5407e80688013000c19f80ad0086002c0bf809501a60eaa002c0030132010c0bf80c1001600a400780c901d6025400080090029000e0028011018e002c0028011010a000c00a8007022a002c0218029001e176402f8cf900fa01ec339856f01da00240dc85d080230014001800b002a0044003869915e604540254011809e3e6c021800b002a4bcc0188699017e019c0908008800b000c0028055002a002c08181130039001601280050006002c00a80430052) (q (ReplayFast.packedGroup 3 0x435482983a10fea009c58a90608007001400480170086000c06f802d016e02f401f803c8013000c000804901f635a400340058002006c00291930086000c06f8049032603e448d8d1702f5000e000855f000612dc2be400580720082001c1e90002002406f80030122001444d87870dae1bac3958175027e4e2c0d78327010e026c25b80d0800b00b40c0807e8007000425b81fb0006001c00c800500a10026000851f023900160fd80408007181401b886c8003000c06180011036001405680d71bdd0016001800121aa0e3404c804302fe002c014800520d601dc04a8247226e0f52000c0030132010c005817f062a) (ReplayFast.packedGroup 0 0xe50002211c00180011ad2020c00340038002002400680170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29752 : (runProg 6 (evenMask 217) (s29752,get4 s29752 0) p29752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h100 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5026 u120 120),Z811,Z811⟩,⟨Z1791,(R Z5783 u120 120),Z1791,Z1791⟩,⟨(R u126 Z2806 126),Z7043,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4235,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5161 u84 84),Z1056,Z1056⟩,⟨Z1974,Z6294,Z1974,Z1974⟩,⟨(R Z3120 u128 128),Z7217,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4431,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R (R Z5349 u90 90) u120 120),Z1210,Z1210⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨Z3512,Z7568,Z3512,Z3512⟩⟩,⟨⟨Z621,(R Z4700 u120 120),Z621,Z621⟩,⟨Z1490,(R Z5504 u91 91),Z1490,Z1490⟩,⟨(R (R u112 Z2506 112) u128 128),Z6887,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,(R Z5063 u84 84),Z879,Z879⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5825 u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2864,Z7072,Z2864,Z2864⟩⟩,⟨⟨Z293,(R Z4276 u90 90),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6410,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z452 12),Z4535,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5387 u90 90) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6753,Z2245,Z2245⟩,⟨Z3563,Z7639,Z3563,Z3563⟩⟩,⟨⟨Z654,(R Z4910 u84 84),Z654,Z654⟩,⟨(R u127 Z1589 127),(R Z5584 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6905,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4131 u84 84) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R Z5086 u84 84) u90 90),Z940,Z940⟩,⟨Z1899,Z5970,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z7100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨Z519,(R Z4578 u120 120),Z519,Z519⟩,⟨Z1396,(R (R Z5428 u91 91) u120 120),Z1396,Z1396⟩,⟨(R (R Z2316 u46 46) u61 61),Z6789,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,Z7747,Z3609,Z3609⟩⟩,⟨⟨(R Z702 u94 94),(R Z4943 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5629 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6938,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,(R Z5119 u84 84),Z981,Z981⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4360 u91 91) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5314 u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,⟨Z3449,Z7449,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z558 12),(R Z4639 u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1413 12),(R Z5469 u91 91),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6829,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3665⟩,⟨⟨(R u71 Z739 71),Z4977,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1741 100),(R Z5744 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6977,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4062 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5042,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1796 100),(R Z5793 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2818 126),Z7049,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z262,(R Z4244 u120 120),Z262,Z262⟩,⟨Z1073,(R Z5167 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z6350,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7223,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4447,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5369 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,⟨Z3521,Z7589,Z3521,Z3521⟩⟩,⟨⟨Z629,(R Z4711 u120 120),Z629,Z629⟩,⟨(R (R Z1498 u94 94) u125 125),Z5540,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6891,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4110 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5068 u84 84),Z897,Z897⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5833,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u127 Z2869 127),Z7077,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z297,(R Z4283 u90 90),Z297,Z297⟩,⟨Z1108,(R Z5199 u90 90),Z1108,Z1108⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z3337,Z7294,Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4546,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1346,(R Z5395 u90 90),Z1346,Z1346⟩,⟨(R u112 Z2269 112),Z6759,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3569,Z7689,Z3569,Z3569⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4915 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨(R u116 Z2590 116),Z6918,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z956,(R (R Z5093 u84 84) u91 91),Z956,Z956⟩,⟨Z1908,Z5990,Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z7118,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4330 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z6522 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,Z7377,Z3390,Z3390⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4583,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1401,(R Z5434 u91 91),Z1401,Z1401⟩,⟨Z2339,Z6796,Z2339,Z2339⟩,⟨Z3632,Z7754,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4949 u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5644 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6946,Z2651,Z2651⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4178 u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u52 52),(R Z5140 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6098,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7178,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4371,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u90 90) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6638,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3456,Z7495,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z562 12),Z4674,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5476 u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2423 u48 48),Z6835,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3674⟩,⟨⟨Z758,Z5010,Z758,Z758⟩,⟨(R u100 Z1751 100),(R Z5750 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2748,Z6986,Z2748,Z2748⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4071,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1845 100),(R Z5804 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2828,Z7060,Z2828,Z2828⟩⟩,⟨⟨Z269,Z4248,Z269,Z269⟩,⟨Z1077,(R Z5178 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7249,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4459 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨Z2235,Z6737,Z2235,Z2235⟩,⟨Z3530,Z7593,Z3530,Z3530⟩⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨Z1556,Z5557,Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6895,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩⟩,⟨⟨⟨Z35,Z4115,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R Z5075 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z5857 u120 120),Z1871,Z1871⟩,⟨Z2888,Z7086,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z306 7),(R Z4296 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R Z5216 u91 91),Z1115,Z1115⟩,⟨(R u100 Z2057 100),Z6446,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3353,Z7302,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),Z4555,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,(R (R Z5409 u90 90) u120 120),Z1358,Z1358⟩,⟨(R u112 Z2274 112),Z6768,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3575,Z7693,Z3575,Z3575⟩⟩,⟨⟨Z679,(R Z4919 u84 84),Z679,Z679⟩,⟨Z1640,(R Z5614 u120 120),Z1640,Z1640⟩,⟨Z2613,Z6924,Z2613,Z2613⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5098 u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7131,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4339 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6546,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z550 12),Z4603,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1405,(R Z5439 u91 91),Z1405,Z1405⟩,⟨(R Z2346 u125 125),Z6805,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3642,(R Z7763 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4956 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5650 u120 120),Z1706,Z1706⟩,⟨(R u116 Z2694 116),Z6959,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4182 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,(R Z5146 u84 84),Z1032,Z1032⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z7194,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4388,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1187,(R Z5330 u90 90),Z1187,Z1187⟩,⟨Z2185,Z6686,Z2185,Z2185⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z566 12),(R Z4684 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1447,(R (R Z5485 u91 91) u120 120),Z1447,Z1447⟩,⟨(R u112 Z2491 112),Z6843,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3689⟩,⟨⟨Z787,Z5016,Z787,Z787⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨Z2758,Z6996,Z2758,Z2758⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5809,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2850 u63 63),Z7064,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z288,(R Z4263 u90 90),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5183 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6390 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7253,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4463,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5380 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6744,Z2239,Z2239⟩,⟨Z3545,Z7608,Z3545,Z3545⟩⟩,⟨⟨Z650,(R Z4724 u120 120),Z650,Z650⟩,⟨Z1581,Z5575,Z1581,Z1581⟩,⟨(R u121 Z2551 121),Z6900,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4127 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z5080 u84 84) u90 90),Z926,Z926⟩,⟨Z1893,Z5864,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7091,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4302 u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z5243,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2069 100),Z6466,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3373,Z7322,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z497 12),Z4568,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1365,(R (R Z5415 u90 90) u120 120),Z1365,Z1365⟩,⟨(R u100 Z2282 100),Z6780,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3593,Z7717,Z3593,Z3593⟩⟩,⟨⟨Z689,(R Z4934 u120 120),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5622 u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2640 116),Z6928,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3801⟩⟩,⟨⟨⟨Z87,(R Z4166 u84 84),Z87,Z87⟩,⟨Z973,(R (R Z5112 u84 84) u120 120),Z973,Z973⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨(R (R u121 Z2964 121) u125 125),Z7136,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4354 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6566,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z7413,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z554 12),(R Z4612 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1409,(R (R Z5461 u91 91) u120 120),Z1409,Z1409⟩,⟨(R u126 Z2382 126),Z6813,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z4962 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5723,Z1732,Z1732⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6971,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5155 u84 84),Z1046,Z1046⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4414,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1199,(R Z5342 u90 90),Z1199,Z1199⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,⟨Z3503,Z7517,Z3503,Z3503⟩⟩,⟨⟨Z602,Z4694,Z602,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5497 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z6880,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3694⟩,⟨⟨(R u112 Z799 112),Z5021,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1787 u36 36),(R Z5776 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2769 u125 125),Z7039,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4058 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5027,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1792 100),Z5784,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2807 126),Z7044,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4239,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R (R Z5162 u84 84) u120 120),Z1058,Z1058⟩,⟨Z1975,Z6298,Z1975,Z1975⟩,⟨(R u126 Z3204 126),Z7219,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4434,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨Z2212,Z6720,Z2212,Z2212⟩,⟨Z3515,Z7578,Z3515,Z3515⟩⟩,⟨⟨Z625,Z4701,Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5506 u91 91) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z5064 u84 84),Z882,Z882⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5826,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u127 Z2865 127),Z7073,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z294,(R Z4278 u90 90),Z294,Z294⟩,⟨Z1103,(R (R Z5190 u84 84) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7283,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z453 12),Z4539,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1312 u58 58),(R Z5388 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2246 12),Z6754,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3564,Z7646,Z3564,Z3564⟩⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨(R u127 Z1594 127),Z5603,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6906,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4132 u84 84) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R (R Z5088 u84 84) u91 91),Z941,Z941⟩,⟨Z1900,Z5974,Z1900,Z1900⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7102,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4308 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7343,Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4579 u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u12 Z1397 12),(R Z5429 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6793,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,Z7748,Z3610,Z3610⟩⟩,⟨⟨(R Z703 u94 94),(R Z4946 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5630,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6939,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z5124 u84 84) u120 120),Z982,Z982⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4362 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5316 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6618 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3451,(R Z7450 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z559 12),(R Z4640 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1414 12),(R (R Z5470 u91 91) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u126 Z2391 126),Z6830,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3666⟩,⟨⟨(R u71 Z742 71),(R Z4988 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5745,Z1746,Z1746⟩,⟨(R (R Z2743 u54 54) u61 61),Z6978,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4063 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5044 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),Z5794,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2821 u120 120),Z7054,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z265,Z4245,Z265,Z265⟩,⟨Z1074,(R Z5168 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z6354,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3255 127),Z7227,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R (R Z5370 u90 90) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2223,Z6733,Z2223,Z2223⟩,⟨Z3522,Z7590,Z3522,Z3522⟩⟩,⟨⟨Z631,(R Z4712 u120 120),Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z5548 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2521 57),Z6892,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4111 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5070 u84 84) u120 120),Z909,Z909⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5835 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2874 u120 120),Z7078,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z298,(R Z4284 u90 90),Z298,Z298⟩,⟨Z1109,(R (R Z5205 u90 90) u120 120),Z1109,Z1109⟩,⟨(R (R Z2052 u36 36) u48 48),Z6430,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3339,Z7297,Z3339,Z3339⟩⟩,⟨⟨(R Z488 u76 76),Z4547,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1347,(R Z5403 u90 90),Z1347,Z1347⟩,⟨(R u100 Z2270 100),Z6760,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3570,Z7690,Z3570,Z3570⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4916 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),Z5609,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 Z2599 116),Z6919,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5094 u84 84) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1909,Z5998,Z1909,Z1909⟩,⟨(R u121 Z2953 121),Z7124,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4332 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z6530,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,Z7383,Z3424,Z3424⟩⟩,⟨⟨(R u12 Z547 12),Z4592,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1402 12),(R Z5435 u91 91),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6799,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3633,Z7755,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),(R Z4950 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6949,Z2656,Z2656⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4179 u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z994 u52 52),(R Z5142 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1951,Z6106,Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z7188,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4379,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5323 u90 90) u91 91),Z1182,Z1182⟩,⟨Z2169,(R Z6642 u111 111),Z2169,Z2169⟩,⟨Z3458,Z7497,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z563 12),Z4675,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5478 u91 91) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6838,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3675⟩,⟨⟨(R u12 Z769 12),Z5012,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1752 100),Z5755,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2749,Z6988,Z2749,Z2749⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5051 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),Z5805,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2832,Z7061,Z2832,Z2832⟩⟩,⟨⟨Z270,(R (R Z4254 u90 90) u91 91),Z270,Z270⟩,⟨Z1079,(R Z5179 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7250,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4460 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5377 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u111 111),Z6738,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3531,(R Z7594 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z646,(R Z4721 u120 120),Z646,Z646⟩,⟨Z1574,(R Z5563 u120 120),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1874,Z5858,Z1874,Z1874⟩,⟨(R u64 Z2898 64),Z7087,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4298 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R (R Z5219 u91 91) u120 120),Z1118,Z1118⟩,⟨(R u112 Z2058 112),Z6450,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3357,Z7303,Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4556,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1362,(R Z5410 u90 90),Z1362,Z1362⟩,⟨(R u100 Z2276 100),Z6769,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3579,(R Z7694 u111 111),Z3579,Z3579⟩⟩,⟨⟨Z680,(R Z4921 u90 90),Z680,Z680⟩,⟨Z1649,Z5615,Z1649,Z1649⟩,⟨Z2629,Z6925,Z2629,Z2629⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5099 u84 84) u91 91) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1920,Z6014,Z1920,Z1920⟩,⟨(R u121 Z2961 121),Z7132,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4340 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6550,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3433,Z7401,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z551 12),Z4604,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1406 12),(R (R Z5440 u91 91) u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6807,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3644,Z7765,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4957 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5714 u120 120),Z1712,Z1712⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6961,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4183 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,(R Z5148 u84 84),Z1038,Z1038⟩,⟨Z1960,Z6126,Z1960,Z1960⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7198,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4392,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R Z5336 u90 90),Z1193,Z1193⟩,⟨Z2186,Z6698,Z2186,Z2186⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z567 12),Z4686,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1461,(R Z5486 u91 91),Z1461,Z1461⟩,⟨(R u112 Z2493 112),Z6844,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3690⟩,⟨⟨(R u112 Z788 112),Z5017,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1758,(R Z5765 u120 120),Z1758,Z1758⟩,⟨Z2761,Z7003,Z2761,Z2761⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5058 u84 84) u91 91),Z864,Z864⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5811 u120 120),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2851 u63 63),Z7068,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z289,(R Z4271 u90 90),Z289,Z289⟩,⟨(R Z1099 u54 54),(R (R Z5184 u84 84) u120 120),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1997 7),Z6398,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),(R Z7254 u111 111),(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5384 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),Z6749,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3547,Z7614,Z3547,Z3547⟩⟩,⟨⟨Z651,(R Z4904 u84 84),Z651,Z651⟩,⟨Z1582,Z5579,Z1582,Z1582⟩,⟨Z2556,Z6901,Z2556,Z2556⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4128 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R (R Z5082 u84 84) u90 90),Z932,Z932⟩,⟨Z1894,(R Z5866 u120 120),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4303 u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5244 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 Z2071 112),(R Z6482 u111 111),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3375,Z7324,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z499 12),Z4570,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1366,(R Z5421 u91 91),Z1366,Z1366⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6782,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3594,Z7737,Z3594,Z3594⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨(R Z1657 u128 128),Z5623,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2642 116),Z6931,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3803⟩⟩,⟨⟨⟨Z88,(R Z4167 u84 84),Z88,Z88⟩,⟨Z975,(R Z5113 u84 84),Z975,Z975⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7141,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4356 u91 91),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5308,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z6570,Z2131,Z2131⟩,⟨Z3443,Z7419,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),Z4614,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1410 12),(R Z5462 u91 91),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2384 126),Z6814,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R u7 Z725 7),(R (R Z4963 u91 91) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z5730,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2719,Z6972,Z2719,Z2719⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5157 u84 84),Z1049,Z1049⟩,⟨Z1968,Z6166,Z1968,Z1968⟩,⟨(R (R Z3095 u52 52) u58 58),Z7205,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z4415,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1200,(R Z5343 u90 90),Z1200,Z1200⟩,⟨Z2194,Z6716,Z2194,Z2194⟩,⟨Z3505,Z7518,Z3505,Z3505⟩⟩,⟨⟨Z605,Z4695,Z605,Z605⟩,⟨Z1484,(R (R Z5500 u91 91) u120 120),Z1484,Z1484⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6884,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3696⟩,⟨⟨(R u112 Z800 112),Z5023,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1788 u36 36),Z5777,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2770 u125 125),Z7040,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4059 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5033 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1793 100),(R Z5786 u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2815 126),Z7047,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4242 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5163 u84 84),Z1070,Z1070⟩,⟨Z1976,Z6306,Z1976,Z1976⟩,⟨(R u126 Z3205 126),Z7220,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,Z4439,Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5364 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z6721,Z2213,Z2213⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨Z626,Z4703,Z626,Z626⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5518 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z5065 u84 84),Z885,Z885⟩,⟨(R u100 Z1859 100),Z5830,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2866 127),Z7074,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z295,(R Z4279 u90 90),Z295,Z295⟩,⟨Z1105,(R (R Z5193 u90 90) u91 91),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6418,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,Z7289,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z456 12),(R Z4543 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5393 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2252 12),Z6756,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩,⟨⟨Z663,(R Z4912 u84 84),Z663,Z663⟩,⟨(R u127 Z1595 127),(R Z5605 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6911,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R (R Z5091 u84 84) u91 91),Z942,Z942⟩,⟨Z1903,Z5978,Z1903,Z1903⟩,⟨(R u121 Z2949 121),Z7103,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7347,Z3386,Z3386⟩⟩,⟨⟨(R Z541 u76 76),(R Z4580 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1398,(R Z5432 u91 91),Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z6794,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z7749,Z3613,Z3613⟩⟩,⟨⟨(R Z704 u94 94),(R Z4947 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5640 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z6941,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,(R Z5125 u84 84),Z984,Z984⟩,⟨(R (R Z1948 u46 46) u54 54),Z6074,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7175,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4363 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z5317 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6626,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z560 12),Z4643,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5471 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2393 126),Z6832,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3670⟩,⟨⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),(R Z5747 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6981,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5045,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1799 100),Z5802,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2825,Z7055,Z2825,Z2825⟩⟩,⟨⟨Z267,Z4246,Z267,Z267⟩,⟨Z1075,(R (R Z5169 u84 84) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z6358,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7238,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4455,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2224,Z6734,Z2224,Z2224⟩,⟨Z3524,Z7591,Z3524,Z3524⟩⟩,⟨⟨Z635,Z4714,Z635,Z635⟩,⟨Z1553,Z5554,Z1553,Z1553⟩,⟨(R u57 Z2522 57),Z6893,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4112 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5854 u120 120),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u64 Z2886 64),Z7082,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4291 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨(R Z2053 u36 36),Z6434,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4548,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1349,(R (R Z5405 u90 90) u120 120),Z1349,Z1349⟩,⟨Z2271,Z6764,Z2271,Z2271⟩,⟨Z3572,Z7691,Z3572,Z3572⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4917 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,Z5611,Z1637,Z1637⟩,⟨(R u116 Z2602 116),Z6920,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5096 u84 84) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z6002,Z1911,Z1911⟩,⟨(R u121 Z2955 121),Z7129,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5280,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6538,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z7387,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z548 12),Z4598,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1403,(R Z5437 u91 91),Z1403,Z1403⟩,⟨(R (R Z2344 u111 111) u125 125),Z6800,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3635,Z7759,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z713 7),(R Z4952 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5647 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6953,Z2657,Z2657⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R (R Z4180 u84 84) u120 120),Z141,Z141⟩,⟨(R Z996 u52 52),(R Z5143 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1953,Z6114,Z1953,Z1953⟩,⟨(R u57 Z3034 57),Z7189,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4383,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1183,(R (R (R Z5324 u90 90) u91 91) u120 120),Z1183,Z1183⟩,⟨Z2177,Z6650,Z2177,Z2177⟩,⟨Z3472,Z7501,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z564 12),Z4679,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5479 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6840,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3677⟩,⟨⟨(R u12 Z770 12),Z5013,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1753 100),Z5756,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2755,Z6993,Z2755,Z2755⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4082,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5807,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2838,Z7062,Z2838,Z2838⟩⟩,⟨⟨Z271,(R (R Z4256 u90 90) u91 91),Z271,Z271⟩,⟨Z1082,(R (R Z5180 u84 84) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7251,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4461,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5378 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u111 111),Z6739,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3533,Z7596,Z3533,Z3533⟩⟩,⟨⟨Z647,(R Z4722 u120 120),Z647,Z647⟩,⟨(R Z1578 u63 63),Z5564,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2544 121),Z6897,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4123 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1877,(R Z5860 u120 120),Z1877,Z1877⟩,⟨(R (R Z2901 u52 52) u54 54),Z7088,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4299 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,(R Z5232 u120 120),Z1121,Z1121⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6454,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3359,Z7310,Z3359,Z3359⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨Z1363,(R (R Z5412 u90 90) u120 120),Z1363,Z1363⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6775,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3589,Z7696,Z3589,Z3589⟩⟩,⟨⟨Z682,Z4931,Z682,Z682⟩,⟨(R (R Z1654 u94 94) u128 128),Z5619,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4155 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5100 u84 84) u91 91),Z971,Z971⟩,⟨Z1921,(R Z6018 u111 111),Z1921,Z1921⟩,⟨(R u121 Z2962 121),Z7133,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4346 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5300 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3437,Z7407,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z552 12),(R Z4610 u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1407,(R Z5441 u91 91),Z1407,Z1407⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6808,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R Z4960 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5719,Z1720,Z1720⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6965,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3833⟩⟩,⟨⟨⟨Z194,(R Z4184 u84 84),Z194,Z194⟩,⟨Z1041,(R Z5151 u84 84),Z1041,Z1041⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7202,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4411 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R (R Z5337 u90 90) u120 120),Z1195,Z1195⟩,⟨Z2187,Z6713,Z2187,Z2187⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z569 12),Z4687,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5494 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2495 112),(R Z6845 u111 111),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3691⟩,⟨⟨(R u112 Z794 112),(R Z5018 u120 120),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1763,Z5766,Z1763,Z1763⟩,⟨(R Z2766 u125 125),Z7037,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z5059 u84 84),Z875,Z875⟩,⟨(R u100 Z1853 100),Z5812,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2862 127),Z7069,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z290,(R Z4274 u90 90),Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5185 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6402,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z7261,Z3317,Z3317⟩⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5385 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2241 u111 111),Z6750,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3550,Z7623,Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R Z4905 u84 84) u90 90),Z652,Z652⟩,⟨(R u127 Z1583 127),(R Z5581 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2560,Z6903,Z2560,Z2560⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4129 u84 84) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5083 u84 84) u90 90),Z935,Z935⟩,⟨Z1895,(R Z5869 u120 120),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z7097,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4304 u90 90) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z5245,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6494,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3380,Z7326,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z500 12),Z4571,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1394,(R Z5422 u91 91),Z1394,Z1394⟩,⟨Z2295,Z6783,Z2295,Z2295⟩,⟨Z3595,Z7742,Z3595,Z3595⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4937 u90 90) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5626,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z6932,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5117 u84 84),Z976,Z976⟩,⟨Z1925,Z6050,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7146,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4358 u91 91) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5310 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6574,Z2136,Z2136⟩,⟨Z3445,Z7445,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z556 12),Z4615,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1411 12),(R Z5464 u91 91),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6815 u111 111),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3661⟩,⟨⟨(R u71 Z733 71),(R Z4964 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u36 36),(R Z5740 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2735,Z6975,Z2735,Z2735⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z5159 u84 84),Z1053,Z1053⟩,⟨Z1969,Z6190,Z1969,Z1969⟩,⟨(R u116 Z3106 116),Z7211,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4416,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,(R Z5344 u90 90),Z1203,Z1203⟩,⟨Z2196,Z6717,Z2196,Z2196⟩,⟨Z3506,Z7526,Z3506,Z3506⟩⟩,⟨⟨Z609,(R Z4698 u120 120),Z609,Z609⟩,⟨Z1485,(R Z5501 u91 91),Z1485,Z1485⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6885,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3707⟩,⟨⟨(R u112 Z804 112),Z5024,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1789 u36 36),(R Z5780 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2771 u125 125),Z7041,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5034,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),Z5791,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2816 126),Z7048,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R Z4243 u120 120),Z247,Z247⟩,⟨Z1072,(R Z5166 u84 84),Z1072,Z1072⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u126 Z3207 126),Z7222,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4446,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2217,Z6731,Z2217,Z2217⟩,⟨Z3519,Z7588,Z3519,Z3519⟩⟩,⟨⟨Z628,Z4704,Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),Z5519,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4107,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R Z5067 u84 84),Z887,Z887⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5832 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2868 127),Z7075,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z296,(R Z4280 u90 90),Z296,Z296⟩,⟨Z1106,(R Z5198 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z6422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,Z7293,Z3335,Z3335⟩⟩,⟨⟨Z459,(R Z4544 u120 120),Z459,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5394 u90 90) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z6757,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3568,Z7688,Z3568,Z3568⟩⟩,⟨⟨(R Z674 u46 46),(R Z4913 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1600 u91 91),Z5606,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6913,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4138 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z5092 u84 84) u91 91),Z943,Z943⟩,⟨Z1905,Z5986,Z1905,Z1905⟩,⟨(R u121 Z2951 121),Z7108,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4318 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5274 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6518,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7358,Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4582,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u12 Z1400 12),(R Z5433 u91 91),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6795,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,(R Z7751 u111 111),Z3620,Z3620⟩⟩,⟨⟨Z705,(R Z4948 u90 90),Z705,Z705⟩,⟨(R u1 Z1675 1),Z5641,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2649 116),Z6942,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4177 u84 84) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R Z5139 u84 84),Z987,Z987⟩,⟨(R (R Z1949 u46 46) u54 54),Z6082,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7176,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4364 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5318 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6634,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z561 12),Z4644,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5475 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2394 126),Z6833,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3671⟩,⟨⟨(R u71 Z748 71),Z5007,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),Z5748,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2745 u61 61),Z6982,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5048 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,Z5803,Z1817,Z1817⟩,⟨Z2826,Z7058,Z2826,Z2826⟩⟩,⟨⟨Z268,Z4247,Z268,Z268⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6362,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7244,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4458 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5373 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2225,Z6735,Z2225,Z2225⟩,⟨Z3527,Z7592,Z3527,Z3527⟩⟩,⟨⟨Z641,Z4715,Z641,Z641⟩,⟨Z1554,(R Z5556 u120 120),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1866 100),Z5855,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u64 Z2887 64),Z7084,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4294 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5213 u91 91),Z1114,Z1114⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6438 u111 111),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4554,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1352,(R Z5406 u90 90),Z1352,Z1352⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6766,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3574,Z7692,Z3574,Z3574⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4918 u84 84) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1638,Z5612,Z1638,Z1638⟩,⟨Z2611,Z6922,Z2611,Z2611⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5097 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1914,Z6006,Z1914,Z1914⟩,⟨(R u121 Z2956 121),Z7130,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4336 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5282 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6542,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z7398,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z549 12),Z4602,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1404 12),(R Z5438 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6802,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3641,Z7762,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z4953 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5648,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6955,Z2665,Z2665⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4181 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1023,(R (R Z5145 u84 84) u120 120),Z1023,Z1023⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7192,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4384,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R (R Z5325 u90 90) u91 91),Z1184,Z1184⟩,⟨Z2183,Z6654,Z2183,Z2183⟩,⟨Z3489,Z7506,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z565 12),(R Z4683 u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5484 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2427 u63 63),Z6842,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3679⟩,⟨⟨(R Z782 u48 48),Z5015,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u100 Z1754 100),(R Z5758 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2757,Z6995,Z2757,Z2757⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5054 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),(R Z5808 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2848,Z7063,Z2848,Z2848⟩⟩,⟨⟨Z287,(R Z4260 u90 90),Z287,Z287⟩,⟨Z1088,(R Z5181 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6386,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7252,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5379 u90 90) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u111 111),Z6743,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3534,Z7601,Z3534,Z3534⟩⟩,⟨⟨Z649,(R Z4723 u120 120),Z649,Z649⟩,⟨(R Z1579 u63 63),(R Z5574 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R Z6898 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5079 u84 84) u90 90),Z917,Z917⟩,⟨Z1879,(R Z5863 u120 120),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z7090,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4300 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),Z5233,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6462,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3372,Z7320,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z496 12),Z4567,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1364,(R Z5413 u90 90),Z1364,Z1364⟩,⟨(R u112 Z2280 112),Z6779,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3591,Z7701,Z3591,Z3591⟩⟩,⟨⟨Z683,Z4933,Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),Z5620,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6927,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,(R Z5106 u84 84),Z972,Z972⟩,⟨Z1922,Z6026,Z1922,Z1922⟩,⟨(R u121 Z2963 121),(R Z7134 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4350 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6558 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3439,Z7412,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z553 12),(R Z4611 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1408 12),(R Z5458 u91 91),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u126 Z2380 126),Z6811,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨(R u7 Z722 7),(R Z4961 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5720,Z1729,Z1729⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6967,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5154 u84 84) u120 120),Z1044,Z1044⟩,⟨Z1965,Z6142,Z1965,Z1965⟩,⟨(R u121 Z3058 121),Z7203,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4412 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,(R Z5338 u90 90),Z1197,Z1197⟩,⟨Z2188,Z6714,Z2188,Z2188⟩,⟨Z3501,Z7516,Z3501,Z3501⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5496 u91 91) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2498 112),Z6865,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3692⟩,⟨⟨Z798,Z5019,Z798,Z798⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R Z2767 u125 125),Z7038,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5062 u84 84),Z877,Z877⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5814 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2863,Z7071,Z2863,Z2863⟩⟩,⟨⟨Z292,(R Z4275 u90 90),Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5187 u84 84) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6406,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5386 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨Z3551,Z7637,Z3551,Z3551⟩⟩,⟨⟨Z653,(R (R Z4906 u84 84) u91 91),Z653,Z653⟩,⟨(R u127 Z1588 127),Z5582,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2570,Z6904,Z2570,Z2570⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4130 u84 84) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R (R (R Z5085 u84 84) u90 90) u120 120),Z938,Z938⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z7099,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z5265 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,⟨Z3382,Z7333,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z503 12),Z4575,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1395,(R Z5427 u91 91),Z1395,Z1395⟩,⟨Z2310,Z6785,Z2310,Z2310⟩,⟨Z3596,Z7743,Z3596,Z3596⟩⟩,⟨⟨(R Z701 u94 94),(R Z4938 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6933,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,(R Z5118 u84 84),Z978,Z978⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7147,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4359 u91 91) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5313 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z6602,Z2138,Z2138⟩,⟨Z3446,Z7447,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z557 12),Z4631,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1412,(R Z5467 u91 91),Z1412,Z1412⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6818,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z4976 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1740 100),Z5741,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4231,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5160 u84 84),Z1054,Z1054⟩,⟨Z1971,Z6194,Z1971,Z1971⟩,⟨(R u116 Z3117 116),Z7216,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4427,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,(R Z5348 u90 90),Z1205,Z1205⟩,⟨Z2198,Z6718,Z2198,Z2198⟩,⟨Z3509,Z7527,Z3509,Z3509⟩⟩,⟨⟨Z620,(R Z4699 u120 120),Z620,Z620⟩,⟨Z1487,(R (R Z5503 u91 91) u120 120),Z1487,Z1487⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z6886,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3708⟩,⟨⟨(R Z805 u76 76),Z5025,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1790 u36 36),Z5781,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2803 126),Z7042,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29752 ok29752)
