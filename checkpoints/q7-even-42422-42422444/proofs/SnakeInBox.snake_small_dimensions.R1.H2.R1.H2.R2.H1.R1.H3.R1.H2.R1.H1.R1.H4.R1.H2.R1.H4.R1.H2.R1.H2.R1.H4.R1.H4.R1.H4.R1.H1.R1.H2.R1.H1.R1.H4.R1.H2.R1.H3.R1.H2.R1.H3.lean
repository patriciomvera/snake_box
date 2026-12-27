import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s19376 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 918834384642572342) (lf 155659) (lf 155659)) (node (lf 8781505959783715651750) (lf 127557845893182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638249700) (lf 8634031073187070640152)) (node (node (lf 46731190542357) (lf 117655797940296) (lf 46731190542357) (lf 46731190542357)) (lf 4228341791) (lf 3227913) (lf 918820090991411228)) (node (node (lf 86321998758028) (lf 1035945570093285462) (lf 86321998758028) (lf 86321998758028)) (lf 6376005711) (lf 3359079) (lf 954855485617012776)) (node (node (lf 22542605918217) (lf 1044931880505704468) (lf 22542605918217) (lf 22542605918217)) (lf 122060489179290) (lf 6641530511643681980440) (lf 94566053838892))) (node (node (node (lf 1122313) (lf 8634031089679745056822) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 127558248759390) (lf 12282405043) (lf 12282405043)) (lf 1071985919098699946) (lf 8634103130781108699160)) (node (node (lf 1237015) (lf 8486457149184428113996) (lf 1237015) (lf 1237015)) (lf 55530505183301) (lf 3277089) (lf 8412670146501176623132)) (node (node (lf 14966579351) (lf 128650914381920) (lf 14966579351) (lf 14966579351)) (lf 6510223437) (lf 3424627) (lf 954855488033030184)) (node (node (lf 1044931881915941000) (lf 999917874599149590) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6376087639) (lf 8486258962213521129496) (lf 7822257255745224917044))) (node (node (node (lf 13758734477) (lf 1053942376416755766) (lf 13758734477) (lf 13758734477)) (lf 105015642841255) (lf 24696963120) (lf 6641602571436743295004)) (node (node (lf 88520954929301) (lf 8486529206778466173004) (lf 88520954929301) (lf 88520954929301)) (lf 126458200178887) (lf 3473717) (lf 85769960816668)) (node (node (lf 2886000675) (lf 972874285662470152) (lf 2886000675) (lf 2886000675)) (lf 118761551708308) (lf 3473791) (lf 8412526040109193527340)) (node (node (lf 24741897609229) (lf 1071975469308297248) (lf 24741897609229) (lf 24741897609229)) (lf 6913024035) (lf 8412526029114077249560) (lf 8633995059783214399540))) (node (node (node (lf 3288473609) (lf 954875276826345544) (lf 3288473609) (lf 3288473609)) (lf 8120606745) (lf 8121147479) (lf 8633886960198017777692)) (node (node (lf 120407194837147) (lf 1053958868151566420) (lf 120407194837147) (lf 120407194837147)) (lf 128657491869899) (lf 3391829) (lf 810740298346299432)) (node (node (lf 1368103) (lf 972870987395973132) (lf 1368103) (lf 1368103)) (lf 9076798001593970114710) (lf 981901273039798279) (lf 918828890037256236)) (node (node (lf 4228259887) (lf 972881984257245222) (lf 4228259887) (lf 4228259887)) (lf 127558718357668) (lf 954846689523990552) (lf 8634058110177997701172)))) (node (node (node (node (lf 1613961) (lf 100062001168438) (lf 1613961) (lf 1613961)) (node (lf 3288702993) (lf 1044949475913236548) (lf 3288702993) (lf 3288702993)) (lf 1925227) (lf 8412679151501408124952)) (node (node (lf 10182981059645553180693) (lf 119854821228616) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 12819325087) (lf 3244301) (lf 1035913683047874588)) (node (node (lf 4228128799) (lf 119854821277786) (lf 4228128799) (lf 4228128799)) (lf 14027448519) (lf 3391851) (lf 92367030386728)) (node (node (lf 3288670245) (lf 127557845549076) (lf 3288670245) (lf 3288670245)) (lf 745549) (lf 8043483061248158040088) (lf 819754093060210740))) (node (node (node (lf 92919001391241) (lf 963870383869182006) (lf 92919001391241) (lf 92919001391241)) (lf 3557187621) (lf 909415) (lf 1053925883742339096)) (node (node (lf 118209782161559) (lf 963882476886474828) (lf 118209782161559) (lf 118209782161559)) (lf 14295867589) (lf 3162411) (lf 8043744272225569259548)) (node (node (lf 10625473221738958618640) (lf 1044912088490803208) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14027440272) (lf 3408249) (lf 981877084186689576)) (node (node (lf 90068884478223274941366282) (lf 972881983451938842) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610177982670) (lf 6715389545532692463640) (lf 954862082686779444))) (node (node (node (lf 1302673) (lf 102262635036730) (lf 1302673) (lf 1302673)) (lf 1107989974220161190) (lf 811059) (lf 8043555121041219354652)) (node (node (lf 119307280507017) (lf 8043744303011894837332) (lf 119307280507017) (lf 119307280507017)) (lf 44535120437257) (lf 3309881) (lf 8634112140179386712092)) (node (node (lf 55528894308389) (lf 972885280778911752) (lf 55528894308389) (lf 55528894308389)) (lf 1761367) (lf 918820090991050759) (lf 819749696624312364)) (node (node (lf 1351106279510409228) (lf 1044928583044513828) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1876069) (lf 6863008534118911098904) (lf 954862083492184116))) (node (node (node (lf 11879456909) (lf 1026932871938015304) (lf 11879456909) (lf 11879456909)) (lf 1531963) (lf 974903) (lf 7822239228152575868956)) (node (node (lf 119857371906203) (lf 8634112170965712289876) (lf 119857371906203) (lf 119857371906203)) (lf 5167996941) (lf 3391835) (lf 819747495990444072)) (node (node (lf 88859811120685952419553286) (lf 1044939576550342668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 119311374647448) (lf 1035944469373550603) (lf 8412670155297269645356)) (node (node (lf 7449468967) (lf 1071984265803972646) (lf 7449468967) (lf 7449468967)) (lf 13208400242012121219110) (lf 1026904284635660312) (lf 1053941275965521972)))) (node (node (node (node (lf 1351829) (lf 100063611781174) (lf 1351829) (lf 1351829)) (node (lf 11879686313) (lf 8781587036667273412678) (lf 11879686313) (lf 11879686313)) (lf 1630361895557480490) (lf 8486484142194890063896)) (node (node (lf 12147957909) (lf 8053850184) (lf 12147957909) (lf 12147957909)) (lf 12819243169) (lf 3260687) (lf 8043699236229295472668)) (node (node (lf 10805829787) (lf 8634112174264247173210) (lf 10805829787) (lf 10805829787)) (lf 14966972619) (lf 3285391) (lf 8412634124301227360296)) (node (node (lf 97318121824421) (lf 1044925283570057238) (lf 97318121824421) (lf 97318121824421)) (lf 794653) (lf 702645112806801432) (lf 8043600170231632674868))) (node (node (node (lf 614411) (lf 981884782378696758) (lf 614411) (lf 614411)) (lf 12148162708) (lf 131407411994831) (lf 7527028272577902870556)) (node (node (lf 117659959230615) (lf 8412697194487219961932) (lf 117659959230615) (lf 117659959230615)) (lf 1630279) (lf 3457325) (lf 981870487116922908)) (node (node (lf 10805829789) (lf 1044917586049024008) (lf 10805829789) (lf 10805829789)) (lf 6107619411) (lf 3506553) (lf 1035920280117837864)) (node (node (lf 129205167055019) (lf 1044926383752790048) (lf 129205167055019) (lf 129205167055019)) (lf 6510338129) (lf 774702705234247704) (lf 1026919677798449204))) (node (node (node (lf 1695903) (lf 8412670162993851039802) (lf 1695903) (lf 1695903)) (lf 3691421737) (lf 2023603) (lf 6715425576528734748700)) (node (node (lf 119307817394313) (lf 963886876543598676) (lf 119307817394313) (lf 119307817394313)) (lf 120410416455883) (lf 3473723) (lf 774711501327269928)) (node (node (lf 125905692598437) (lf 1044943974328483848) (lf 125905692598437) (lf 125905692598437)) (lf 122610110881991) (lf 1035913683047514123) (lf 918828887084433452)) (node (node (lf 97318390243469) (lf 972891879727824932) (lf 97318390243469) (lf 97318390243469)) (lf 1603336999258325028) (lf 819738701508034584) (lf 954862085102796852))) (node (node (node (lf 11879587985) (lf 981901273039798344) (lf 11879587985) (lf 11879587985)) (lf 105015911211163) (lf 16577781943) (lf 8633895967397272535068)) (node (node (lf 15944730714125) (lf 8486484176279750525014) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 3318163) (lf 8043600163634562908200)) (node (node (lf 127005875364007) (lf 127557845483532) (lf 127005875364007) (lf 127005875364007)) (lf 6376087627) (lf 1035947767908483079) (lf 8634040091381441675308)) (node (node (lf 12819243183) (lf 972881984928333872) (lf 12819243183) (lf 12819243183)) (lf 128108608413863) (lf 8043699234030272217112) (lf 1026919679140855860)))) (node (node (node (node (lf 73735) (lf 918834387595395126) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 999917878491463760) (lf 1466419) (lf 1466419)) (lf 130857656139978) (lf 1035911484024815640)) (node (node (lf 14295474325) (lf 7896161338824648720460) (lf 14295474325) (lf 14295474325)) (lf 12752126112) (lf 3227927) (lf 918820093944234012)) (node (node (lf 10671579287) (lf 1053967664244621408) (lf 10671579287) (lf 10671579287)) (lf 16040845519) (lf 3457393) (lf 954855486422417448)) (node (node (lf 792726454291169416) (lf 972881983183503382) (lf 792726454291169416) (lf 792726454291169416)) (lf 1826911) (lf 7822176175558769311768) (lf 8633895980591412068404))) (node (node (node (lf 112710479126669) (lf 100063611977782) (lf 112710479126669) (lf 112710479126669)) (lf 3691405335) (lf 131407344681134) (lf 8412471988117571960860)) (node (node (lf 18143619768329) (lf 1026932871938179148) (lf 18143619768329) (lf 18143619768329)) (lf 127008023109831) (lf 3244337) (lf 981870488727535644)) (node (node (lf 10805780625) (lf 972867688592605192) (lf 10805780625) (lf 10805780625)) (lf 1744981) (lf 3359103) (lf 7527082324569524437036)) (node (node (lf 128655344124075) (lf 7674737335355692335136) (lf 128655344124075) (lf 128655344124075)) (lf 1859683) (lf 7527082313574408159256) (lf 8043699249423435006004))) (node (node (node (lf 1140957193) (lf 1026922976333529146) (lf 1140957193) (lf 1140957193)) (lf 8120623145) (lf 135255098540210) (lf 8043591149838238384156)) (node (node (lf 972865490711134344) (lf 8634058127770183745620) (lf 972865490711134344) (lf 972865490711134344)) (lf 119860593524939) (lf 3293511) (lf 7527082322370501181480)) (node (node (lf 12148121765) (lf 1044957168468213768) (lf 12148121765) (lf 12148121765)) (lf 8191327264458147414166) (lf 126450682888203) (lf 1053936877918814252)) (node (node (lf 95119165653132) (lf 1071984265669754916) (lf 95119165653132) (lf 95119165653132)) (lf 127558718603460) (lf 819738703118647320) (lf 963869284357554228))) (node (node (node (lf 1812111379) (lf 1053958868151468104) (lf 1812111379) (lf 1812111379)) (lf 102816283967642) (lf 210014640652382) (lf 7822257242551085383708)) (node (node (lf 88521223397517) (lf 117655798022230) (lf 88521223397517) (lf 88521223397517)) (lf 112713499443340) (lf 3391845) (lf 8633895973994342301736)) (node (node (lf 126456052433063) (lf 972868788909555732) (lf 126456052433063) (lf 126456052433063)) (lf 122610245001371) (lf 1053968763756265483) (lf 981879284820557868)) (node (node (lf 16040452267) (lf 127557845778480) (lf 16040452267) (lf 16040452267)) (lf 9076843046387410583718) (lf 918817894920978456) (lf 837769591081353270))))) (node (node (node (node (node (lf 1155209) (lf 954863182198407222) (lf 1155209) (lf 1155209)) (node (lf 1450033) (lf 972886384317087812) (lf 1450033) (lf 1450033)) (lf 128108541542568) (lf 954846691940007960)) (node (node (lf 46732801155093) (lf 119853210615880) (lf 46732801155093) (lf 46732801155093)) (lf 11732412989545260630046) (lf 3260681) (lf 954848888547246108)) (node (node (lf 87971467526284) (lf 1026940568519573594) (lf 87971467526284) (lf 87971467526284)) (lf 6375989319) (lf 3424615) (lf 981877083783888936)) (node (node (lf 3288670247) (lf 1044939577087213588) (lf 3288670247) (lf 3288670247)) (lf 120410617757850) (lf 6715317487938654404632) (lf 1026915281094344748))) (node (node (node (lf 9740061028098951421958) (lf 954863184614424630) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550840499) (lf 130857454731374) (lf 12550840499) (lf 12550840499)) (lf 1957999) (lf 1026904285978066968)) (node (node (lf 84022336846697872777953286) (lf 8634031101774372962380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 55531042054213) (lf 3227943) (lf 8486457122796149047324)) (node (node (lf 14966841503) (lf 8634112179761805312100) (lf 14966841503) (lf 14966841503)) (lf 6510223433) (lf 3473779) (lf 963862685677174824)) (node (node (lf 1400875) (lf 127557845565462) (lf 1400875) (lf 1400875)) (lf 105784551419033653416149022) (lf 8633832914803465977880) (lf 837768493180338228))) (node (node (node (lf 112711552966797) (lf 954865381221662778) (lf 112711552966797) (lf 112711552966797)) (lf 100617327796375) (lf 24696717360) (lf 6715389547731715719196)) (node (node (lf 119307280507029) (lf 1026932873280389196) (lf 119307280507029) (lf 119307280507029)) (lf 44535120453701) (lf 3211577) (lf 8486529180390187106332)) (node (node (lf 1351717) (lf 1044931879700398088) (lf 1351717) (lf 1351717)) (lf 972894631594852500) (lf 3506559) (lf 810742498980167724)) (node (node (lf 26941055082509) (lf 972868789983297572) (lf 26941055082509) (lf 26941055082509)) (lf 15504023779) (lf 8486313005409049673752) (lf 918833288083767348))) (node (node (node (lf 3288604689) (lf 963882476215304264) (lf 3288604689) (lf 3288604689)) (lf 8120508441) (lf 8121147447) (lf 810733702887145500)) (node (node (lf 120409073885339) (lf 116556286394452) (lf 120409073885339) (lf 120409073885339)) (lf 1679437) (lf 3490133) (lf 8412526037910170271784)) (node (node (lf 30239724216359) (lf 1044928581433901068) (lf 30239724216359) (lf 30239724216359)) (lf 119311441764505) (lf 981901273039798283) (lf 7896161321232462676012)) (node (node (lf 7449485359) (lf 1044939578295173158) (lf 7449485359) (lf 7449485359)) (lf 1892455) (lf 963853888912949272) (lf 981883682867068980)))) (node (node (node (node (lf 1220749) (lf 1026920777310076982) (lf 1220749) (lf 1220749)) (node (lf 11215841098488869093392) (lf 127557845942340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1630363545429098570) (lf 8486466127796380549144)) (node (node (lf 10537345173) (lf 125351037239368) (lf 10537345173) (lf 10537345173)) (lf 12819292335) (lf 3260685) (lf 1053928081825792028)) (node (node (lf 6375612447) (lf 8486529214475047567450) (lf 6375612447) (lf 6375612447)) (lf 14966989007) (lf 3441003) (lf 7822338313941447966760)) (node (node (lf 26940786647049) (lf 1044957169273520148) (lf 26940786647049) (lf 26940786647049)) (lf 745501) (lf 702645111196188696) (lf 7527091336166825705524))) (node (node (node (lf 106507) (lf 981884780768084022) (lf 106507) (lf 106507)) (lf 3557072917) (lf 909391) (lf 6346436651858344083484)) (node (node (lf 118209782210711) (lf 8486466156383682871372) (lf 118209782210711) (lf 118209782210711)) (lf 15369609413) (lf 3195179) (lf 963856088607408156)) (node (node (lf 10625756950164884652056) (lf 1044916486537379848) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14027423888) (lf 3424633) (lf 8412697174696010661928)) (node (node (lf 102816082665643) (lf 8781559990880253329434) (lf 102816082665643) (lf 102816082665643)) (lf 122610177982622) (lf 7527046284777389129752) (lf 963869282075738164))) (node (node (node (lf 1433745) (lf 8043699252721969889338) (lf 1433745) (lf 1433745)) (lf 1107989974220161174) (lf 1666396739890462770) (lf 774704904257503260)) (node (node (lf 88520954912905) (lf 963886874932985940) (lf 88520954912905) (lf 88520954912905)) (lf 1477224663142154308) (lf 3359035) (lf 1035913684256079900)) (node (node (lf 55528894341157) (lf 1044942874816839688) (lf 55528894341157) (lf 55528894341157)) (lf 52232641372183) (lf 918820090991050763) (lf 8633895976193365557292)) (node (node (lf 97318390292645) (lf 972874287541518372) (lf 97318390292645) (lf 97318390292645)) (lf 55531981545509) (lf 819738699897421848) (lf 8412670159695316156468))) (node (node (node (lf 14026940557) (lf 1035940071326974024) (lf 14026940557) (lf 14026940557)) (lf 1414164371814629418) (lf 7986798679) (lf 8043600157037493141532)) (node (node (lf 119859250954395) (lf 1035944470581657684) (lf 119859250954395) (lf 119859250954395)) (lf 5167947789) (lf 3473755) (lf 7527091329569755938856)) (node (node (lf 100617059377319) (lf 8781532961585907662860) (lf 100617059377319) (lf 100617059377319)) (lf 14564376728) (lf 117654187327495) (lf 954857687056285740)) (node (node (lf 7449600047) (lf 972874287944171562) (lf 7449600047) (lf 7449600047)) (lf 13208400242012120989734) (lf 1035911484024619032) (lf 98964100350004)))) (node (node (node (node (lf 1613973) (lf 7822338321638029361206) (lf 1613973) (lf 1613973)) (node (lf 11879686289) (lf 127557845958726) (lf 11879686289) (lf 11879686289)) (lf 131407411962027) (lf 8634058094784834912280)) (node (node (lf 14295441557) (lf 125352379449416) (lf 14295441557) (lf 14295441557)) (lf 1564849) (lf 3293455) (lf 918820092333621276)) (node (node (lf 10805829783) (lf 1035947769116541018) (lf 10805829783) (lf 10805829783)) (lf 16040714443) (lf 3375473) (lf 918826691014000680)) (node (node (lf 128104447402149) (lf 972868789043773462) (lf 128104447402149) (lf 128104447402149)) (lf 696397) (lf 6641584554839210524696) (lf 819754094670823476))) (node (node (node (lf 1155085) (lf 1026920777310273590) (lf 1155085) (lf 1155085)) (lf 99517749035156) (lf 131407411994799) (lf 7822176177757792567324)) (node (node (lf 963870386419859607) (lf 8486484170782192386124) (lf 963870386419859607) (lf 963870386419859607)) (lf 56630687899719) (lf 3522861) (lf 8412697168098940895260)) (node (node (lf 10805829785) (lf 1044919785072312328) (lf 10805829785) (lf 10805829785)) (lf 14430150867) (lf 3187075) (lf 1053934678895755304)) (node (node (lf 102266259734699) (lf 1044931881311010848) (lf 102266259734699) (lf 102266259734699)) (lf 6510338081) (lf 774702706844860440) (lf 1035926877187407924))) (node (node (node (lf 1695919) (lf 954865383637680186) (lf 1695919) (lf 1695919)) (lf 3691421721) (lf 1859795) (lf 810733699665920028)) (node (node (lf 720660063086346376) (lf 981901273442500692) (lf 720660063086346376) (lf 720660063086346376)) (lf 129206509478091) (lf 3522875) (lf 774711502937882664)) (node (node (lf 12148088997) (lf 972891877848776712) (lf 12148088997) (lf 12148088997)) (lf 122610110881943) (lf 954857684640038919) (lf 954857684640268332)) (node (node (lf 792728653582860428) (lf 1044949473765752868) (lf 792728653582860428) (lf 792728653582860428)) (lf 195719848296484) (lf 8412535036313332006936) (lf 8043744285419708792884))) (node (node (node (lf 14027071633) (lf 116554675683400) (lf 14027071633) (lf 14027071633)) (lf 104466155454634) (lf 16577650871) (lf 819740902141902876)) (node (node (lf 1946378261) (lf 981902374564741206) (lf 1946378261) (lf 1946378261)) (lf 114362968260804) (lf 3490145) (lf 819747497601056808)) (node (node (lf 100067236446375) (lf 972865490374623252) (lf 100067236446375) (lf 100067236446375)) (lf 6376087579) (lf 1035947767908483083) (lf 981879283209945132)) (node (node (lf 16040468655) (lf 1044939578966261808) (lf 16040468655) (lf 16040468655)) (lf 9076870068535266394310) (lf 918817893310365720) (lf 8634112153373526245428)))) (node (node (node (node (lf 188423) (lf 8043735279319965663286) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 127557846040656) (lf 3691421747) (lf 3691421747)) (lf 130857656139946) (lf 1053925882802733080)) (node (node (lf 117110136348821) (lf 8043735291414593568844) (lf 117110136348821) (lf 117110136348821)) (lf 4765294659) (lf 3178785) (lf 7896161312436369653788)) (node (node (lf 12819095707) (lf 125352379449440) (lf 12819095707) (lf 12819095707)) (lf 1712209) (lf 3482023) (lf 8412670153098246389800)) (node (node (lf 1044931881915957412) (lf 1044939577221431318) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 6510338139) (lf 8043537104443686584344) (lf 819754096281436212))) (node (node (node (lf 112711552868493) (lf 1026920778652483638) (lf 112711552868493) (lf 112711552868493)) (lf 4228309031) (lf 131407076245678) (lf 8486258964412544385052)) (node (node (lf 2214797335) (lf 1035940071327137868) (lf 2214797335) (lf 2214797335)) (lf 14362984647) (lf 3375413) (lf 1026906483659112476)) (node (node (lf 725166411895472272) (lf 1044925282630533128) (lf 725166411895472272) (lf 725166411895472272)) (lf 5704818709) (lf 3383707) (lf 7822230229749414133804)) (node (node (lf 1417261) (lf 972886381901168672) (lf 1417261) (lf 1417261)) (lf 6913040483) (lf 7822230218754297856024) (lf 918833286473154612))) (node (node (node (lf 2214731789) (lf 1035930175722487866) (lf 2214731789) (lf 2214731789)) (lf 8120623129) (lf 2023543) (lf 810733701276532764)) (node (node (lf 972865490711117960) (lf 981901275053113428) (lf 972865490711117960) (lf 972865490711117960)) (lf 128656686547147) (lf 3457353) (lf 7822230227550390878248)) (node (node (lf 15369347237) (lf 972867688861040652) (lf 15369347237) (lf 15369347237)) (lf 9076798002144061571222) (lf 112156629106695) (lf 94566053642284)) (node (node (lf 96768634421388) (lf 1044928583178731558) (lf 96768634421388) (lf 96768634421388)) (lf 127558718603428) (lf 837753098406936600) (lf 981883681256456244))) (node (node (node (lf 1812127763) (lf 116556286296136) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 210014640652350) (lf 8043618171436002656284)) (node (node (lf 86322065875085) (lf 8486529212276024311894) (lf 86322065875085) (lf 86322065875085)) (lf 114362968211596) (lf 3424613) (lf 819747499211669544)) (node (node (lf 1384489) (lf 1044926382947483668) (lf 1384489) (lf 1384489)) (lf 120410684874907) (lf 126451891093515) (lf 1026915279752134700)) (node (node (lf 12819226791) (lf 972886383914434622) (lf 12819226791) (lf 12819226791)) (lf 9076870068535266164902) (lf 8043735262827291246616) (lf 7822257256844736544822))))) (node (node (node (node (node (lf 1220745) (lf 963870381587365942) (lf 1220745) (lf 1220745)) (node (lf 3288719405) (lf 1044943978355015748) (lf 3288719405) (lf 3288719405)) (lf 15638249640) (lf 8043744270026546003992)) (node (node (lf 46732801187861) (lf 1035947767908483144) (lf 46732801187861) (lf 46732801187861)) (lf 12819325111) (lf 3293449) (lf 981870486714122268)) (node (node (lf 2214846491) (lf 1035947767908532314) (lf 2214846491) (lf 2214846491)) (lf 7449731143) (lf 3457383) (lf 92365419773992)) (node (node (lf 26940786663433) (lf 972886381095862292) (lf 26940786663433) (lf 26940786663433)) (lf 794715) (lf 702645109585575960) (lf 8634112148975479734316))) (node (node (node (lf 9740205152083657170950) (lf 8043744286519220420662) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550856883) (lf 7449960551) (lf 8634112137980363456536)) (node (node (lf 84023517438318590189256710) (lf 954875279242330188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55531042086981) (lf 3260711) (lf 8634031075386093895708)) (node (node (lf 8191210140627843104918) (lf 1053967665184194660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436416017) (lf 3252619) (lf 8412679160297501147176)) (node (node (lf 58827831877675) (lf 1071984264730230806) (lf 58827831877675) (lf 58827831877675)) (lf 122610245099727) (lf 756688308335345688) (lf 837768494790950964))) (node (node (node (lf 253969) (lf 981886979388538938) (lf 253969) (lf 253969)) (lf 105015642742935) (lf 974947) (lf 7527046286976412385308)) (node (node (lf 88520954929289) (lf 1035940072535146572) (lf 88520954929289) (lf 88520954929289)) (lf 40136939708425) (lf 3227961) (lf 8634103132980131954716)) (node (node (lf 29140078370853) (lf 972881982243979272) (lf 29140078370853) (lf 29140078370853)) (lf 117112082825364) (lf 3539327) (lf 7822239236948668891180)) (node (node (lf 1351106279510458404) (lf 1044926384021225508) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15772459235) (lf 8633886957998994522136) (lf 7896161325630509187124))) (node (node (node (lf 5436219409) (lf 981896874993221704) (lf 5436219409) (lf 5436219409)) (lf 1405152774043533336) (lf 974951) (lf 819740898920677404)) (node (node (lf 120409073901723) (lf 8634103163766457532500) (lf 120409073901723) (lf 120409073901723)) (lf 5436448843) (lf 3359063) (lf 8486313014205142695976)) (node (node (lf 88858040197222780681601030) (lf 972874285930905612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14564376788) (lf 116554675683335) (lf 8043735273822407524396)) (node (node (lf 3154468903) (lf 127557845696550) (lf 3154468903) (lf 3154468903)) (lf 61029808136231) (lf 981868287690866712) (lf 1026919677798645812)))) (node (node (node (node (lf 1351821) (lf 1035927976699035702) (lf 1351821) (lf 1351821)) (node (lf 11879702701) (lf 972891882009526342) (lf 11879702701) (lf 11879702701)) (lf 1630363545429098538) (lf 981868288093667352)) (node (node (lf 99516339658901) (lf 126450683084872) (lf 99516339658901) (lf 99516339658901)) (lf 12819292319) (lf 3162383) (lf 85769960620060)) (node (node (lf 2080595991) (lf 8634103167064992415834) (lf 2080595991) (lf 2080595991)) (lf 16040730831) (lf 3457387) (lf 8043699242826365239336)) (node (node (lf 2751766537) (lf 1071984264596013076) (lf 2751766537) (lf 2751766537)) (lf 794709) (lf 8412417942723020161048) (lf 7822239241346715402292))) (node (node (node (lf 221195) (lf 8412697182392592056374) (lf 221195) (lf 221195)) (lf 1387137825643986964) (lf 909359) (lf 6641584557038233780252)) (node (node (lf 100066162573463) (lf 963882478497087564) (lf 100066162573463) (lf 100066162573463)) (lf 15369674949) (lf 3391789) (lf 8412679153700431380508)) (node (node (lf 10625756950164884619280) (lf 7305586267904576503816) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1728595) (lf 3449251) (lf 981877085797302312)) (node (node (lf 129204361732267) (lf 8781650062872800903194) (lf 129204361732267) (lf 129204361732267)) (lf 122610177917086) (lf 7822194189957278826520) (lf 981883680853655604))) (node (node (node (lf 1695889) (lf 918836585008037946) (lf 1695889) (lf 1695889)) (lf 1107986125593821334) (lf 2023651) (lf 8633850931400998748188)) (node (node (lf 119307817394325) (lf 8412679184486756958292) (lf 119307817394325) (lf 119307817394325)) (lf 1477224663142137864) (lf 3391803) (lf 1053928082765594652)) (node (node (lf 99517413531813) (lf 7674737322161552801800) (lf 99517413531813) (lf 99517413531813)) (lf 12618104422856248672326) (lf 85768349646855) (lf 819749698234925100)) (node (node (lf 97318390292621) (lf 1044931881579446308) (lf 97318390292621) (lf 97318390292621)) (lf 195719848542276) (lf 7527091320773662916632) (lf 8486457135990288580660))) (node (node (node (lf 10805715081) (lf 112158239719496) (lf 10805715081) (lf 10805715081)) (lf 1414164371814629402) (lf 7986667575) (lf 819740900531290140)) (node (node (lf 119859250970779) (lf 1053958869091172436) (lf 119859250970779) (lf 119859250970779)) (lf 114912724082885) (lf 3490139) (lf 7822239234749645635624)) (node (node (lf 127005338443943) (lf 972891878117212172) (lf 127005338443943) (lf 127005338443943)) (lf 14564360344) (lf 117654187327499) (lf 8043744281021662281772)) (node (node (lf 11879702699) (lf 1044931881982099498) (lf 11879702699) (lf 11879702699)) (lf 131407277777095) (lf 83570937364504) (lf 8486529193584326639668)))) (node (node (node (node (lf 1613989) (lf 8043699250522946633782) (lf 1613989) (lf 1613989)) (node (lf 11879653521) (lf 1071975471858434118) (lf 11879653521) (lf 11879653521)) (lf 131407411765419) (lf 981868289704280088)) (node (node (lf 117110136316053) (lf 126451891093576) (lf 117110136316053) (lf 117110136316053)) (lf 1564833) (lf 3195157) (lf 8412634117704157593628)) (node (node (lf 12819112095) (lf 1053962167626055770) (lf 12819112095) (lf 12819112095)) (lf 14966972615) (lf 3408241) (lf 7896161319033439420456)) (node (node (lf 128104984289447) (lf 1044926383081701398) (lf 128104984289447) (lf 128104984289447)) (lf 696349) (lf 6715371531134182948888) (lf 8412535051706494795828))) (node (node (node (lf 9887652997286160605194) (lf 1035927976699232310) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 12148048020) (lf 131407344877774) (lf 8043537106642709839900)) (node (node (lf 117659959279767) (lf 8634058123372137234508) (lf 117659959279767) (lf 117659959279767)) (lf 98530627489893313900199942) (lf 3178801) (lf 8486484144393913319452)) (node (node (lf 10805813401) (lf 972865489569316872) (lf 10805813401) (lf 10805813401)) (lf 14698586323) (lf 3219847) (lf 92367030583336)) (node (node (lf 128654538801323) (lf 1044939577892519968) (lf 128654538801323) (lf 128654538801323)) (lf 53332689952801) (lf 6715425574329711493144) (lf 98964100153396))) (node (node (node (lf 113261375897744) (lf 981886979791339578) (lf 113261375897744) (lf 113261375897744)) (lf 8120623157) (lf 1859763) (lf 7527082315773431414812)) (node (node (lf 972865490711134356) (lf 8412697198885266473044) (lf 972865490711134356) (lf 972865490711134356)) (lf 129207314784459) (lf 3309887) (lf 6715425583125804515368)) (node (node (lf 125906229469349) (lf 1044949471886704648) (lf 125906229469349) (lf 125906229469349)) (lf 119311441649815) (lf 954857684640038923) (lf 981879282807144492)) (node (node (lf 96768634470564) (lf 127557845680164) (lf 96768634470564) (lf 96768634470564)) (lf 128108474425541) (lf 8486322012608304431128) (lf 963869282746941492))) (node (node (node (lf 14027202705) (lf 1026937269984591944) (lf 14027202705) (lf 14027202705)) (lf 104466155454618) (lf 25233924214) (lf 837755297430192156)) (node (node (lf 18143888187405) (lf 1026938369496318038) (lf 18143888187405) (lf 18143888187405)) (lf 936861435992506508) (lf 3514795) (lf 8412535045109425029160)) (node (node (lf 126455515512999) (lf 972867689397911572) (lf 126455515512999) (lf 126455515512999)) (lf 6107521051) (lf 126450683084811) (lf 8486484153190006341676)) (node (node (lf 11745452199) (lf 972891880533131312) (lf 11745452199) (lf 11745452199)) (lf 9076870068535266394278) (lf 8412634115505134338072) (lf 1035926878395613236)))) (node (node (node (node (lf 319495) (lf 954863183003811894) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1071975472529522768) (lf 3959857203) (lf 3959857203)) (lf 130857655943338) (lf 83570937561112)) (node (node (lf 14295670933) (lf 954875277631717452) (lf 14295670933) (lf 14295670933)) (lf 1613893) (lf 3211553) (lf 8043735265026314502172)) (node (node (lf 14966579355) (lf 1053968763756265568) (lf 14966579355) (lf 14966579355)) (lf 5436465225) (lf 3359091) (lf 8486457129393218813992)) (node (node (lf 1044928033423917192) (lf 972891878788300822) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510338135) (lf 756688306724732952) (lf 837768491569725492))) (node (node (node (lf 11611119757) (lf 8634112154473037873206) (lf 11611119757) (lf 11611119757)) (lf 4228309015) (lf 7449747505) (lf 8633832917002489233436)) (node (node (lf 1677910025) (lf 1053954470105055308) (lf 1677910025) (lf 1677910025)) (lf 15436726471) (lf 3391797) (lf 1035913683048071196)) (node (node (lf 2617548835) (lf 972868788104249352) (lf 2617548835) (lf 2617548835)) (lf 1531270608053633044) (lf 3408255) (lf 8043591158634331406380)) (node (node (lf 26941055131685) (lf 972891879459389472) (lf 26941055131685) (lf 26941055131685)) (lf 7181475939) (lf 8043591147639215128600) (lf 8412634130898297126964))) (node (node (node (lf 3288473613) (lf 102262635233338) (lf 3288473613) (lf 3288473613)) (lf 3557105689) (lf 991351) (lf 8412526031313100505116)) (node (node (lf 1269787) (lf 1026937269984690260) (lf 1269787) (lf 1269787)) (lf 1053962173398221003) (lf 3490121) (lf 7896017203845363302440)) (node (node (lf 15369412773) (lf 1044925282898968588) (lf 15369412773) (lf 15369412773)) (lf 9076770979996205891734) (lf 112156629106699) (lf 8043699245025388494892)) (node (node (lf 3288719403) (lf 972874287675736102) (lf 3288719403) (lf 3288719403)) (lf 1044961022799544484) (lf 837753101628162072) (lf 8412697181293080428596))) (node (node (node (lf 1220629) (lf 981902372551442504) (lf 1220629) (lf 1220629)) (lf 4228341815) (lf 210014640521278) (lf 837755299040804892)) (node (node (lf 87971467575444) (lf 1026938370838528086) (lf 87971467575444) (lf 87971467575444)) (lf 1695823) (lf 3457381) (lf 7822257249148155150376)) (node (node (lf 26940786663461) (lf 972870987932844052) (lf 26940786663461) (lf 26940786663461)) (lf 122060489244874) (lf 6198808653873847435288) (lf 1035922479141093420)) (node (node (lf 16040452263) (lf 972891881472655422) (lf 16040452263) (lf 16040452263)) (lf 9076870067985174806694) (lf 954846690329395224) (lf 837769592691966006))))) (node (node (node (node (node (lf 1351817) (lf 981884780365283382) (lf 1351817) (lf 1351817)) (node (lf 3288703017) (lf 972891881875308612) (lf 3288703017) (lf 3288703017)) (lf 15638233256) (lf 963853889584152600)) (node (node (lf 10182836931263069331474) (lf 1053962166686400584) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819325103) (lf 3195149) (lf 85768350007324)) (node (node (lf 2214846487) (lf 1053962166686449754) (lf 2214846487) (lf 2214846487)) (lf 14027448523) (lf 3359083) (lf 1026913080728682536)) (node (node (lf 2751782921) (lf 972891878654083092) (lf 2751782921) (lf 2751782921)) (lf 745557) (lf 7822122132363240767512) (lf 6863008549512073887796))) (node (node (node (lf 11342651529) (lf 963870382258569270) (lf 11342651529) (lf 11342651529)) (lf 1482805) (lf 909419) (lf 1035911485232824344)) (node (node (lf 100615985504407) (lf 8043744298613848326220) (lf 100615985504407) (lf 100615985504407)) (lf 125908377247941) (lf 3309863) (lf 954848890963263516)) (node (node (lf 1318945) (lf 1053968764695822438) (lf 1318945) (lf 1318945)) (lf 14027440332) (lf 3375481) (lf 963862687287787560)) (node (node (lf 90067113590792198824411146) (lf 1044931880908357658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610245099679) (lf 6641602569237720039448) (lf 918833285130944564))) (node (node (node (lf 81605370723245044590002182) (lf 102261024423994) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 855784546461073558) (lf 811091) (lf 7822194192156302082076)) (node (node (lf 119307817394327) (lf 1053954471044661324) (lf 119307817394327) (lf 119307817394327)) (lf 44535120453641) (lf 3277113) (lf 1026906485001322524)) (node (node (lf 55528357437477) (lf 1044939576281907208) (lf 55528357437477) (lf 55528357437477)) (lf 118761551593620) (lf 1035911484024225803) (lf 8043600165833586163756)) (node (node (lf 1351104630041640972) (lf 972870989006585892) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15772475619) (lf 810731503863889944) (lf 8043735278220454035508))) (node (node (node (lf 10805715085) (lf 112156629106760) (lf 10805715085) (lf 10805715085)) (lf 1405189058061467672) (lf 974935) (lf 7527091322972686172188)) (node (node (lf 102265185861787) (lf 1026937271326900308) (lf 102265185861787) (lf 102265185861787)) (lf 5167996997) (lf 3424599) (lf 810740299956912168)) (node (node (lf 88859811084653856798556166) (lf 1044931879968833548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311374647448) (lf 116554675683339) (lf 954857685445673004)) (node (node (lf 4228243495) (lf 1044957170481479718) (lf 4228243495) (lf 4228243495)) (lf 13208400242012121219142) (lf 83569326751768) (lf 1035926877187604532)))) (node (node (node (node (lf 1613965) (lf 1053942375476953142) (lf 1613965) (lf 1613965)) (node (lf 11879702697) (lf 1044949476047454278) (lf 11879702697) (lf 11879702697)) (lf 1630363545428901930) (lf 8412697165899917639704)) (node (node (lf 117108525703317) (lf 128649974775880) (lf 117108525703317) (lf 117108525703317)) (lf 860289795624386718) (lf 3244303) (lf 7822338307344378200092)) (node (node (lf 6375858207) (lf 1026940569861783642) (lf 6375858207) (lf 6375858207)) (lf 13893198023) (lf 3539307) (lf 918826689403387944)) (node (node (lf 3288670217) (lf 972865490508840982) (lf 3288670217) (lf 3288670217)) (lf 794701) (lf 8633778871607937433624) (lf 7896026217641687826484))) (node (node (node (lf 352267) (lf 8634058111277509328950) (lf 352267) (lf 352267)) (lf 12148162724) (lf 7449960551) (lf 6715371533333206204444)) (node (node (lf 117658348617879) (lf 981896875395989580) (lf 117658348617879) (lf 117658348617879)) (lf 125358554316997) (lf 3440941) (lf 963856090218020892)) (node (node (lf 10625756950164750401552) (lf 972859992011096072) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 5839167571) (lf 3473785) (lf 1026913080728879144)) (node (node (lf 129205167038635) (lf 1044925284241145888) (lf 129205167038635) (lf 129205167038635)) (lf 122609909481630) (lf 8043555118842196099096) (lf 98962489540660))) (node (node (node (lf 1433759) (lf 954865382027067450) (lf 1433759) (lf 1433759)) (lf 1107989974220062870) (lf 2023635) (lf 774704905868115996)) (node (node (lf 119307280490633) (lf 8634040113371674230868) (lf 119307280490633) (lf 119307280490633)) (lf 1663051) (lf 3440955) (lf 7822194198753371848744)) (node (node (lf 11611218085) (lf 972886380290555912) (lf 11611218085) (lf 11611218085)) (lf 12618104422856248672278) (lf 85768349646859) (lf 7822257251347178405932)) (node (node (lf 95119232770189) (lf 1044939578160955428) (lf 95119232770189) (lf 95119232770189)) (lf 195719848542244) (lf 8043600154838469885976) (lf 8634031088580233429044))) (node (node (node (lf 11879456905) (lf 963886874261880904) (lf 11879456905) (lf 11879456905)) (lf 1414162721943142426) (lf 16577781975) (lf 8412535038512355262492)) (node (node (lf 1286173) (lf 8412697199984778100822) (lf 1286173) (lf 1286173)) (lf 114912724082829) (lf 3277151) (lf 7896026211044618059816)) (node (node (lf 127005875314855) (lf 1044949472155140108) (lf 127005875314855) (lf 127005875314855)) (lf 1794139) (lf 1035945568885194763) (lf 963864884700430380)) (node (node (lf 11879702695) (lf 127557845729322) (lf 11879702695) (lf 11879702695)) (lf 131407277777063) (lf 7822338305145354944536) (lf 8634103146174271488052)))) (node (node (node (node (lf 882795696851353736) (lf 918834385984782390) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 797232803100295312) (lf 8781650089261079969866) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207851638955) (lf 1026904284635856920)) (node (node (lf 12147990677) (lf 128650914381896) (lf 12147990677) (lf 12147990677)) (lf 1450145) (lf 3227925) (lf 8633995046589074866204)) (node (node (lf 14966595743) (lf 1035953265466703968) (lf 14966595743) (lf 14966595743)) (lf 16040714439) (lf 3441009) (lf 8043735271623384268840)) (node (node (lf 128104984289445) (lf 1044931880639922198) (lf 128104984289445) (lf 128104984289445)) (lf 630813) (lf 756688305114120216) (lf 8486322028001467220020))) (node (node (node (lf 95118293082253) (lf 1053942375477149750) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 131407344877742) (lf 756690505747988508)) (node (node (lf 1253401) (lf 981896877006602316) (lf 1253401) (lf 1253401)) (lf 98531217785703672605851654) (lf 3211569) (lf 8634058096983858167836)) (node (node (lf 10805813393) (lf 1044923083607244808) (lf 10805813393) (lf 10805813393)) (lf 14698602707) (lf 3416479) (lf 1026913082071089192)) (node (node (lf 128655344107691) (lf 972885282389524512) (lf 128655344107691) (lf 128655344107691)) (lf 1585320401457250336) (lf 810731500642664472) (lf 7822338320538517733428))) (node (node (node (lf 1187857) (lf 981886981401952314) (lf 1187857) (lf 1187857)) (lf 3691323417) (lf 1728691) (lf 7822230220953321111580)) (node (node (lf 972861642219094152) (lf 8486484175180238897236) (lf 972861642219094152) (lf 972861642219094152)) (lf 129207314800843) (lf 3547567) (lf 810740296735686696)) (node (node (lf 15369314469) (lf 127557845450760) (lf 15369314469) (lf 15369314469)) (lf 9076798002144061571270) (lf 1035926877187244043) (lf 94564443029548)) (node (node (lf 96768634470540) (lf 1044957170347261988) (lf 96768634470540) (lf 96768634470540)) (lf 128108474179749) (lf 8633895965198249279512) (lf 8412679166894570913844))) (node (node (node (lf 7674638256168252833928) (lf 1035944469373550664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466155389082) (lf 7449862207) (lf 7527109337371195686940)) (node (node (lf 88521223397525) (lf 1035945568885276758) (lf 88521223397525) (lf 88521223397525)) (lf 114362968260748) (lf 3375461) (lf 8486322021404397453352)) (node (node (lf 126456052383911) (lf 1044925283435839508) (lf 126456052383911) (lf 126456052383911)) (lf 12765570287405265141786) (lf 1035953265466703883) (lf 8634058105779951190060)) (node (node (lf 12819226795) (lf 999917876343980080) (lf 12819226795) (lf 12819226795)) (lf 8781695141208057757862) (lf 8486421091800106762264) (lf 1053941276905127988)))) (node (node (node (node (lf 581639) (lf 8412670160794827784246) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1071984268622544976) (lf 3959873587) (lf 3959873587)) (lf 129207784521898) (lf 8486529178191163850776)) (node (node (lf 954862087519273109) (lf 8412670172889455689804) (lf 954862087519273109) (lf 954862087519273109)) (lf 46734412161093) (lf 3244321) (lf 954848889352650780)) (node (node (lf 12819095703) (lf 126451891093600) (lf 12819095703) (lf 12819095703)) (lf 5436448841) (lf 3391859) (lf 8634031081983163662376)) (node (node (lf 1044931881915957384) (lf 1044949472826228758) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6510338127) (lf 8412471985918548705304) (lf 7527109350565335220276))) (node (node (node (lf 13758603405) (lf 1035927977907241014) (lf 13758603405) (lf 13758603405)) (lf 3691307031) (lf 24696963152) (lf 756690507358601244)) (node (node (lf 2214797321) (lf 112158239883340) (lf 2214797321) (lf 2214797321)) (lf 15436792007) (lf 3424565) (lf 1053928081825988636)) (node (node (lf 2885984291) (lf 1044926382142177288) (lf 2885984291) (lf 2885984291)) (lf 118761551708356) (lf 3441023) (lf 810742497369554988)) (node (node (lf 26941055131661) (lf 127557845647392) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 810731502253277208) (lf 8486421107193269551156))) (node (node (node (lf 2214731785) (lf 1026922977675739194) (lf 2214731785) (lf 2214731785)) (lf 8120606761) (lf 8121147495) (lf 8486313007608072929308)) (node (node (lf 102815008792731) (lf 1035944469373648980) (lf 102815008792731) (lf 102815008792731)) (lf 128657491853515) (lf 3375445) (lf 8043591156435308150824)) (node (node (lf 1026919682631073957) (lf 1044926382410612748) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9076798002144061472918) (lf 1035940071326973963) (lf 918828888426643500)) (node (node (lf 3288719399) (lf 1044931881713664038) (lf 3288719399) (lf 3288719399)) (lf 125909249589412) (lf 918817891968155672) (lf 8486484157588052852788))) (node (node (node (lf 29139004497941) (lf 117654187327560) (lf 29139004497941) (lf 29139004497941)) (lf 4228341807) (lf 3482023) (lf 837755300651417628)) (node (node (lf 87971467575436) (lf 8634112172065223917654) (lf 87971467575436) (lf 87971467575436)) (lf 5436465223) (lf 3539301) (lf 837761896110571560)) (node (node (lf 2751782949) (lf 972874286467776532) (lf 2751782949) (lf 2751782949)) (lf 122060489244826) (lf 6346382606463792283672) (lf 1053936877919010860)) (node (node (lf 16040583343) (lf 999917877283504190) (lf 16040583343) (lf 16040583343)) (lf 128108608659625) (lf 8412670144302153367576) (lf 837769594302578742))))))
set_option maxRecDepth 524288 in
private def p19376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135c28b4af989ca0d3a57bc31f087d2bd61cc838095e728a423d44e389c614c423a4af189fa1302577c3bd079d2bb60d2840c95d70cd41c14ae988fe10fa573c1a504de1034264c50d09a1121613284c90909133e55584ce95cb07d40ba4ae383de06440ba4ae181520ccc1ad835d014b0c5415e407b80f6029256fc09104692b76232847a95b7045c02a4ad9862e0b0256bc1ed039606ca4a1cad71286061c4ef4ad78306063c49f4ad58a72149a569c3370aad2b461de83d0959f110454ac47f0a5d00d654a8034959b07dc02a4a4b8836292a052c01b014912ae026804b08710776109803b03ad069e0ee820b0956069a2a1c119016913b61a88315058113ae276854309d61434213840b1597111423c4a2b850a0894139447d945611f2563c0430205264e11e899292df0eec1e7457b87d215e627884f68aef02341184575866e0dfa2b9c42708f515be13d8a8c8ad30cd419f455f879a156626b850a8a8f010c0ed44e9828608ba176c47f088500b6016857a806311541ef402f866a0d02016c02d0a522a9a016cac70aee1424016802f0af100b6563857709d213e42a3845d005615d41c68569005a0d1414e838f079a11d42af83b90a5e11fc2ac8401064610fc211841905e20bb44b7402d805a00c41968335066615cc2b783a106ed2b2619a8344958f15d42a38ac7071a15a255fc45d078a0b541be8abf08312b1e1c2838f0ae6157c19a8ac5854e0d12561c47306c12b060aa8234957f108c55ec39908f12aee1ed8ab9802a0f6255bc33306812ace071855185aa0e0a2a3c5470ad20e342ba45478a8e2acc2a84ab5854e0f7a559c3910ae92ac623980a904952abe213840e955b0f1420c4aab8a5611d2554c2d506f92a9e22e84748aaf038c1bf45478136023c2ab82610a8d2a9604c834495470cd41be4aa1835e106a54fc3c507b52a76111827295370874137402f806200bc54b4a998a56142a54bc3bd08212a2e0fb8271151514ee52b805489ab141422541e5822e01cc0f24493878e1062141c49309aa0a0a29bc3a50a5b0cdc1be45258232039a291c0ad016a0d4c06d40f7822203dc0734521861a10ea28ec333067d146e110822e8a2304840564497878a0f62244c28900a904a60948034856b0a6c15a4087806a021c24b848889170c2c1d7414189160502281c21d04d512960ff843a89430c5c15e448b894a131c13241298916128409441a9805e06f409f81a8890f01740e18486849f02bc2398248848f091c228824e856f129c15b41a983ba06a2243c02b090d0d661ac835a804700640114025803200920b2c01d02c90ade00f82b6806b00ac01a42b5803e0ad20b3c01d02cd05a600e816889f714b429044f58a5a140a273c52d09cd135e29684fa895b14dc25644c58a4a131224bc525092d134e26b84d28967135c25944f389ea13ca276c4f509d9138e27a84e289bb13d426e450d8a361432282c51b0a09136e28d84da89fb146c27e45078a761472280c53b0a0d13c629d8500899313c426444ef8a2213ba263c511098d128628884a08897148c225451d8a3a112a25bc05f003212da0a0c01d02812a1e0398a38896f2a1c01140c18226030405644b18a3612c2062c113018a02b2254c063041506a625481a8895712dc2554a83875a0ebc3b6c3370705135627884d48a3f0e743b64491823a147a023c491008d147e03a81e5861601520a0c1e5028102960238a830149028e05c80a2891b14dc28f844a8903120425c412d808e12340964a87950e04a254ac4810911069e01781a6899b14f424cc5370999028e00c805f020e04a40518499093d2a4e1b080c706ad29260f7817289d314dc274452b8a5a14aa249c493008d138629b84e0895312a4524820a952305bc1244a8f82960722546c467073a11f2545c11b051d2a2610f827d04d914e629d853914d9128e29284a2950f127c240c5250901132e29d84ca8a6b014414744d9945213da247c48f008d129e25384f109b1121e01a820b090e12de29a84b6950b0c1c02a44998a4a1262541c4990a4a123a24dc129008e1236246849a893b04a4043849d092b14d424a4a8180c612d2299c53d0a1314dc28441418282059225ac20b008e12d4246c533091929fe025828e8a3307ec0ba447f88fe146253ec45d14f711ec53cca2b08e929de037821694eb0c6c1794a7382aa08ba52eca5d099500a601480d894e300e417d4a6f88be11d2536c45d08f912f629b84bc94d70234534434d88d60acc1a64a69844208c2533c46908f929960468a63844608c2530c33306c6297e047834094bb14ec25d4a5b812a08c2508c4290566284250ac2b314291486290844a89cb14ec2724a59836a09da25fc52d097d295e09b803901fd29560fb81b294a707d40da4a51854e0bca527c2d505e50cae23c843f0a7214ec2894327864e01341954a4d84ea09e40fb81b494970c3c1704a498a6612d2523c04d00a204ea522c223045d0d66237835914870c3c15e4a41861e0aea51fc31105c128f6226845306b501b60368113018a04ea51dc0cd06d928e6185832886bf0d7c2278358946f0c2c194804907590eae18482bc87530eac02883a8946b0bb418382d894670c2415d4a318a5213e629b84f8945f115c22781190236092a516c013020528ae2938a298a7614e2513c1f502f1289618f8323117d) (ReplayFast.packedGroup 6 0xb82362c22518711a961428a2b08e62f7a183c8e107221a92061c0c3060e1b141c688ec8d8b0e3436246cd82ae0f7a362c25504c2208430082851456294c1238b51015211c45b84307860e030c470864d872a1afa183cbe301860c1c31ec38d070a2362183cc0311c1030e1838b530186163e49083910d99030e1838b53066a18f462080c3053a0e443268bd30d89030e1a2833f0722095413086710186163a620c77f1232052c12a8837050a28ac5298b5108e224745e3c96f09fa2dce2978a6e8c7b0c1c5a9863d0d93310434bc391071e1a5a31ecb7307220a9c31e86c914de10a4345852f15d30c8c574463d87860f641ff825f0c792dce19a82a7068a024c5e34307860e2dcc183892096e70e1448a430796e60c1c623829d070a1ddc5e9890c988f2dcc12a8261070a1adc4178613188b28ac142808f14a60d142278b50860f0b7c1538307068a310c58d430788ae29341708051060e30b40744c4388aa29341708051177e03a25e9cbd3164d030e51582850186294c1234b7385c2014c0da8a2b16e522d61c7838511691ade1c883850d6d310645e83970d7d23be1cd88ee91630e3c1c288b0987f30fc1c48385117d30fe484838f116d30f6224822c9877023c1b54c3997be09ca61bcc37070a2b7448f4c3795ba244a61ac90f070a246a619c3a1073623e2618c6b912120e2c36046b9870a0e4435c4c2f8f760e243ed4c2d807e0aa417d4c2b8fba0e143f246598cb2196c1c587da8cb30e141c88658985309842e94c2784aa20cc1c2882c8deb095412f86f4984b0f3c611ca3108e930861128b1489af0e8447a43d1897e135c1168c1707a1307e129881898330cd460c4c1d84aa205a60dc00b05f5306619f8013005d305e14e807d068930563f583910cc51a666098699071e1b02609c397072222fa34acc13071e0e4434a4c1391720e5c35d46558caa1eec1cb865a8cab0e3c1c8865498230cd4607c01500220d1256ec42f15fe14cc56e476590360e1440e469f8eca0e143b3469d8d3a0e141c5869e8d3b234c1c8869c981b102c2998b2a97ff0e545ff4c0b84720d3a604c25b0b81301e09a8102980b095440a4c03870e0e344834c0180fa08b25ffc387071a1ac25fec42f08ca11e25fdc2550e912fe612a882a97ef09543a34bf5850a2f5e0b78bd697e71b8c12c879497e30e1c1c687da97df0e1c1c9838d115d2fb61ce847897d70e343364be98a5e14141f34b8d877e10bc5c64be785560f825f2c25510392f8e071837f08ae2932581c33716052f86515828517bf294c5a84bdd84aa207a5edc25510251d2e12a874a97b30894142827497af11c45a8468f97ae2f64347838f0d3d2f661c8839711392f5e1c9838d072a1a4a5eac15103a92f4e5188aa697a32b0c58180a906d92f3e06e8574979b0c3c16d4bcb860e0ca25e4c46f07f91fce3fb8ba90fe52db65b68afe8df3097c37c4bc784c2186a5e2c2e1060e0bea5e1c42717830e845a248ef873a23ba5dfc2a915492ef628584d7161d2eee02880ac977318541298830976f08440ed4bb597421faa5d9c3d907be05442024bb18a02144a5d7c0df01fd2eb612a882e97570a741ec4ba9885229f25d3c24b174b04640744ba380e60ca25d0c3850fc52e7e2848b9d8a2a10fa5cdc21102a2076a5ccc465085211e2474c42911d123261cd839d11912e5e12c8792972b21ec4758a1511a12e4e1d088f6972310bc5a240d9816a03622d1c26104be168a5c7c21303b52e3615983e69717109c5a244118a1610425c4c0a1069d2e1e2138a7c970b005417d4b838a1a150423d4b8185562dfe0ad83de96fb10a456e4b7b822201525bcc2ab05f52dde12a883296eb24845b9c255106d2dc647688e916be233a5b7caaf16db2a6453745598ab20f3a5b5c2590b692da612a826104be16525b3c12705312d960fa81b896c709544104a15885e28525b0c4cd08f52d7e2148b5d873a2d12291c1210a452b861b18ae0940b0c6c5024b35966a284a21bc11d086d2d6e0fa81b296b3038c1c04b57863207e402a4b558296071a5a9c0e316912d461128248969f051c4b74b4d88ae09325a5c191149128161638a0483cf04f40f3816496930cd41bf4b47823a039a5a2c45d14f211e2250c3ed094100d602c8035004510de1888379075910d621a8053086d2d0e0d781d48af70eec4b784290af52d060f7817482cf0f940b3412981ea016c0944a05940a0b245074b3f87b22cf6229834496770db459cc36b166f0ccc1a244dd952a10fa165c4dd05952cd61628a0a95c311cc5704b3387860f6a598c453089a0d7226ec4dd0a612cbe203840507860f7a1fdc3bb07990fde1fd844d07ed2cb61998ac49657117423c4b2985aa1062086c04305f501ee086807a964f052c1e94b25865e0d320bec17d030225024b9c13b12e52c8e07180fc806300c4117441587860fe20f4c415082e0fca0b3c1e902cd2c8621883c707e52c7e17882d88937042424d4b1d85a214da58dc2ad00220f7a58cc0dd059e0e0258bcb171632163404186a0963301fc04285fe962f170432e80810f952c561998b1388e61162588c2a3161f0ef41e64b0d815211cc585c33706fa290c1b04b09881614cc23c4b0781fe002c07e4b0585aa0be2581c47306ad2c0616982f68abf109c1de855f08152bfe21283bf08152bf602181d695f7)) (q (ReplayFast.packedGroup 6 0x2bca283c38d09f7238c5de87d109f6208c2838bd889f723b462b83bd01c613ec13a827708ae068c2ab839915a113ee071827b05120a1c1c788a514ae01541688b1d0706234419684fb0a7e2a325dec8e3183a315a579ca2b050a294c362847317692b462138c650a6714cc2064a31977a31b2283c0e318ad13be23a8a3115dd0e8e5798512808f011c27783a289770ef4197850709ee12ec568833b045931f638783890e5131ee01f810298b7038c62d4c79866a0b7263bc32d07a113ee10d846d09f531d606e80fc95972b2c20645598ab231b2639c38d0ec931c61c6869e8a3f0e6c28f4c6f87360e743024b83970631b61de840c85bb038c2ab838305ba316262dc08b18b523561c6838511a931ae1c6838510e131a61c683850f8d319e1cc8556949b038c5264aeb81c62baa624c1fd02e508ce02683ae8187030c1198c1d81c6307253ac2cf14e90bb610382ed154d2f4e10384408a57109c295423397a6088c1194c1d84462932119c09702ba08ca5edc39d17310c2e007810081873074061830b17b61ede1c6838f0f6d30761858c4917b70c2c0618bdb17cb2f941c68c1c98cb109c2348478983b0e3c4524be591c60e4c45f4bdb97a60c2c5f280e317b2030c1c6838f17b52f965f28bd301c62f64185839318392f965e980e317b2030c5f24c6386220b6a5f7cae9152b2a5453743dd87860f7244dcbef11352f4e1858bd3018631863dc8be38f920e1c3ed4bd397a60c2c0618bef17c5317e019810297c72f8c1c2881b04aa236a5f1cbe511c52f4e5158a5317b2037c1428b51048e11cc057813517a5226e5f1838f070a226a5f1c89d0712234a4d6c861071e21ca185cbe314ae0c2c4d68b1d06522de601f8b7898bb11a423d4be381c626b25cac42707362d125b8c25f0e09296610381c4942b095437647f384aa1bca29cc38d070e242226fc3850e310c2e4d680e301862f8c16e8399075e014c168831506320c2c52c8383053a09ec196844f08a6115c13c8a5307fa2f6462e807d09be14e43f944df86ca2e5450a833d09be28a45468a67105114e612a8c5f16e20cf429c84de96e32e1c5b84c5f970e20da50ac891124223e450a891e972b0d945ca88ec86170c2c16882f295ab2b545534c5d935a038c62dc03f0201316618883ae935b0aac4d64c57870a236a623c13501fa150c06a42ed85da14ba5e2c2bb07ed29c60398a708b5309542d44bb597b20a1406f80af048d26b601f8b368187311c5e280c3066a2d4c0718383062226b2061c0c3178a0a9c5da4c5586420c8c3d34c538f22314612d85bc989f1e4c12d85be989b0efc212840c98770cfc61d8344978b2f14625c3351549312661687ea988f088c622c09b0461310e1ce839b0fa52ed65da87b9185930e6190843e985b1eec3f487af084e2a9c602c31f09b91fce5c387f2978b2f141998aa4978b30b4061809b178a1ee46024c2d868e30b41b54115822a03f2616c34508a630b261bc1ed00d2085a616c3df026a2f7e0068102978b2f7c5e28c2d06d60cfa616c457149a03ec59b4bdf811e04d41a2810301fa114c55a800717be150c0694c058fb61f543f48bc30fd51ee61c783850f7117c61c783850be120561c7838510292f1659d8346966f2f1417c41b583da06d2413c46108c6209a528c60d071217ca061c0c3066a038c1c18b53062226b455245d784aa09842eb49ad854e0b6a1bbc25310710b9e12a83768187030c1738a51166e22d461f838513592cde1738399166e30145c58908980b030c1738a51180a30fa528ca3714a10b9e15682e6980f0e74233842708f1300e30a8a6111e526b64d68bf9884e0c8429549ad90ca109c191852a85cf0b9c4d68c3e977329845dc48a7884e10fa173c2e7135a0e1445a8427168a0e74130838f114e29842f8461384c2184a5b7c42906552a460478c06942f11c40b783c307fe0fd24d6c0c3180525ae2138b2a86e311c454842e7966e0dc421382e7054e22bc441831f121214ae21f82e98a2e14ac55342e79212030c60188af17f2109c5ec8a2b0346294c1ba844f08e20d1421a890501f62dbc17482e712d50dd61428b5086e30dc460282a7187d0dc659b8c05018630fc52882f900d626ac18d842706e203ec596837508ce23e24d5c30d06510dd65968c3306550dc61b88a1706e626aa1b8c37106ea26b2602c2ad0186300c12a826107120b7c62285f2980700fc17c4bdf97b228ac14280f917a706d40f68298966f241c4908b37054e2d761c488bc966f09541308837188a186a574c429087d23661fc83f5086f0c5c15d40c381860c4421b83ad05bb013c0918a588187030c16e88d916a60e3c1c28ae9180a30fa574c427054e2f4c1ef814316ba298459b807d17be086c12a822d11122ba42604bdf90622f0613085ce96bb109c5ae846904aa23cc1ce832b064622225aec83116ba209246ccb5311b12b76129861c85bf20ac1c4881685bb0b745a982df09d70ccc5df437784c2174216ecb5311b20b745fc890885bb030c5a9842711b20b3c1c48add04f62f0416e88a900a60cc41d08a5909d603741bb4bc181862d4c21388d9178211a412a8c3306560c6c6164bc190722f044134add87122b7460e8c3e95bb0a9c56e83c307b20ffc5ef825504a21cd25efca7d10712b7656e8c3704aa20d25e9c4531885236651581b500a6) (q (ReplayFast.packedGroup 6 0x2b0e0558ac2952f00dc07f4a4d878a2e02488c32905f512261cc8b44850f0a1c244490d884e0caa417c5770bc120b623783f4904f0944412c2530b491fbe128872c8a230d7428883568f8f150c07e477d88ca2402369c14b02921b4a3bbc3bd08151d2e0cf800703351a9612d86008b8b054c1174507884e139e5678aa684330a9410c44bb80fa317a16dc14b097509e627c8b9c84330a8c43640c38432030c13c891b09ce141c10c80c304f2246c16d87e50b8a298413086168b8b030c10c827912360b6c3f2850704aa20cc5158a530b8914fe12a87e48a0f086406182791236139c10c8279018623741c38a4d1205139e111822516ee1f9216dc21904f2030c48d8bbd0aee20cc12d861684f308640618279070a0e3448688e50186086413c8925066a038c5a9838306220b6c04d87ef0e96293216ec0e317b109e616e8507044a088c13c8219018614fc1c68507044a088c13c82190186139a16ec507044a088c22b82790432030c16e8c271855141e10c80c3149a0e14283882d0d4a086452680c304f223bc5c5450784f208640618a4d0a0e095461545c586ea113c5da808f026a0d142d4c00f020514fe53084e88a0f311410c80c3149a235227dc8cd073a2e2a274c4e918521e52274c2551811139e5ee87ca88db096c2ff42798186086413c87f108da115c1128c350432030c41d84fb05ba2984129862288db08640618a4d186909e61118776843309e4111822508da08645ba87e88433139c10c846d04f2089457a8bfa89cf0864273846d04f2088c56e846d04f2088c10c84e708ae1f1c16e421984f2115c273844b08da09e4112883908ae08641de84e704461fac3c0814b07a214fc28344e789f611b413c822509d2139c12a8557903a14ce1c3882a89d311b413c82230f922fc4273c4fb04f2115c274855688db09e427385a90a6611b43a582250b891d2e112845701c6155c1c1831105b6023c2eb453389ce09e42998223070a1f82299c2790446139c3fb85a908ae0b7453085328b8b09541c2882e8b5309e411284e709f616a41c68b628b5309e42738223071a1f3a299c74b0b89139e13c822508da139c3be853315ea29842d445338efa14cc2368279044a0954639477d84f2088c112846d09ce14cc3be8a61070a314a3ccc21500a91df62998279044631a22acc25b0b6d14ce071827908ae0e0c16784e715a60e6423683bd084e3032274c3991715139e273827908ae0b74236822509d22e545fb44e9972a209456844e784f2088c22b82dd18862e2c236c4e909ce11b427d8279044a0e145dc44e984f2088c5d084e788da13ec13c845716a6038c1c183a501320b6a236c27909f6115c16e844b977e30fa16dc34502020bc416d427989d2139c13c89210186310213cc46d0d4a09e42368a610896139c17384e888db112c1de84e7149a13a42368a2b0346294c1ba845b08e215643b787730efa0e84217853308f1156622584e909ce11b451581a302960ef4213855888db2fec0a5882709dd112e273827909d2112c530861d0d4a0dda225c4e909ce1e040a58a4d121223e41988799107211b4225479989ce293448484e90f02052c5158a5306ea30cc238891f12de13645fe444b877a086c22584fd15dd09e627484e7018613ec620827909f613a4273845d0f320e1c56887728f331174568876684f313ec0718279034609d413d8a9689d3139c2748799188a1fa23ccc4e9149a139c488879915bb2b743e3ca610f8d2b763ed8bc30fa9244662284e98f32139c27487e9177a15dc41b861b84b6186a274c4e709d21f243cc8b8717e209ec07182748f8f16fc12d8af30f2513a6274879989ce1fac3bbcc4509f516a613085a889cf0e14273474b84b61a943cc4613828e13ba28fc0a1048d139e3a5851f09ce29845268c030c26139c352874b09ce293428f8a6118061174568874704b616ba3a5c4e70d4a2b742738a4d0a3e29842de8c0304b61e4228fcadd1806139c28f8a4d0e960954352882e8e97139c3528c0308ba2b7428f8a4d0e9518f60f080650969147e52687c7149a1f84553852909f22c443d644e798062b742738c790c7a2eb45158a5306ea11c428f87771222052c5e3474b95a22fda31ecc4317161f82273cc0315ba1d2c2738bad1456294c1ba84710c7a147e22e8ad10a3e2e443ba4bad975a2fdc57ac45d15a3052c27744e798861f842738a2b14a60dd42388b910fbd139e3f083bd0f8e1f4c197845d0f22319429e853f091a139c605474b98062b74071827504f22b440718bd915ea1d2c0d1827b01c62a5a57ac0e317b211740a5838d09de2d8a568c0e317b2068c1c6878d0f8a1f3c1ce8ad0952f2a9c29485270a1228a454b8a6d059e2bd257ccaf90a4d300e1c28c0295a30ef45684c0389f62b7462d8a4d0fc6300c352883098070d241298c0298b713ec56e8c790ef2245447983bd0fc6052c1ce8c5b106228ac0d18a5306ea11c4489842f0a662ff262dc467077a086c632853d0a7e31dc2464c1d802a0d1256ecc45071a2b72412c46108c6209256ec4fb0aee2ef456e860104b6208256ec4fb09d3117427484ee89f7030c27d88bf92360e3447345078aae0e6463244fb89f6307428387eb190614e41128839072622fc62d8adc990713ec5268538990304d463a4c7f884e103260ec4fb183a14e25dec2230aee) (ReplayFast.packedGroup 6 0x1adc35f838b120d32361fe8a410831322e00180d2990f05bc2004c738f1a096436d4bd784be2e5a5cfc25f0dd92dce12f859e96cf06bc5154b5984aa1f2a5a3c5c70296188a56ec6a70106198a555c00301b52a5610e81a504dd29ee1e3841a94f30a8c2f349fb84062e7a4f8c35114812586124824d023e2c54057492d866a15ee1c18b4706f90cfe153833e890f0b545ac401f86320c44249401b823a258200cc0190036007c49641e183c2121a240c57b031612021aec33308e602a41ae49df80260cfa4d4c27d043e09aa4c6c44f15b925160fc81b885830c24160492f925e05fc0c489de925f27340c189c4833705bc0cd46ab828a051c3f841ff83fe10e205dc0bb017e24ba240c481041515ee0c580228a9f09ec5b3454d843e09b228bc1210165069e1228298827f04fc0de81a682e707d40b94221844213d6008823089b30f0c63944d584220752215c00303310e7e215839f08f112d61018442895f115c228835a885b109c13c8aee85d70c7c150828f887e2bec1e6407b90b209f4419406d80da01ec32d81530c6d0a0e15181c598460f4a0c9c57b04761362065c16f048d01ee036863700f6032a091c4d507cd032e31b86c104aa0984336858b0196048c0c9845d038a09ec53d41c582860a0c091819308ba29e40e28478850705840b7857b0d7907161cc824715ea149435583a1178e1ac435e84710492115c1bf4193884610a421386bd0d7e05bc23883c707e9048e0c981230d7a11c40e28423084e1afc1e3841b09260ff45208af5029e29520e2c45d14f211ec23c827b0732091c57a82490a4a1aac22b83a106fe1ac2091c143178e032e0ab86ba80f71b04134814304aa19b41428a2b03462f5c35e8429178e1aec03d84290a9e15340a8864b040a082454a8ae917522d140878301050501ee0a184410a2a13e4256896f0d7605440e2864a80db18dc360845d131a1aec643806d0406084410a820f0c9601ec336851b0cb6052c0658a2b0346071455584ae8197192c06585150882108c21386bf0366106a065c14b09f212b45938aef03920a7435f803305d61a4c17d832905a60be203dc6c104b609542c58adf0cb501b64c686bb0c6e1b046438b7300f60664036866d04b609542c5865b045e08d45228457012a032c091829880db0664036827b050a19f414786c108ba11d45c38a7d0a521afc21184990836068c281407b8d8211742a786370a9a058403d816f0d7a0eec214857b07d2141427a85410a2e2e645be8ae90882043c0f084b502960a3e28d865a80f71b042a7866d04b609542c5865b045e08d45228457012a19f40bc827d00f6048e147812302360dfc15b407b8532032c099813901ee030406681a100aa0fc417e89a9128a29f456a89f1133227ec030842d00f52dce360845d191605840b686bd077610a41f4850516e5322e0cc8c8b0cda0a2c0364c8b8d82095432d8c89800a08d2036c24700da0a62643c6c108aa08bc32d82550cda321c22a844d049209ec5d486bd078e2e1c35f4c878c6e26343608455045e196c12a866d07721aec22e854f0a9a05840b786bd0af610a40a583e90a0a13d42a0851717322df457484410c7b0c04087863c990b04cc63bc28d0531263631b8c77190a0f6c1f0845507860f1453984350cb6276411580131319321631b86c107fe1af464383c507aa1afc6428bef16db29d45b64c858d0e32143604c878c6e0ffc35e868707be0aac642c69319070c7c5f74c79863e2ba2165c2cb08e931de21384290d7e1af41e28c7387fe0f6a26ccb7d09b225ba5ffc13505311bde37282550ded12d6032830109692e7e1de84fd0a1a2ffc1e7440b973e102a637c1b10356030a039c11100e62a12632c11101cd2a861e2841a860b0e7456a4167878e2a8209ec305027a059a631c21d04d928261628a0898bf0e6456a4c5b9556145a62cc455089a09325ffcc6d0286068c0ea469d967a0f7a2bdc4650af50f9602182f8856f2ffc34e41e78476079a0b3c3e5056e059a629c213041a0152622c14d148931060ed81d9041a06e2619cc3304c2098c36d4c338b76097c2cc4b8f806e2e3a617c41b16b60ff2614cbfb042d2cd659a8956984f290c1d582f2981b0a9c1ec4c0b8f7230ba3bec45d0ef930261be83830a6e047402a49ad935a0e341c98866980711c41fc4bfd866a03b24f5c11101d92426008810291a730cc4698908938f23ac21788ec830327544ab818113c925960d281c49097212c42a83891099212e1c2838f10952586091827492b7256c4f589650382272a4adc95b037a070c4b0495b92b606fc4e3482d873215d21fbc3f7105a2902589c33716252f164168bc497f707b40f9841a97ef07b40d94bdd823202ba55dc3c515752ae622a8ab89787095c12e879a977b04640564bb9823603b2380c25f0e0107de0fb81b88fef1fdc3a14bb581360d145d6c45704612e761268249023e02ba3bec4670ef92e5662c83828697290c631835680f70d2c03d424f849e091a5c8c05516ef0e9c5bac0e106fd049605381248fef1e940d287f688fb1174553827b08f928065118a0108ee2882479c335070603ec01748d3873a23ca1a6c8c911a50cc619883a106992d8e378839b0de52d4e02182f695eb02a41234af3811a08d256ec4570491234e46583a111a52b46637860d0742181a567c0e10705)))) (q (q (ReplayFast.packedGroup 6 0x32ae007800d191d2a0e18c8a82843321ec10c889298bf0d8c01747ad84aa1eb23cec2550f3927ae4f58102980b301423a46e38e6e0984371429b84c2198209ec29b027904be14b80d2825709ec62f4045825e01140954a31834a28c2654c09b0689307604d8346932b08f411d89949337266c4f14a979652114c5544a5b831624f2507c137152d2826009830a9297307411a484f929625545048a0e87f3115422883f91892213a0fcc419083e07e40d94a0594b6115c04a8ca90689254615081c4929728144a5895099530254621c01504692cfe2a18c8a9533087c10e879292cb0a9c59f480b8f62095440547db98862a643ed44b3896625924a7c94f04e603b2653c41916ca075a652c0591925328e00983de9767054426c83c5176532863f5851910b9327e1c7839700d930661b58c18993b06bc0eb4c9b829a08d2626c86b11420a8c4604a9987421f5251eca6f15323132040c0811479266e11f899a848b0e5c1c9868283f709140fd4c978e9a1d0c12985b281e3013c0248216810f01e4078808687eb114422a83f4986f0bdc00782f296630b542494add867e114c55a44cf880a2a7a212c093084902162678a9a8103029459840598866124a011c059004501fe0428add010201fc3e840858c06164404285c68cef21341c886768cff21741c8867e92230104154891098130e3432d4359866e0d641be41d3832a2d940e94359866e15d4292835897db289c0bc81fd15410d4e1a985250ae9251622a845116ca25141fa4bcd88ba1b0217fc46717d90ad617f82b4978b073461b435d86c60d720f3c17f03cd2ee608c80ec969b0cdc604482784aa209a441c87d073a220a51fc09f002615a2501c1b3192e014c5e282bc84e309c45dc437986f228fa2abc44f16990b16162855714051fa65e68aa28fc3080c18d84428f9f09f45d447c188520e8a330c7e9072219841c687cf071e1f041c287e119330cd45df4b89865a2e2449a4af995f211d23ccc20f0f31155e2ab8a0c97ab08445ea4af1879e2bc428c4927884e10a44934c97836e06cc1e3805305792e4660482d7172132561e381b884f3109c13c8b0e9927107c20c81f908750e8e1d1843e851f10a41474519843a08b2126c24b0a3209320fdc1fb02f1319e1c8864695630a141128ab0987b087c24644b7829613e425e8c3d079d041e4f684530aa102e605c8107096d145e1a9851698af0cd416a857a988f323c0068b049803109c6364bf1802200340804be9834a3132014c13900512eae0b5828b15e913261598be914dd103620684c904d52c7e20f81d906262c7a49dc9c5030e05fc49d4adb835e07621dac937076a256253cc2a906890886110851a92c7004400380d68d0b0e54342431186222b6a0dfc1bf12ce25740de896291e323c41ce890494e7000c081494f844a03b249ac44f08ae092a2bbc2b307d5155e16282c9129d0a3e1dd828e817702ec49a44e3866a11741a2829d0d81136e10e814b152a06945aa80f10459116e199833e884b0d8c55b43cb884a10fa1a7c44907720a9c55a834502863002166c29d059e0f92152c1a51351007e152847108a20b3411785770ba2098c3798a73106608c404d881d0286116c27783930aae20dc00f8816859b11c423782a508b6113c3c982e7026a0d3c047880901fa0d1423a8543053a14a429780d309f2136c01082cd063e205c1538b5d10662c9c3a4434f88e20a9440e844f0f260b9c09a83930aae205c1a782990406007c2838836803f11bc22785511552038400f434f84f62b545c38399155220da152c25504b6096427185bf0dc204d4237847108b6113c15287e5069e11d429784db188e0d941a28a79054e1eea1a7c3ff08de1f5403e808f0f920cbc22d844d08ea14a42708bab06790a9612a825b0b7e04d43ea845b089e11d4294852f0a4e138426d84e5054a315c03e808f0f920cbc19e8bf10796123411c821f069e319c3d14c5798f61eec53c83930f9129e61a280fd0f5e0a742a1831f01a6008416642a588b611d429484f9089e0f4c14e82a5068a1f2414187ae8f8f1f1c06942a588b611d429484f907a60a7457787e9089e023c3e482a517e21eec2a880fb1609138e22d8451046215dc03e809b0bfa1674539861709c611bc303832f14f20cf200fc01f075d27b616a841e8d4f1a9c1ca839111c5272600a8a708a7314e462b88e2849300fc15482f88387115422682488383054426c41bf837e27b40e089cc837f070c0df89c8929310d421d8313083d07b60f6894899230f242034c8f878a0f7a611c30d05c301d419442c386fe0b8215ac2c30569263e0288049065125260e5821680df01bc02a4121824202ba163c08f01cd0b161628949058e281a162c2c3058a254a49ac935017a263a2d3c5a71846191c0418640984701fc040873a8b4f16b42bf80850b4d044e08980ae822f02a41b241118222045c1bf49c5938a063449f4ab99572057a319c38d072218ca4a5c2c70586252a59ec15509b1215654382f6827f019409f484f88a211541f9419f82de067a33ec2a7167a2ad233cc84f0cfa0e3433c484f87220e5442746c198462c3a353c6a7071a1b02350c391071a1a8233dcc8f10aa0e4433d4c8f87160e1433e4b7f85f60bdc14e82cf0abd2d7609a808f158d241e1c783970cf922d645a8b5d120d1afe1568b7e8d6f) (ReplayFast.packedGroup 6 0x19a423184750a4e28a415b836d0cf20d641cc827d14d91ace1c283910d65207e40f838d10651da63bd838d0ed11d9604e81530469190e32183910e9105064f7814113c914ce3b2838d0a65237646a88dc8ceb118c23a852f08fe14a428484ef077a2e1c213850718fe09f433a4b7788ae17125b9c2610b992d662e882610f251ab647a83910d59210e30b83910b1914fe29f8b588f8f04d43e3453f871a14fa385c8430e320e3c3854b3f8fce0e343e64b2b82a62b7a477c2550d41175612a85d48d471a8c1c683950d791a8e46f83910d4519be1c2869289af20cc1c8866e823323bc26b40e5823203ec069401b81ca2cac1c0845700352cae072838291e323c41cd8b9290ff1a1c43f88b8903b09543dbc7b70f920e4c3dd48139026205c1c9881c9633054c4ef4821906e0e344104813871e0e3440949df812e08d2350c6a107220e5c40b466993be20741c88668947f0e441c786308d43199c1c7866c8ab31a842ac88dc8c6728fc319871890d722341c7886a95870e241c789048bab09842ea4755807a076a3a8c75107121d5254ac3c3181916562ca825504b6164a2cac6d504c21652532c45d08f51ba612a86e8947f0e541c6863693bf0e545f549458006068226ac14d188a08bc4a284d49357097c3d8496582d61d2a34fcc710d3e0e1c3b9417595ca05d246bc00d121120061e188d88caf200432b83910f91103e0d28a951632103a441c98d06f907be44188bb0726237a0bac17503de075238ec731071a1c72255c4ab135522860ba81c2901f0a34407424d88aa093244fc00907c10936226824c911f024c4b2445b86c6116a443c385071a235a441c38d071e2282440ca3f005d1b965ee82468b431b9413085a086c30ccc1b044d789ae240a43fc39311b91f5e3f2825f0e5d1c96392825f0fad21e6098887181c22c1a433c33716ed21860d9841c908f034c0048344908b0cdc1d38ac28fb72b4413087da90870e341c9870e8467012411946e39086098c371859e90872dcc2e0482f866a1162407c0a7048d20361a68b2a9017024c15483468497089412582749013075400681d6900f022c0694805807a040a401c09702050d064ef834090030e5460447f9844a0a145d38bd88f57085414c46098c1209843eb4687871e0e3444f45cb80fa14622acc6a1072a1aea04dc09b0ab21a1c2e5879d826a023c5308103167e03f2343c09b0cca09543d4838d0f5d1996404838d1005026e04d854d140a19941c88c6d0d0d19964338664813709145328a6301361e741c685e704b620223cec5e104b6200a341c2230b89153665d854d0d0519d609f843e8a9b32ec33a43a191060e6c1d0887e860b010c07f4245860a091434683911121091612283051092204413e879d0f6a094c2f6808f14c204d444080fd11222a3406e853d09322a221b9c27d1452132c533839906e615323cec2450bb7026c6218bb486e703745a44305860a0dcc2e5c68704aa194c1c887ae860b09141b9879d0b9609f412a825b0b6e29843d583050f5d172e2e58a61101220141ce8b4517160e3c6618423085220321b9c3730bb61a1a3d6c1a51801176e3d68373848a176c23184750a52126413e8ba914fa2b545c38a891352108c1cc837301ba068c5a4811b14f6221a3d6c2451012330c1c78335177e20022edc7f9048a28142ed47a7842210ac5db45db84b6176a122c689048a1e9c65788028f4f201c122880b101e1eb413e845d154e0e4c56a85290732126454489a901ba068c1bf832d187a0ef412a87a7020e19823d6c245101e0e1c3d6480f871a2022405c2451015201e122879c8d17109c3bb4245848a1a2643d8685871a2242122c807048a1a1233ac39110e5091633a845d154e14a4293849914521a24401827d13521f3c2b981a310ee21e412283c713da2182344c80f04fa29f42118aa70a4e28a422e87cf0ae60e54344868b166232f2407c3950cc919d642183950ce9201e4038685154e14a429384991452203c401827d1512299c06e839906fe115c12d882e901f2a9c2948499071a202413e8a8913522e1c06e81a3135a041c447480d901e20345988800900f210c1c6884689ff109c27f46858d0a201c43d83871111201e403825b154e14a424c8845108617845448135011a31d2422caa70a5212644228a8901ba0e1c2f28135196921161c388448d0b1a144388682900f200c1c3880690e30e541c58870964310c42198054861f10c4590830f092533260478135020603f40018bb901a5331e0b58200998b0dac01741c5853a0712661c809070a201a660c1a313d931b612d85e690cf096c2c245cb8f1209842e5450189ee140463646878cca0e4440446818d020e5c1c888668d031a1c1c7868093d727ac0804cbf805e0d1c504800f13d502f64ab80bd13452bae65f85e8910b0b5457547e18fc2043208dc88d070a221208ac11b022932fe13087b084972f741254cb390da08646598890997b0e541c9868099770e541c6868680e7010c563810d07ca01cc08047018e021ea25b8cb710f5d32e61018440996f0ee45944cb5811a03f2659c321140d318e13d8c628ab31564658c26104aa172a2acc5590f111e763ce87f8985f0f1c6174685870e1a12259c4b315dd27ee02181d889ff11fc4fd8440896712cc27f4caf84aa1ea258dc2ad16360d12656c2a91609)) (q (ReplayFast.packedGroup 6 0xeac04882351622003417a404f8582029409d809d00460ae4097823514c608c422b84551622054c0ae8159001a101c122804f05720bd40c5836d06aa0d44069813318ca04e41618b210c36106a097c13b014a0274097801100460ae45228197009f2e8c027412f802206841f88198814b04ec04e8b77014a08d45318b1102a605742038245031604bc1b640a5813a04ec11c80918022008c117845708a2024405242398276027401182b905c208e40088197948a2c441f08091080e065a11cc13b00460ae410782150422015400585c500461a0c1608b3d048a04ec04e8455162206cc17a8b2b06da062c1f68a4b074e0d6209dc09d057a0b0401182c9080a0b1400a801102ba05645318231048a115c228884f037a0c04011813b04720a6458e8ba28473008c09d8a3704720a62180c04d05c10b1604e8023046a08bc22b82c48593027445e802308ae114459581bc857b027415e84f5013a0b2415e8b1f07f10b2604e8153057b008c23782c8814b0db405282bd17760d6a162c4510589065e0cb8244859308d41178457058b02440de412f80460d5409742c18d1e027604e80230666252a11cc2390462115c2288a928473030451d835e81b303640cbc36d031506461a887e881b30ccc654404d80a6013410b407980f2127205ec2d9192501ee181830112990096191831f0e1d008e01180971586009403d8364804b2c44012846d004500960118c1d032e02f40c58221048a026c0c8810d0186293c01240bd8046263c05e8a6b026a036205ec023183a065c11c8b35131e02bc05e85e1071a179a11cc32714820c2417c819d80720ca20cbc4071632008a0c8c3271965062e5058a1b0592255a0c2c86d064222420c0c5df0642179a0bcc1b3083d05361d480b115a22862058c323063e17ca018ca4115b22ab2011c023029a00540588023013a00c2058c02300f728141b54031975a0d0a011c02300f63222012c3a107522882011c02300620094058807b1166068464784008163008c018802500f608bc52282350342066422883f107de002c5db8c2e80f7054c0184023806206040128211041e008c28d88b3045e2914647845517ee01ec058817908020672058c20f042a0da41228185058901ee52084370841008e0188181016205ec113800d0322065c1b4807b13462794011823f090906164c78c23150a124a0c0cb2b00632bfc018413d92b2061c4f34031830a00c40c0851b06d2009454f813d148a22cc03d824514161664151859e830b00c401284071166323a0c0cadf006312ac01841419292106a038c071185100c658f803106ca255c03d8141031e061c4fc89e504422d2a0a0c57d072a1662018c14106ca04cc008803082830d945c880b101762c7c4ab814113f2063c2ce838d0b3105061138ad704422d2c0a0818713c905f60c0817d127206144e5418193ba296c4e1403194d200c2096c05b025905de0bb8183030e25020bbc93d031e27720aac155047e08ec4cc41559326278209ec95713aa06040c58a4913f10096012830680f702c405e404f82760a62018c0b501ad009657f86a717260da41138031009e05ec03d80b1134602f4588836912ae04f42f580250bc6178422f83bf14de120c1978529098e123411c8264827b282c4ab8b3505920b0450d404f9726013c1b4803102aa146c45989d507ba282c0bb8435057e27940c08a2314262cd409e415582ba013e3538b9306d200c4027851b013622cc4ab8a0b02aa2cd2027c04f0957088c27a4155859228cc50d404f8d4e00c45c983690442005404d895714162cd41648a1b095604ec5018a0080631a9c5c3804f02aa00c4560404f8a6a08d40098b2e8097012c02745358d4e05745c3413b8a6a263c53f8328809f013c09d4b9395be001c56f8b9106ca04cc11080b512c52e461b2801101b52e1e200807b080d05064d189e5047e0502058c2210161008e4ab802312e106d60e581b4952b0d9454a4b7786120b82018c01300612c7e0ae840693d3061c4f44b118026310a57fc0051587001c11a4a95944627e421e8a1a94db06943b5453580a614d2501c315057522f627a822e9167004c11a48a9855a312a40acac311660e1445d46b1871e0e241cb86b08ecb1a9426a88a88d270e2c1c486928c6f1c3c1cb86368d7b1af41c589048e9318dc1c587288e8b1d141c687488cdb19b41c5882a8cfb024c33e464d87fe0f6216fc81505bd0c1e183838d0c990e4e3b28393071a22f24f7c07d13dd14761b1851c91bb237446a838712051aee481838b0d751cee39d838d0e7d1e863d0838d0f4527be14e8ac89173055c26c48a387220e542fe43e1965e0f8233ac1c102a219d2419c391106d1f863f085468e8f1d141c387468c7b109c2838b8712d618f421f476591460e3c47046a586460f2a348c32311710b9657f82e5079519d60ea81db144e10aa337c66f0d2102061e180808c372d6c5014511963e106a240c33717210186030848089ab11ac5c6446d82ba277a0e9c3ff152906f61b68510829b027411a407b80f60534522807b029a06f464d8211001600140e98198837b135403dcb3d04422cac3b2809b06d61a0c22e84750a52142427c817b106601ec410881f0a0e300458884ef037a1d1203dc07b0d4a0e3430d407b8cea2e1c236838d00f520ce5bb83408ecb2cac58c87650d06) (q (ReplayFast.packedGroup 6 0x6a62b48ac901260daa0d3cb4115e905f62d18660811b023c09a8aab1521012619a8578804b00940f081a7011a0784012804905be030c0be88a903522a9c2948509116a2054425842f077e2bb42f141a988e206a20bec0c3115233240fd800f01322ce40be41fb81e2030c076809c822f04d408b41a987fe05bc0d4880083c3012401282030a0e0e4a0d9c297022d06a623883ff02de285c1078415057210e20d3c2110b89065611282850d8a05e42268b1482f308941428a2b14a609d2046c049004a080c046411781b6045c069402585be009406883e1055a05e20bec099197d05e601282df0046034406bc0d70e15054e045810281a30ffc0cd402581a217ac01240e988a62a92068c04901a2008c553852f08fe19543648427087e098405840d180920b7c0128ae108ba034423a817b0a5e149c282847f14521b243408c9f084e1d9445582ff1175034601180818caa097c1d540258d1e1d540248025154e14a429785090a0a11fc1c989ad03de0b943b2402585be0124347802501a20db423980e907be114c040834b02a607ec0cc8003000a0a5408141538532070c09b816b169a226a074c02502a60b7c024868f018603441b6801307aa06dc074800903320904589889a81d30a6418581370262253c0048b130332090c257816b074a0152068c135015203a440380cf819e0342074c0a9026a020465180d4804b012416f8327080a0094074843515290096193802306da27544fc8a1b031202c4012817784c21b5a074c0a901d1054e44f81a081d309341ed40bd833201460d380d2809315f4647804905be13641e28a9f0d1e03a405e805102a608440ca8321001e0894142824f026a28b20a9c0490d1e186c647804909b20b7c34783c501d203bc193817b00460c84007828517fe0db46308261016227d44fe896d03c22742074c61b05ba13641e2830902a5035e12f87b680ef2d6c4c6407194562f645728ba5048d012e3e28bdb0f91012664780490d1e012c14b8013100901960988c768097323c00781da8093323c1e2804900962fec038821700d228b2025c89b0092323c032836d002604d4025406580920b7c54f83c5080a0b6443c8c8f0012004c025813716422a845ad817d0e15012e2d48c8e8093323c1e28a9f05be008c0098cab099e11c4193806505b2012c5fd821705262fdc0248aa101ce108c1f7898d09120dfa032c3c502f208945ec8459145e03a2025c471078a323c54f82d900960d941b68337190a039c0fc837f001227c403b8c2f02722c82025ca9f078a0b64647840901ae002403b804b03662a844ad83ef0b4e05dc4bf898712ea25f403281a880ef31dc14c807714aa2c8455040d7953e0f1416c8471191e32141bd813900122c8406b8419185e02a416b82ba86f7323c00480da85b311c4112828517b22d4422c83ef06f610620bcc3c5080a12ac218843305b205e216fc02305be18dc2bf859f0c72097c1c786ea8aff15fc2f586828c6f084433a461b807a2eda16fc57f0046186c327869105be18dc33046919026193e2bf861b00461a0c23184750a52126412a866104b6030c34887b9071e0cd432785b88d23095439f82a50f451a0e011881c8cef1b841c686da8c3715f430d42df84c20b7c19a864f05ce0e3c2e6461b902615f430d802304aa096431584d917da054a30dc0230afe095430d8c608c9f023c5308a5f01a21f1a31cc78b071e1e4a31bc78b17f21e4a2f5c2ad0bd5178e2f1838f070a1d72315c6d9071e1b8229bc84d1906216a0a9c4d9078a323c0a9820f0a6d186e64780e3141117ae04c869c8bc71dcc1c4875e8bb72e7c3c645c5855a0f822cfcbd70fe61b822ccc2590f15164618f8c550f5d15fe011857e8b0f0ec421f457f91de19522bec2ad191d15e607380d88a6f00240cc453594aa2fdc14c4511835e1442280c2d51652324c1868c36898f241c33b44ab95422ab40d9805305b11276368838d0d9d12162308af889070f1c646446f85a60152228c365080a27e221bc50115dd0d7e1af8c7c806b255c01a897088431c5c1c6872882e705cc53d43f98d4209641d543dd8c560e4436843cb8e5e0e4431c43ab947e18da1b4c3850c690d7e1c2838f0e190d6e35986ba86b3193c1c8878086a3122c17b43438d8e0e4448d4221863e1a4210cc2b3044106f60de82188643054c02980bc861305ac0a9418185b2107a058c0b1030109d6372827486072db41e542f587760fa2170c31919250b261c68858858b24141c388de858716c41c8857e820f068c06e8106858316441c8861c857b2c7416a8c92853f0e642118a968473109c3144231977a145c5a44059878e01640bc422f97960be2110c3bb07ce15e41e7415984420e342138158844723b453688528443109c47440d18006034408141bd837a239c14f82a3118506f615082a3114906165128184832f0e342c3418b923e0e74480415d854626da0acc4291239054e0d98140825f11943e040d9972a0dfa052c2d70a6d027614b80fe811b1b24283869880472bfc1108022809f05644ef4023804611b40274023809e04bc0278023026a02345ef8af28047088c2288457009e008c04e80a5037a091458880d906120ca45d1806b100504ee19183b6825f025c11840a5880e2c64027409d8bb6013a048c2a105462272027c22102760274160804f1486) (ReplayFast.packedGroup 6 0x1522030c36513aa06ec22881db03aa000c572895713ca077c03044cf8282050c26784d88863121c0a081350862035a2a4c45d08ea14bc23f844108521a8a26ccbc70d45050657083ad090e0504101845d08ea14bc23f84410852136412f81c489b31f9c1c8865e82830504253c4c700cd071631d83910e610506243814308ba129c1068ae3039607444078a2b1522039c0408293131a070c06c8141038a2cda253c4a7099f04d446b44a7890e117423a852909f2050c21783d3053a001c40481a915ca250c1b444898a761ada243c42f0422053c01381a0802f053c00b446f82ea2bd200bc027002d10be2178c9084970a14125435d8c66097c32b42b9829e019a014cbab01520d8c1ae80290572015221ec043029e2eda0fbcbf503ee044a217c3c908561002089c2990226032a215c16f029e1e9a20bc14f00822eda1f4c335012629e200bc04101260aa400b41978cae098445181970b150f9e0f387cc876f004c63d4309807e2e12178c013158d0b86170841880372acc229801a85bf008c05942d380862edc2ca890881670b7c16980b305be0c841088309085e010c2a3814308ba11d42778529099e13e41e9829d070a2c1417842df816610bc16f83ad807a2a4216fc2df0f6e09c416fc0b3085e04d45ae846f056b010c07f82110a9215a2059c0b3056a0b4e18482df071e0b4a16fc38f05bd0b4e2dc825b0f150ad6217879d01661edc138c255102502ce1388309056a02cc21782d3070a0bc426c888509910bc6244825518a10b4e0598599085d0ad62eb8271885e05b609a8430816710bc138841701661364093c01b099102ce2178271026a105c0988137052e049c0b680b30692079c2ea83c7090d02ce1d487db08fa02ca0b6c42f04e204d420b8131026e2a9c14b852909f20a540b6829d07f61754590849305e2004c4f5416d8642049c02983ad00aa02cc1a481e70baa05b45d182fb001a10aa0f3caa70a5e11fc282852909f211741dd896f07f62ba45d4842907d20f9c0f384a7056902ce553853109e602cc1b387db13fe2d144fb89a1087a08f41db8b5880a7014c16982f310c1105e2178271026a175a138c41704e20a74553852909f20f341dc85a30b4f2a9c297847f053e2ca413d842319720a622d1caa70a5213e41e985a30456152a2d1c5a30a9731a45f1446f8b3e0e342a5441784e20a742d38bcd099d0a263308255104109c621785db0b4e0c8422e84750a5e11fc2f18271082e0a645838203042a037c220842308dd09c613d828914fa0a7c5d484230baa0f1c243841b04e2295a2f1c42f0bd60a642fa8c7a8bab17542f145f58406117423a852f08fe110c18d8c1a8bd710bc2ed827b14aa17ac03e8c7a8bd7117453e8475053e2ea421185290836168c1e385e285e70b4c18682f28bc71f7c1c287e68a77109c29d8aa68bb7169c2ebcaa7099e109c29d45a990ce2c743cc45a7886210ba2d1c255096e1d1a2ccc09918f5165609b8131008608445db8afd035a0154169801507c915fe0098b368ad3084414c454995162bf229dc52909f22c3c14e852f08fe14243bb8a75087d121e590846e8863022c63d40ed886210cc590853b01da00e408180131609105e01f8a2d08aa09cc01f841705f111be20d841918de11ba00dc2d51652121c071801b1505136622982d51552154407c885489930b540fc40e185aa2ca40708b211925038616a80e1070110be011842f0992095432c44c9885e12aa244cbc10f2110be28d8023091210bc03584c904aa1984134813e89931224217851b00d609a409f84d880d70cd455484c9147201ac65641898a92198209fcaa70a5e11fc294850908ba13bc2138507180210fc0c4813e8a9309542a4454b8bb6095463945498df2198228dc0230a9619a2217c0230a3610ba27fc3910c5910be2178549154e14bc27f84d8885f008c217851b84aa15a4330854b066a15ec167851a8ad3122462b854b84aa195a217c0230a9219a45538529085e190a2a4c48918ae19a228dcaa70a521424345442f8a1213e421786610f5a1e1a281cb27067612da26cc8330ce1133e2eb8660853f29f414f8ad489930aa452744c78082076a255c66d072212aa1b4c74907220da2257c4af070a0e2c32544af8ee60e4432444ab870a19aa244c3c9004619542448255102e0e44333448980ce050c04d845988ba25421fcc25f0b6d019e03383f90a360202204c7bb04be1c3a1fcc06707f10d2e1a5825f04aa1baa1c1c02309d10dce13085f486130b9c62742df84aa2dca033c067004a1a52033c4090d1e05ec55385290a5e149c24c847f1452327c21c81bb04220b7c1c883090a96152419a863d0d2e2d0c5db84c703aa068c0d68a9b0a06037413d837f07060a64033831085bf08440dd82df154e149c514852f08fe05ec012855b0aba22bc31e86c916862edc263800306e606640d08c870d4110e616f84f908720e44184842f0c8910e627c875f115e10be25b89ef164d105613085f28813008c32a41218242032a1c9c00915910dee37a8bf28697166436c432196d216541318b6a86131ac433742e594c230ea16fc3850d2509361e1824c81cb03e407242d988c2132215dc293052e083415d81cd083629ec45042bb8132040a127cae5080624ba121c2ad0ad109061898bc883f7135433040a1814212120f0c08b0b51))))) (q (q (q (ReplayFast.packedGroup 6 0x57c22e8aa70a52031c03380a118ae05f406a8613024e13fc37040c7804e018c5538529066a00ec07980ed024e031a079c02700c60cd429d817d09d60b54554836b159e23cc1a840c78c56098c048c5bf071e16e2031c0270076018c04880a118ae03cc1618261018d03ce55385290a120cd409386610af60b3c34540a180d60652048cc9900c702845538529093213e401d82dd066a009c07681270122018c04c8c1110f2138c5648661053a0c2c05283cd01ba1e64224826d04f60a6409b8b7b001205ac0cc40ed81da098439f838f0e7103b62d8838f0b55024601380991989018e3d1838f0f3d009e0118063004e0d74031802701ae2a9c29480270076018c19a809104be049c1ee40d786d2097c32c40d587ba097c063c64107221cfa031c063004e0adc553852909f211740bd803b018e2ac432b80d50296035c03683950ecd035e1c68c6681ab1a3c27783cf060e0ee426440c782f600ec06a8bf50d462a9c29484f912de0eec22e8657018e08a40a581e7091a0cbc3b340d5954e14a424c84bd095a13e432b868f0cf2031c03683950ece052c25b84db079e03cc18383b919822a6a063c68f154e149c514852909f211741c683910d36191c17f814b084613bc1e78cb7060d018e01d8425004e018c32c8aa70a52031c1428bd9174a24d409384ae818f2a9c294849909f205ec257867b0296049c25b896f065a115c063806d0d7a03cc6318370818f2a9c2938a2907220e1435480c70d69018e212802700c602461f4865480c70cd45538527145214a401d812700c609a45fa813f012201ac050cc1100cd02463c2877f17b61dc2031caa70a520cd4093817b193e10e462b8063190a15e2031caa70a5e11fc101850708861dfc1918758804f009c01d8063154e14a4048869f0a9613e412f8b27096e108419d84de81230b74553852909f211740318027026a00ec06b80910cee1cec0a38613169e0f3c3308b3f077227b459480ed16b6203a048caa70a5213e422e81350076097c24e814b164e12dc27783cf06761c7c1dc85a680c7009c09a8a91028233241428a2b178a0a62013c02700c6020604580a9026a045c06780d480c704d401380ef0076020434f80b706ca018c5f18aa70a5213e40a584b7164e0f3c03e833b088e03541a680a11195018e553853109e6149c514852f08fe11741c6838518d62324406839f0ac2158c1918ad5027607ac221806309350206013817b00760b740408aa70a6213cc2938a290a5e11fc29484e108ba02443b387570ede0a0c151832f067a08ac39f4091871a1d8c2aa85530e9e1d4c546839d073e0c8c140827f02762a042214081804e2a9c29484f908ba04d40bd80ef016e00ec11b8365012206041328061098a127c040838d0f5e01140ae4081954e149c514804b0f9a14ec238816f010219820c0caa70a4e28a429484ad09f2117409a814b096e2c9c27783cf00fa0cec1dc81030066071c0e481a3040627b45ff88cf0ade2382048caa70a4e28a429484f908ba0f243db89ad02962c9c5e382a30122309422c8c4d088e2264063c16f018d009e01d83c9028206045488a61026a009c01f81e10ea233241938bf5057e1004427418182822a9c29484ad1522023c0198135004e00fc46b80bd1816080c5474141826a023c099c1e11591049e27c84b7182e2c9a092c4f9096e2c9c03e829d16762ada02cc2d500b1044627c83fb167d03ae16a8882819b006c06140c7951a0e7413d851f090902062418a4f160a0bcc0ce4061853a1b041e686610772049a024c4270cc100ee0118049042200ec0638081085e080c030847101ae141c553804302fa14bc187847f18a6110c098831b05e20bea063c03b00920844040845d0406031c283817c818f084410182bb0846316c22040818076065c217803b0092084410980610102031c03380cd0a7605f2066c471061e2442063c333040611c400881cb0a0e05f46088a7902810206217803b00920844101806108e22a9c283852f02fa11fc1e384410846124c52083f2809300ec0248081018e035c2a38afd0a7605f400881ad002a01ca063c049018e03343aa40c7807610bc60c80c6809300ec0248196810310bc04080608093012425380cd8666303a024c03b085e0184238824b018e0cd4024811118ed031e3ed83a9014f0dac51040818336001c0cf406180760204101821100c210a427340818076029c04083c903aa093c03084290776079c5a282d9073a1c12053c08103b610bc4a240818076053c0a18bc700c31684131825f0b8500ee01d803d00a304d40a9403b890e00ec1ae805100ce0aa428e405186c602a44b1403b890e0d740308471085e0144033803b05260204629830f012601041548ac9166d02060538133126a024c423403b901632140ed81d50076031c238828505162b3418781b880a30184238842f010201440e581d114560fa41498297075203ac0928c53061e0aa459b4051885e0184040880b08e2321406382850516060409c81dd192a024c46c800700a1031e14c80cd018e24d453c4181885e0184040847105160fa402a830f091105061e3830f03010206243808080c3121c03084cf02821d5414981a68283133c0308349090e019c237828d098e314c58e814104be079c32f838b0fbd05060f381c480c310c40a0842f099e121c05b80610406) (ReplayFast.packedGroup 6 0x1a62038c07101ca009c09340e580e202fc0728027026a00e436981330a720b740a3820703ce110428a84ad096e12ec0e441e78a722f942118427032a0716476838d1241065616a85350839051e0f387348267009c07ec781071a1daa072c071004e1a9a038c027007201c43738743028e1fac10383c902be02fc60a8a61011e2a4409a87d901fa0e74203800313ae2734072804d075d034e20389cc80e3009c01c86d30792057c05f80d314560a14099807115222f145ff413397c211c42018435124e2762038c2850266100c038806b030a0c9c4e94133844a11c41e3882f0ff1034e05f80d30266009c01c811d06b21b4c33f858f040e12ca099c0bf032a034e0478a91026a03f400180d302662ee20cac02718621a6419a8194823b1cd41c8863e817f009c05f80390dce07540928027038a02fc01c86e703aa04741c7813f0f8504760138c14817f02fc08e8027017e07540e2825d004e0e3c160813f0bf102fe01c80270e6a02fc0f3c38d0e4102fe0e281e70072009c39a85a50792101c3848323070a286c3968327005e2c740028ba312ae02fc4df41e78072009c39a81c507921c9c1ce84070e12288419182331472286a0e2c1c506d90476013825d02390786112824b14560a142388ae504e907763da825d0bd9071601381c503aa0dac199838f03ba30545df87c283bb0e3c013825d058213ac2fc41d58fd6097430e41c586d60ccc01c80270e6a0e3c1c88713177e18fa0e1c1c30e320e1c39441c3870a0e3438b41bd84f20b3420541b78ece0e5432541a1845e0c9a055c28d0156091a0bccbe108e605e20cfc7d10a32214a0bec36d02f906761b681bd055e06141938a0683330614193898682430db40ea40a7848e0a645b280f903ad029646983a900c3100405340598752234c193818506d6286201cc059004e02940308be50d4e10f4353853905ba2f941e48121163a16a44338199033a0a2c02a81370072040c4848401000a06820cec299086a04dc0db8cc700a9066643385a9163a05bc0cc8055051606720ccc1370072040c4848005033106760b788670b522c7419b847305ba0a6409b81b7065201543a5836d04020fb41ab819d0eda03e417b419d86f200fc50482fa82431a9c29c82dd0046022409089c70ed61f4447588d10efa052c10c887a82430e343f5892110ba1e0447c821d0efa0b6a044c16f01120a3409080cb82de067423880cb07f906762298c5917ba0362065ca41033a032a090c1ff06320c4c065c37d015e155a044c16f019604844c68bdd06fd01860528059004e0184044819e829f053c2a3419f986213ac0cf4089814a018402c80231932064420b8473004e30542c78be101120d620c8c36b110105f62008a2280c301640138699187e0f2460c8061066a06441a04061982201840b7817d02de219c10a820f05261e645a681c30481029601380a5038907562008988838b14e45f286a705a6069e16e818185aa00fc0fc8b0505ee114c1db8a8715510296013805903020f240d381c506662efc61f81c710ce02942148799064e06142008a1f12ca10ea0e3c91f071e23120d3c1a7038b30c40358698834f06041e4819b033f0dac09f419d862a0eba0cdc40106d60c9c0c28a1a830305bc23883c712c2115c5fa8111030206565df8c571861060661f869910ce02943cc816f182205f604c8393033104460b7847106d604420aec607070a18120a0c335177e315a09fc2a901320d1a093c7eb024b0e343e8411d8c3a0e3430141118682115c5ce4059804e01645f2816d0d4d014e5828053033a293a063c323085901660138059018e0fa461840c780b2009c34c4061886a0c9c200806081130ef40a583350af619fc167821d034a0f44208406795522ca44f68551046604745ab4063866a0362030c927030a287a02cca91001a023c09a80fd1522000c0728027016e05ec11b82670986125453080ef06720f2400782e503522ff41d488d317ea10044eb898b04560222025c08f002a2b22013c023004d00ee2fe83870c19009e0318027032e018c033854b05ba019c031803b0f6e012c02c87c9154e14a408882a30f5d016629d8058809700ec033806308ba0b7401380c704c619dc553852709ca28a43db838d00960d242d483e700c2050c277805980b21982030caa70a5213e422e816f03320184001853b160a1982025c38d0f8a0e74546827b1712012c59f80cb02422dd405740c78b760e342df406780c6009c01d826100ce1a7c553852909f212dc593833b0bf60e142fe406780c6009c16e82610076019c2d6838d0b61019e130814b00ce17f4553852909f2140a033c03b071a0e3c2f7845d154e13bc294860109f20b541e783b903f1018e0338063004e196412f8261018e03ce036838b0c19031e1c283910b11019e031802700ce031c06a838501db16fc13186e081ab1b7c13185bc818f097c130859b070a1672033c063004e00ec03380c70e7e0e1439e40c784c216bc1c285b081432fbc3ef406780ce13ac013806300ce0284553852709ca11743ed8ad504f6035406387d481ab2b5413d8aa70a4e139422e83850fa6031e5c48bbe81432a9c29384e50a5213e422e826102960494093896f0fb6113c229845715aa258413d816f1712182a033c063004e302c13085f1082a0e243064063866a009c01d83c900c6)) (q (ReplayFast.packedGroup 6 0x4e423e87aa80db0adc162804781d62a9a01dc14d06da10a45a2839900760444581403b8a96098401d4039805200c4022804b01120d245708039029a01b41b782dd09d610a422e8bef17522d146028537064a0c74087855b0aba09fc023406d808a00a4018804b01122b840368c0b04c22942036c029006201142758039809602245708c9f154e149c514806d007217cc1308654807302245708333054e2cb401c8c27163a2afc422879902f2039c14c812b169101b632c826101e5012e01387e504c2185c2128080808b00a401880450112028411b804b08ea14bc23f80bf028e01b416e813502ba07bc0b080cf14f90586211819502b10576050847501d714bc23f80ea80db028423a8527145214bc23f8505036e1a8c036842917de2ea45cc839508820c9418e810f0ace15944658205091e0b642bb84a3078205920a3c0bf0142065c0a3814d8c3209843f3414786de11d42938a290a5e11fc2148bef17522e640a38441064a0c74087856d0ede15ac1028046828f11d4297847f0a0a10a45d48577088209ec0b08203048e019405740bf814211d429384e50a5e11fc15b80bf058a03ae2148ba9019f110413d820317fd02fe2a582610fb617f40ae8b250c31012e02280310096306409180bc80970114018804b01a202f60ab802480970dac0318327181609840a64045806200a401388f508c211d4297847f0a52142424c87e504c2185c3bd804517ea216402588dd0ab221fc0d38919011b2e2c2138399081d012e5fa802700e21a541108cc90096023404781350886033c10180bc80e3009c1f4816d06b50116013846108ea149c2728a290a5e11fc282891700e20acc26a833115d210a45cc827b07d6246448182210732058407540318052009c48d8031011202fc5708044817f1a9c5f28539066e02fc1cc8bd10223290c29640bf923e11945b7831b16f101160448111123e10a402280bf11521a6205fc47300c602fc1aa84ed161502fe454833308ca11cc05f83530af6163c1b082cf077e0e6458440458666112c61840318052009c48d8089123e23e415980271236022448f8237085200c405b8267098a127c05b8089028e0d9435380ef026a01144dd8ad91381051e0448083024602dc0c2832718261a640228135057e26e2091c335054e024c1a24083986205b461f4031923e23e423587eb0c3a0dac0a386a717ca14e447182dd065e020c42e821d02460efc490803100a6004c4c2414780c606141938a1b143a1284506411d956a0092068c1570cf90286230845f11ed00a60138029070a02841c6832301a2047438d8633038630cc16e81350a6a070c3858aa717de14bc38e847f078627b421f84270e3d047608e81471822009415383e0828f009c21286e281a3009c014838501420e3419180d10e2a2a9c1ce852f023211fc25a40d181a2009c0148385014204740a38153982200920a3c029070a009c050811d066a034419f83e906d504761af83690dbe05b4130859a81a3009c0148385071e0e341e5872b0e36326438840a18e6e04740a388a90e5902661538b2d00220f82014c029064602241c2838f013203445538bef014214bc2938b3f0f7e11fc5148335087e2afc02440d181120e3c1c68c150f861f4427580d08133022404c8261005904ee15382e4805b0e3c1c8838506462a9c5f7852f08fe10fc22181e3084e080c08c8399073a11dc016813b066e2c341be85f705aa189209dc385110e205422d8610805b00b4455829f11fd0466553853109e62b542a7813a805b1174553852714520e7c29884f3005a23c43ba857115aa04ec104849a81330e341c883850112034404c89130d9622a4475409988e60c8c232842916de10fc1cc8515097a03dc19b8b0d161615d41be8a4317a20ab45648099022305e41e28c208133026429240f7871e0e1429c86b9116e2cb415380e900fa0f7c61081430a32215a068c38f071a0e441c283230efa03445b789130d96071c05588ea81a3234c1ce88ad0d5e2344055c335054e30ea044c47107fe0f0c50b816f18060c5c044879901562002044c15701a1018e0ab8adc80530c8c01380290fe22a9c2978bef08fe1fb421f8423084e1984017c3c7071e30ac59487bc8053009c017838507220e341c7808902de02ac03180290101018e013806100c609842c6860f193217fa044c02f004e0224570808181021562044c38f071a0e44191802700c2018c1308bef0c3d018e0138c3511ce3264363402f804e00bc1c6808900c623542ac868711ce069c27d88e480c705bc4078bf501ee018c16380e71592003c54840f786b605b445840898646022447d8bef11f902261c78391070a0c8c233839d0656243421184291246242c36188c1026a006c0ca402f8646009c1c7802f00c2044446a8559034e0222030c373118500be1c6836b0802286c4c7848b00c20ecc1ce8119137e1ab446682dd005e03dc0314133878a2ca2072c3d501d102fe19a83c5163501c65be89168073291c5d18c1a804f008c0138039017e01c43f580e5075a049201cc07101ca02fc09a803914560a145ff81cd02a500e605f807101ca0eb409a8039004e2f9429c814700862b1c0a4807d033e0e3442e8ca115e213041de84fd026624820cfc853033e2bc426083bd09fa23b4099c3d3053a2c12072c0270d4e009c05f8c3107d2) (q (ReplayFast.packedGroup 6 0x784020402d802e01640144027802e01c401440178016009c00b803b071a011a00bc027001600b400783ad0051003e0328017001600a403b80830026056c00780090366076a03bc065013e005c03b802900160204041c15b07c102061b680290016056c1938025001206144c389d112a608ac0c686e680ef01dc00b83c3170200a203fca5d0a3101de014801700e3002c202815b07c22a7c1ed8175001e11341ba8c4080db056c5f3404182b60aac020806080cb00a400b805980160162030cc8f188101660ad85c4802f005c01385590016009c212802c808f1f5c48d403b8106239a016c6e30059005e0058027002e1f5c392839d154e14bc23f803b007b046419184b4802f009c0328017004e246c005802d071e0fa44614017804e011a005c00b0052005c0a8806d0049005e0138017007a0164530887f007a05b402cc027002e00f42128558807b002c013803d00b20e3c030403d804e117401e8071084e0164575832309ba11d2038c29b0c4100f601482d3004e01dc02c400b8052005c0388bd51736002c5d58ab10372003c5d9400b80da2e6c1938185007a05443d3816b001601fc1b6809f130d002e5cd8bd502a211cc2be81b9055a1fe40058ac880e3009c0318029004e246c01382110722053c36340358a8e009200bc0350052005c0388151004a2f92038c02900da005a01ac0350052005c0a8867d004a01c4456838f11f101c60e0877d02a219f40128185064e01c421a892706560e740c582bf14222242038c3c50d7d005e0388017004e21fa038c029006a0eb40138695002f00d40b68027002e1562032c8e7072a1b1a00bc029002e00d2023c6c70716243a01ac029006a011c01e8b9a80b31f9430b8261123500d60238029004e0844032803500b2044c13d806314fa2b5421180cb0fb5018e461838f12350166193836b0802066c50d822115d500d6014821106d6011c077817b0376010c57e8547027e0b4c0fb8435000e10040be80350102249a023c029008e01641b3809f00c60544012807f0331018e013869480b3011c01482b903220162023c047005208440dd806300db01045cd4063813e0d9c0bd8027046e2c5c090897f07c605bc0898979051a077c0b484a30972082c254805712e5011e03180290856009c0368aeb0c122a9c2978505008e2d9c0a0835a80db00a421581910149011e22e804704c207ec3f640478c422e3430f4045852a24d201cc3c50a0100c657483b1173100b60188736805300b40148045007201b40238b71071a1094380406d84c605da023c3f90b2d0116014802d00722dc401c8029005a011c1c2838d071e01b43808027005200b401d804501ae05b4432406d871e0e341c28029005a00e402380270076101403680cf06b901b6447806d10c9011e013803b06d60e341c28c3304861c0c06a825d0bc900ee4d58706807300a43ad802d0e121ed40a281dd004e224c448838d007621ea016c08d00e200e401487af04c2179c044888d005a2b844398047197500b6044888d0852011c5a286810a9a00b41d0408d80e200a4013888a80e301c40448039005202343d9842917de0ec45a2408d811a01c40448039005209841c7838d072202fc2a680a1019f011c43b40bf95c2161427585de81430e342f0408d80e200e4014808c813311d4297847f060502360448385071a0e3c0468b5f10fa21bc0168862811b21ac08d802d10ed01c6013802900721ec413085e9071a21d41c7807110d100e6014889100521ed4014808d011200a43ad8099011a11cc44a8039112e02845f0884881430efc2328429043a2fa4573850b0a1a037425f854101ee20b423c4039871a00e443d4099813200a41c78385071a21b4444802d10f50266014808d804e224a041c71b04be1f2a040c2610091018603087bc80ef0e4442182610cb9018e1b5806280db223c0a9403982ae15f2016c2a7035100a6013802902f600e412f802d01da1f9439f806d040e097c0bd8aa70a0e14bc330847f08862f4c18f842302661022036c0d702da302a016c0290072097c131817b070a01dc191825f04c6009c036802d04be0bb439d402d808a00b203bc0d7181605b42de406d85da1d02033c67d004900e601480270072075448d87eb0f020514103803b0d4e14e416e813510ba079c2208515095a12f40e484bb0a3100ee10380830246061434c84431522145401984ad039100e6014802706460e3401d80390d4e2f9429c876b0fa20b741038145088614542568a590346088c1e289ec807300a4191838f00ce0cd401c8027007601b410384430a2a12b425e8077182a04ec3e14077840e051452c81c9034600cc5158a910d3219fc15385cb068901b61ac813b0ec100ee0bd840702be1e0c355820713a60c040694039804e00c401d80390bf209743e14067870a1ae461f87e304ba05b430a403b86d6090a01cc17b013100c63f8825d0c4500a6013802900621cd439786e10da209842ce80390c661c2c0e182dd0dfe2a9c02385270e6228a41e1804b0e662afc19b803a80972a9c29485090932023201dc29f00ce27b413d8076807300e401d84250e4500ee19a86e10e6a011401d8730808b0f0c608811c8077118423a8529097a10a402382d9069e0eaa01cc35f02da0da2018c029006201140258089007200ec5d5806d161a0e641d283a700aa) (ReplayFast.packedGroup 6 0xe6c4f3408d934a02344cf4013805202a4129825b002502a6000861d05ce008c2df4029800202a40148839000209840118792815f000416f84e8805302a41c88041070a02bc0148391071e028c23680a7014900a602080a907220e14057800b870a0e441c7800101462064418883b0052008c005804300a621045db8143018e0202057c0a90002098405182df0706000423688a90f2102a600085d10082176416f85d3071e0e442e68583014f303415380e8810302043da40a58002307c3e1405380020c845e180010642014a051c0a304a6096c01186628147000433982610046194202ec0010642171c41385d880b7016c02e89b2812f11d400084630b69003e3f5800f0e6902161de804316fe0c6c0de404b85aa09f40538423152e10741cc81a314ce13344d440418002012c01187b704e2010203fc00105bd012e0008097010a010402582d5078e2cc420f84230346117405788b9004611d4294849900fe02c4054407f814a01fc0dd80cd017609444d480a2815f025c042804b1662108c02082df0171012e02082df015e012c05cc0bf103d02be0208023084e0a2204ec0b910690216052809700fe06ec06680410002032c01180cf013a02bc06983c505aa11744f682e10702068c06e808481a70004065804b819e029403f81bb012e01040668023015e02740258820819f025c020802304aa02ee052807f037603343d0827d0176087c33080c1834a0302065c00100820b7c40f80bf014a025c03f81bb019a032a05fc0a5012e01fc0dd80cd01a609f40208a65014e14f405f84990549032e0c0815881670004059837a8163010403f82e917a501060208023024d02be3c9838d0f19010604b804100fe06ec0528be5019a02ba020c09700822f9406581c5017602c2065c07f034a087406580c08083010445f40c1884e09ac20684d3088a030205fc919071a2392020c097014a01fc0dd8be5019a02fc057807f038a0694067850f09a626a402040cf838a02bc3d6807e819709f4020c001008102fe052809700fe06ec5f280cd030102c6000800a81471bfc1c686fc813b1fec1c687fc812f008c2a5853904aa0004299407f800202c405f80a5012e01fc16a8b5301460c340218b050196005416a8ca516a6010c2a38b8f013a124407040cb882600544fd40a380862c1416a8b29083a114c0d68551014600540ed4097814a02c405f80610a720b7c46e407f81960b7c0208469038a025c057827d00fe037454484d3018315142b94097814a038c03fc041014a02c405f8043060a283c080813500fa030406780d5041a2bf42a381a30356050c04b80af024e01fc4d440d5862207945a940cb814a02c405f80610196207a069c2c910a1033e0528131026e02c405f83810aea0b441b38297052a01540aa81f515f9032e05280b1017e018445f80230a7d02fe05280fd00021d1416f876904aa11b439d40bb8266108c05340b9884e161c4b540b197ca00043418812815f214c1c6885c81531bb41c686f2814f11a413e847b0a7a12644d481071511029635380010a35028e5a9849106f901860ad8a4d0a8e0a5c563830500860bc42bf80e300c1028605080a30d9502860e380230fea000441f816d014101b6234806c81470e4448f40a184a6189a04fc00109d1026e12f878e811b0c34252852103fa01da045c25104b21f62041c72704aa1b7203bc99513350166000802300ee0164041808b017a026a045c08310da0e3c4484089826a0ad2041c0770002020c04d824501021a1443d889107220e143468889026a023c59140838106000403b808904aa1992044c6890107008c03b805901a202060008cb10002204412985ec80ef008c3d780230f6a00043c4825b004616dc1c886530f3a0e343d44071885211a451484f116fa08ec17a40358422054401a406d854a09f45b0406581262b2202cc06500020162032c25f00021ba202fc0010f110166408870904a21ed2029c6fb104a1b9a028c7c304a22062023c27d0bb900a6014801b106100a6005874d018600a43ff400b9072002c022c38d1045002e154803b0ce60b54005404190460e3441c403b872220e2016c2a115ee2bec1e9402990820694213881110720c8c21f84270a2a144c24c8509145231fc5658c0708920e641cd882904de2f3c418402780461e6a00dc385107100662d981a50bb9005e00083768027008c3f5400f84a220e2005c01b07ca014a004cb470b6500060118001002600a400b8009001602a4126815b07b500260058009165e00a40ad80168013000400780130012298400c40138052005c016802707860f640368012805b00a40058017005a056c597402d802e003c01483d7005a004e1568013010100b617882970a8d0006000800f005a000c028402d801e00b400080198116045a000c017004e00a40228041001e00040028a72800300a4005800f002e00b401d8041064e0d940778001051a0a4c05780bb016226f44fa899d12a6063c05c4001801600a400b800f005a009c01d889b00820d94077887105320c9c11b80af18a602ec12382fd01620fc41f789bd13fa26744a98a1d0032017c05181eb0002126a020c0170052009c020804582b62cca020c017004e0f0c0078131005a002c09b80af005200ec0f0889b052a0a5c022824701b205c41f780a701f2015416b8ca68077)))) (q (q (ReplayFast.packedGroup 6 0x257202dc1bb004e008411f823b0306095c01d800100be072c0e7894313e6265c4b380c5000a016c4c080871516269a02fc02300be250c00181d680bf0a4c013803b004208ec0c18259000201dc04b89f3018a00140e889b5130625a4022c10300bd008602280211286020c14b89b08107008c0bd802704b2011401089c51286020c04882130146025c01d827d01361e92051c1b500462aec0af4091808a00844a189c5014606ec0e8809112bd028e0228021128605ec4e281ed042e009c12c80450042250c0bd808303e627a405189c50136276c01d80a9154213d40af40a989ea1fda051c1f308aa0fd45fd892681372a7455c8272812301140108083012e042401389c504ae04a4008897a81070114010829312850116011893f0006257c013803b04b2001c02280051362040c4bd805f81ea198a022c93b125e009c0008291018a01da013c023004e00ec02f4027804e00ee12f8044804f05ec0118083064600ec0488001004e117423a852b0a5e149c330847f145200f41ce8029066e2afc1c7834a812305ec000802301661e6c022c22702f60004007800104a209742ec804504a20004048879d0ce50246502817b00020e44007408d94c2010201dc03b02f60e14041401b807605ec00d808b870a009200dc08b0002006c01d408b807605ec0008259070a003a041c001004a20e201dc08304b2008c01d4083800220c412f80230f210206000825f04aa1bc2038c03b0e59014600086f6808f02e436d403b800201c4418403580020142014c0290116020a014c00101361bba00cc00b00131874004838f0bf1002616080290c4600d411c8629004600b40618009003210da014c0350c52008c02482c100c216cc06180cb043a03040238028806b0b0401a85f9008218741c2861505aa092201ac38f0c3900a600085d8803f0474020401780160122009c0230017002c129825b0025002e00f8261016e00dc014803501420ffc0058016806b000400f8261006a00ec0514035803e098400080810ffe02dc01b8035011a024402c800107c602dc0148017008202a405d838f070a039406a88408103000400f8261016e00dc0148035011a01641f180810146005c02080c301760e3c1c280e501ab20a440c82bd10610206000803a806b02dc1f184010051007e03f8001003e0e44328401f8102000436a80b70052004c057803507fe1e243cb8bef0646007a040c0b70101034e000883a8137000404d88288197177400085c904aa008c02440c784fa317205fc0bf0c620e2431a40bf87160e5c38640bb8646119c1ce8b6e805700ac09640b98002285204bc947030e278a03fc07f012e02e43f387eb00021f3c3c9407f8fd6000416f87e50176198403f81af17aa167a05cc7eb00020b7c3f280b900fd02ee000807f01761f943f580bf0dc207045ea87e7034628f205fcb970fd502ee16f87ea80ff1fac00fc01f00021e4c12d85bf00731e74020401f80fe1f9400f86550cb200e405d80be803f031c000873f0f26007c33080cb012e2a64067c27d0181032e05d801f803e125c1ff859e818f01fc3f240bf812e1cfc02086590cc2069449682cf154e14a42848aae81770104330801f0e7e117406186550132141c3f3820703a61b8200fc0bb185a007c32d80bb072e1eea00fc01f0f7602ee1538040803f1174171801f01762a82012c0010b3d007e05f802507ae0a743dd845d0f5e16445f782cb0fce0ac400f81e8817f1eec1e2845d083202ee2118c050f5d02e60e0859e81630cd45648b0518ae03ec2a84017802e004a04bc0010ffa008c3d1825510b902460008c96810b000441840498b8e025c2e08091010a02040248592814b109c5184097879202ba042c581072216fa024c5b7012e14bc23f80850b760294211804902660e1c2de40a5887e0c8c2df4085854e029c07286cc810305ec01b407184a21f8a028c0510e2501760008840806f00dc02e4053850e09ca016c4270109009e0008026802702dc009802c806f02dc016c02300a5004e01180b7006e1fc40388013005a02941ff80a1010200043cd84690fd60c8c5b7839b0fc603341c880a28027008c3d28071016e00dc3f880b1002602840e980408163008c000879b04fa00dc3f880b701020ffc050812f06461faa052c0b7004600dc3f880131172028201bc03700e3008c0384037804600dc0168c150fd603345d04037804600dc038c0a5071e1faa01bc0370002008c3cd87a50fd60e1402587e2806f0004011879b0f4a09f410f802d0cc21fdc1de8427081900b60118c15042200040168137006e0a6407f8a8b03ad00b601180b10f4a008c3f5808d0fe20844000879b005a028403884290326144c0a18c39017100b601187eb016e02343f88211010200b433083bd084e031c17581430173151c052402d968632740b381430086108c01680a48163008c3f580b7011a00043cd846904fa02c405c808106460e141d187e308462cc453d819d035a120460c40b9816e02340508401002502c6011808d0fe21984000879b04fa1fac10884690ae6109c2a08b8308fe068c57e8c39014902a65f48bb10d490236000863680270f8c009802904b6008c214808d01020c8c097408d8052096c01182530f6a00a4129825b04fa1e9411d823d04f6004c0008323011a2ef413b8a2713ca0db428b82310fc6) (ReplayFast.packedGroup 5 0x7400f829d079a0f4c1dc8143003614443bc401f803a005442b8027003e1de4021810d193a01d40d0401f80b2004427c802700360f4c15188db176a002c0b68008803b005442b80270042245200ac0110a12009c00a89150f5a00b43bc40158022126425e84f9004e016400a877900360f4c14e82a311b62ed43f184b70002002c03e883100123204544401b829600ea00ac01b0076050c0a480150e59006e0138043009e0f3c1e987e307720a7428c801f003900560138043176d004628a8027002a00ac01687e1021a245418d843f003606b40088072805700ac42b853d0ef2008c3f1821d0066021406780c700362452019c8570fc61de401381a30002002c4188009135213442588b55008200cc54840158056215c14e8035034600543bc803b164e13dc00084cb135220c200ac027002a151c027821100e100d614e8515004e00d43bc8043005a075c48a82030036110201ac02b10ae14f405289150036031c042402b8a2a009c015803f006900ee01187e2806b00d401d802716fe24540228b01009a06c40248054809b009c01a803b16fe2454580804515b61de41e4801b0882080c0248053037e015422a84010866106a022c027026e28b201dc29d063628d4453843f051e24542118493014100d601387e1018601140d8803b084610a40508493006a0bbc0248a8514e21664020404982622eba01ac035004d00ee01d8026808b009c00d803b887e0c6c01ac03f05f5006e2118429003500ae01385150612235c01f8bf1002a0c6c4e480df166e0be421f8a85084610a4637801a804f0004618802704aa12aa013c0230cb1008601680c2803f06b45fd81d6803b01f40394017814e2ad40ab8404800f055c00f400580fe01041c78391070a1efc32f87df054e0cd417280168007008c001817b00022924002802704ae00ec0248001000e04d40478a6115220a6408a80b51915006e53d80a0800f00ec01382591829001601d807f004e096401d81248007008c00d803b004605ec01382570092010403f83350006096460a838f011e0d1401a82a7080d000e013802102fe08ec0018005003a001c04b401d803a00844a18183004e08fc4cb811f000202b406489f8803b00840bf80270476000c002818702f607c4078804d0522085c037805700d201d449480110042061c49b802704ae00ec49580f5003a24cc0828078803b00840c38955126e009c11f893102c6007412b80010a862ef429180db027a0ed41aa810b00f600aa002c17b125e24ec4e781f114ed000e0138021047e05fc12c803b02f6000402d892f127626440628005046a011400181d8808b25dc4d78bc5008a)) (q (ReplayFast.packedGroup 4 0x5c12a80990009005e0088015001a074c1538aa70a4e28a4297847f08ba026404e4011802a02f40064007801a001c00a400d8046003422e801500b211d4297852708fe28a40088017031209540128003007a0e641ce8b6300520cdc5698abf0c5e0e5c1a54017802a008c008866108ba11d42938a290a5e11fc0068059004a00f41cd839d0732002c014833715a62afc32a401180460164008852a801b008c22e8059001a11d4297847f0312229c008c32300490036011845d002a11d4297847f002e006c00682a70162022c005400d80460d2c00a803700ce0f1422e800300b2301463c842300a22ab4008800d07ee2a441eb8065017d006e0018046802f008c1c68024802b008c16f809f002a05b401c82df0d29005616f801504aa135a00ac2df00461e54231805908ea14bc23f807f064614ac5f7843f0cc21fb4211802e802331240b9400b8022009c0008023001600542e7882b071a1e7440d4007878a001a00ac255002a008c00082df0fba0164011807f06462fbc02087b903a61f7a00ac0030102008c36f4011987e00444878015004e01840618015122a109c0138011121e01843bc8857000201b44184015804e00444878015078a000401188310fc6005c32687ee802f0f1400b8040802b0044155890e8023004427c801510ae) (q (ReplayFast.packedGroup 3 0x5c5148aa308ce2af2008c0930081001600a83910021000e002800280130014004400f800a003a00dc005182900660028698802f001447c4015800a20e2008c0050ce5002e008800500ba008c00582370072001a005c011002a00144908041070a0e3c00580ab118d00560088005002602340044011800a163a006c00d000b00040024003986a000c1a1400d80260022001c02301a6000c03180cd10be1fc410e8783019e012c492400380c6008c00380010006022439b4007815e0062002c0410046005400680070022074c553852f0a4e11fc51480050cc2095441b8031107900160088015001a074c22e82a70046) (ReplayFast.packedGroup 2 0x300820004009879d0011000e0018027003201041538c4700160cd4562807d084e003404a867d0036050c003843f0a2a12f4116800104360012003c335158a025402c83230002034400740038046001c0138019008201ac005842700060ef402c80111592317c14e8279079a157c19184f7059e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19376 : (runProg 6 (evenMask 217) (s19376,get4 s19376 0) p19376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s19376 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5443 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1177,(R (R Z7792 u44 44) u52 52),Z1177,Z1177⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4864⟩,⟨⟨Z453,(R (R Z5678 u100 100) u124 124),Z453,Z453⟩,(R u63 Z1569 63),Z3353,(R Z4991 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5809 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u7 Z1986 7),Z3784,(R Z5128 u100 100)⟩,⟨⟨Z973,(R Z7126 u52 52),Z973,Z973⟩,(R (R Z2345 u110 110) u125 125),Z4735,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨Z141,Z5469,Z141,Z141⟩,⟨(R u121 Z1265 121),(R (R Z7849 u44 44) u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2771 u125 125),Z4890⟩,⟨⟨Z493,Z5712,Z493,Z493⟩,Z1724,Z3472,Z5015⟩,⟨⟨(R u71 Z749 71),(R (R Z5848 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u56 Z2044 56),Z3837,(R Z5155 u124 124)⟩,⟨⟨(R Z1022 u92 92),(R Z7287 u44 44),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u63 Z2413 63),Z4763,Z5330⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z5504 u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1378,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4921⟩,⟨⟨Z573,Z5738,Z573,Z573⟩,(R (R Z1816 u67 67) u100 100),Z3568,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z6835 u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2185 u110 110) u122 122),Z3884,Z5202⟩,⟨⟨Z1082,(R Z7485 u44 44),Z1082,Z1082⟩,(R u57 Z2522 57),Z4793,Z5369⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5653 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1410 28),(R u57 Z3021 57),Z4948⟩,⟨⟨Z629,(R Z5770 u112 112),Z629,Z629⟩,(R (R Z1923 u69 69) u97 97),Z3708,(R Z5081 u112 112)⟩,⟨⟨Z917,(R Z6978 u44 44),Z917,Z917⟩,Z2241,Z4557,(R Z5266 u124 124)⟩,⟨⟨(R u7 Z1137 7),(R Z7601 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2612 u118 118) u122 122),(R Z4839 u100 100),Z5393⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z5447 u100 100) u112 112),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u56 Z1198 56),(R Z7810 u52 52),(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2719,Z4870⟩,⟨⟨(R Z466 u2 2),(R (R Z5685 u100 100) u124 124),(R Z466 u2 2),(R Z466 u2 2)⟩,(R u96 Z1582 96),Z3375,(R Z4997 u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z5821 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2010 71),Z3803,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R u28 Z981 28),(R (R Z7168 u44 44) u52 52),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u62 (R u46 Z2356 46) 62),Z4743,(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z184,(R Z5479 u124 124),Z184,Z184⟩,(R u28 Z1290 28),(R u63 (R u56 Z2830 56) 63),(R Z4899 u124 124)⟩,⟨⟨Z529,(R Z5718 u112 112),Z529,Z529⟩,(R u66 Z1756 66),Z3517,Z5021⟩,⟨⟨(R Z779 u32 32),(R Z6729 u52 52),(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3859,(R Z5165 u112 112)⟩,⟨⟨Z1046,(R Z7366 u44 44),Z1046,Z1046⟩,(R (R Z2448 u112 112) u127 127),Z4769,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5530 u100 100) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1389 u92 92),(R u57 Z2946 57),Z4929⟩,⟨⟨Z581,Z5753,Z581,Z581⟩,Z1831,Z3586,Z5047⟩,⟨⟨Z879,(R Z6859 u44 44),Z879,Z879⟩,Z2189,Z4077,(R Z5215 u112 112)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7510 u52 52),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2560,Z4799,(R Z5375 u112 112)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5657 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1447,(R u63 (R u57 Z3031 57) 63),Z4956⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5779,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u46 Z1933 46),Z3735,(R Z5090 u100 100)⟩,⟨⟨Z942,(R Z7007 u52 52),Z942,Z942⟩,(R (R Z2292 u100 100) u124 124),Z4571,Z5271⟩,⟨⟨(R u7 Z1148 7),(R Z7632 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2635 u52 52),(R Z4843 u100 100),(R Z5399 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z5452 u100 100) u124 124),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1219 96),Z7826,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R (R Z2744 u54 54) u61 61),Z4878⟩,⟨⟨(R u66 Z480 66),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u66 Z480 66),(R u66 Z480 66)⟩,(R u96 Z1640 96),Z3386,Z5004⟩,⟨⟨(R u71 Z733 71),Z5828,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2018 71),Z3823,Z5142⟩,⟨⟨Z997,(R Z7213 u52 52),Z997,Z997⟩,(R u62 (R u46 Z2364 46) 62),(R Z4749 u124 124),Z5319⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5486 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2863,Z4910⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5726,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z1765,Z3531,(R Z5029 u112 112)⟩,⟨⟨(R u96 Z787 96),(R Z6762 u52 52),(R u96 Z787 96),(R u96 Z787 96)⟩,(R u57 Z2095 57),Z3863,(R Z5173 u112 112)⟩,⟨⟨Z1064,(R Z7421 u52 52),Z1064,Z1064⟩,(R u46 Z2456 46),(R Z4777 u112 112),(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5545,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1396 28),(R u121 Z2957 121),Z4937⟩,⟨⟨Z590,(R Z5759 u124 124),Z590,Z590⟩,Z1899,Z3594,(R Z5066 u112 112)⟩,⟨⟨Z903,(R Z6867 u52 52),Z903,Z903⟩,Z2220,Z4103,(R Z5247 u100 100)⟩,⟨⟨Z1114,(R Z7557 u44 44),Z1114,Z1114⟩,(R (R Z2585 u54 54) u58 58),(R Z4806 u112 112),(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5664 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1487,(R u121 Z3059 121),Z4962⟩,⟨⟨Z657,Z5791,Z657,Z657⟩,Z1957,Z3756,Z5094⟩,⟨⟨Z961,(R (R Z7032 u44 44) u52 52),Z961,Z961⟩,(R u46 Z2297 46),Z4629,Z5281⟩,⟨⟨(R u71 Z1163 71),(R Z7701 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2649,Z4851,(R Z5406 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5462 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,(R Z7843 u44 44),Z1235,Z1235⟩,(R (R Z2766 u118 118) u125 125),(R Z4884 u112 112)⟩,⟨⟨(R u66 Z484 66),Z5708,(R u66 Z484 66),(R u66 Z484 66)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3425,(R Z5010 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5839 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2023 71),Z3829,(R Z5150 u112 112)⟩,⟨⟨(R Z1017 u92 92),(R Z7261 u44 44),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2401,Z4758,Z5323⟩⟩,⟨⟨⟨Z288,(R (R Z5492 u112 112) u124 124),Z288,Z288⟩,(R u28 Z1344 28),(R (R Z2875 u120 120) u127 127),Z4915⟩,⟨⟨Z551,(R Z5732 u112 112),Z551,Z551⟩,Z1808,Z3547,(R Z5034 u124 124)⟩,⟨⟨(R u96 Z801 96),(R Z6802 u44 44),(R u96 Z801 96),(R u96 Z801 96)⟩,Z2136,Z3880,Z5197⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z7469,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2507,Z4788,Z5365⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5566 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u28 Z1403 28),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4944⟩,⟨⟨(R Z597 u92 92),Z5764,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1919 u69 69) u97 97),Z3649,Z5077⟩,⟨⟨(R u66 Z907 66),(R Z6881 u52 52),(R u66 Z907 66),(R u66 Z907 66)⟩,Z2237,(R Z4495 u100 100),(R Z5254 u100 100)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7566 u52 52),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2607 u118 118) u122 122),(R Z4811 u124 124),(R Z5388 u124 124)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5668 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1498 u94 94) u125 125),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4969⟩,⟨⟨Z680,(R (R Z5800 u112 112) u124 124),Z680,Z680⟩,(R (R Z1975 u110 110) u118 118),Z3776,Z5098⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z7103 u44 44),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,Z2336,Z4695,(R Z5290 u124 124)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7728 u44 44) u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2663,(R Z4857 u124 124),(R Z5419 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5444 u100 100),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1182,(R Z7799 u44 44),Z1182,Z1182⟩,(R (R Z2714 u120 120) u124 124),(R Z4866 u124 124)⟩,⟨⟨Z456,(R (R Z5680 u100 100) u112 112),Z456,Z456⟩,(R Z1574 u32 32),Z3355,(R Z4992 u100 100)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5817 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1995 7),Z3787,(R Z5130 u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z7143 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2346 u110 110) u125 125),Z4736,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z5471 u124 124),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u121 Z1268 121),(R (R Z7851 u44 44) u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2825,(R Z4892 u124 124)⟩,⟨⟨Z514,Z5713,Z514,Z514⟩,Z1726,Z3501,Z5016⟩,⟨⟨(R u71 Z751 71),Z5853,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u56 Z2047 56),Z3839,(R Z5158 u112 112)⟩,⟨⟨Z1023,(R (R Z7288 u44 44) u52 52),Z1023,Z1023⟩,Z2423,Z4764,(R Z5333 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z5522 u100 100),Z293,Z293⟩,Z1381,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4922⟩,⟨⟨Z576,(R Z5741 u124 124),Z576,Z576⟩,Z1819,Z3582,Z5042⟩,⟨⟨Z864,(R Z6837 u52 52),Z864,Z864⟩,(R Z2186 u122 122),Z3885,(R Z5206 u124 124)⟩,⟨⟨Z1088,(R Z7497 u44 44),Z1088,Z1088⟩,(R u121 Z2535 121),Z4794,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5654 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z1414 28),(R u57 Z3022 57),(R Z4950 u124 124)⟩,⟨⟨Z635,(R (R Z5772 u112 112) u124 124),Z635,Z635⟩,Z1924,Z3713,Z5082⟩,⟨⟨Z922,(R Z6980 u52 52),Z922,Z922⟩,Z2272,Z4559,Z5268⟩,⟨⟨(R u7 Z1139 7),(R Z7603 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2613,(R Z4840 u100 100),(R Z5395 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z5448 u100 100),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1203 u32 32),(R (R Z7813 u44 44) u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2740 u54 54) u61 61),Z4871⟩,⟨⟨(R u66 Z477 66),(R (R Z5687 u100 100) u112 112),(R u66 Z477 66),(R u66 Z477 66)⟩,(R u96 Z1584 96),Z3376,(R Z4998 u100 100)⟩,⟨⟨(R u7 Z714 7),Z5823,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2012 71),Z3805,Z5138⟩,⟨⟨Z982,(R Z7170 u52 52),Z982,Z982⟩,(R u62 (R u46 Z2358 46) 62),(R Z4744 u112 112),Z5316⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5481 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u28 Z1302 28),(R u63 (R u56 Z2833 56) 63),Z4904⟩,⟨⟨Z538,Z5720,Z538,Z538⟩,(R u66 Z1757 66),Z3519,(R Z5022 u112 112)⟩,⟨⟨(R Z781 u32 32),(R Z6746 u52 52),(R Z781 u32 32),(R Z781 u32 32)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3860,Z5166⟩,⟨⟨Z1051,Z7387,Z1051,Z1051⟩,(R (R Z2450 u112 112) u127 127),Z4773,(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5534,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1390 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4930 u112 112)⟩,⟨⟨Z583,(R Z5754 u112 112),Z583,Z583⟩,(R (R Z1839 u44 44) u52 52),Z3589,(R Z5049 u124 124)⟩,⟨⟨Z882,(R Z6861 u52 52),Z882,Z882⟩,Z2207,Z4079,Z5218⟩,⟨⟨Z1103,(R Z7518 u44 44),Z1103,Z1103⟩,Z2570,(R Z4801 u100 100),Z5376⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5658 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1469 u30 30) u61 61),(R u57 Z3032 57),Z4958⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5781 u124 124),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R u46 Z1942 46),Z3738,Z5091⟩,⟨⟨Z948,Z7015,Z948,Z948⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z4593 u112 112),(R Z5275 u124 124)⟩,⟨⟨(R u7 Z1149 7),(R Z7639 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2638 u52 52),(R Z4844 u100 100),(R (R Z5401 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5454,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u96 Z1222 96),(R (R Z7828 u44 44) u52 52),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2758,Z4879⟩,⟨⟨(R u66 Z481 66),(R (R Z5696 u100 100) u124 124),(R u66 Z481 66),(R u66 Z481 66)⟩,(R u128 (R u96 Z1641 96) 128),Z3388,(R Z5005 u112 112)⟩,⟨⟨(R u71 Z736 71),(R Z5830 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2019 71),Z3826,(R Z5146 u124 124)⟩,⟨⟨Z1000,(R Z7223 u44 44),Z1000,Z1000⟩,(R u62 (R u46 Z2365 46) 62),Z4752,(R Z5320 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5488 u112 112),Z247,Z247⟩,(R (R Z1339 u94 94) u122 122),Z2864,Z4911⟩,⟨⟨(R Z544 u67 67),Z5727,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1773,Z3534,Z5030⟩,⟨⟨(R u96 Z790 96),(R Z6777 u52 52),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u121 Z2112 121),Z3866,(R Z5174 u112 112)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z7442 u52 52),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u46 Z2458 46),(R Z4782 u124 124),(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5549 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1397 28),(R u121 Z2961 121),(R Z4940 u100 100)⟩,⟨⟨(R Z593 u92 92),(R Z5761 u112 112),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1900,Z3596,(R Z5071 u124 124)⟩,⟨⟨(R u66 Z904 66),(R Z6874 u44 44),(R u66 Z904 66),(R u66 Z904 66)⟩,Z2222,Z4213,(R Z5248 u100 100)⟩,⟨⟨(R Z1123 u94 94),(R Z7559 u52 52),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4807,Z5382⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z5665 u100 100) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z3060 121),(R Z4964 u124 124)⟩,⟨⟨(R u46 Z659 46),(R Z5794 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,(R (R Z1971 u110 110) u118 118),Z3762,(R Z5095 u112 112)⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z7078 u44 44),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R u46 Z2299 46),Z4631,(R Z5285 u112 112)⟩,⟨⟨(R u71 Z1165 71),(R Z7703 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2660,(R Z4852 u112 112),Z5408⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5465,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z7844 u44 44) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2767 u118 118) u125 125),(R Z4885 u112 112)⟩,⟨⟨Z485,Z5709,Z485,Z485⟩,(R u1 Z1663 1),Z3469,Z5012⟩,⟨⟨(R u71 Z745 71),(R (R Z5841 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2030,Z3830,Z5151⟩,⟨⟨(R Z1018 u92 92),(R Z7263 u52 52),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u63 Z2404 63),Z4760,(R Z5325 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5497 u124 124),Z289,Z289⟩,(R u28 Z1346 28),(R (R Z2876 u120 120) u127 127),Z4916⟩,⟨⟨(R u28 Z552 28),(R Z5733 u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3563,(R Z5036 u112 112)⟩,⟨⟨(R Z806 u112 112),(R Z6804 u52 52),(R Z806 u112 112),(R Z806 u112 112)⟩,(R u46 Z2154 46),Z3881,Z5198⟩,⟨⟨Z1076,(R Z7470 u44 44),Z1076,Z1076⟩,(R u57 Z2509 57),Z4789,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5567 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 Z1404 28),Z3018,(R Z4945 u112 112)⟩,⟨⟨(R Z598 u92 92),(R Z5766 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1920 u69 69) u97 97),Z3656,Z5078⟩,⟨⟨(R u66 Z909 66),(R Z6955 u44 44),(R u66 Z909 66),(R u66 Z909 66)⟩,Z2238,(R Z4525 u112 112),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z7576 u52 52),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2608 u118 118) u122 122),(R Z4814 u100 100),(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5670 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1553,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4971⟩,⟨⟨Z683,Z5802,Z683,Z683⟩,(R (R Z1976 u110 110) u118 118),Z3778,(R Z5100 u124 124)⟩,⟨⟨Z970,(R Z7105 u52 52),Z970,Z970⟩,Z2339,(R Z4703 u124 124),(R Z5292 u112 112)⟩,⟨⟨(R u71 Z1172 71),(R Z7778 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2664,Z4860,Z5421⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5445 u100 100),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u56 Z1186 56),(R Z7801 u52 52),(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),Z4868⟩,⟨⟨Z459,(R Z5682 u100 100),Z459,Z459⟩,(R u96 Z1580 96),Z3357,(R Z4994 u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5818 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1996 7),Z3789,(R (R Z5131 u100 100) u112 112)⟩,⟨⟨Z976,(R Z7154 u44 44),Z976,Z976⟩,(R u62 (R u46 Z2351 46) 62),(R Z4739 u100 100),Z5303⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5473,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u121 Z1274 121),(R u56 Z2826 56),Z4894⟩,⟨⟨Z515,(R Z5715 u124 124),Z515,Z515⟩,Z1729,Z3503,Z5017⟩,⟨⟨Z754,(R Z5858 u124 124),Z754,Z754⟩,(R u56 Z2049 56),Z3854,Z5159⟩,⟨⟨Z1032,(R Z7292 u52 52),Z1032,Z1032⟩,Z2438,(R Z4766 u124 124),(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5524 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1384,(R u57 Z2939 57),Z4926⟩,⟨⟨Z577,(R Z5745 u124 124),Z577,Z577⟩,Z1822,Z3583,Z5043⟩,⟨⟨Z875,(R Z6852 u44 44),Z875,Z875⟩,(R (R Z2187 u110 110) u122 122),Z3886,Z5212⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7499 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2538 121),Z4795,Z5373⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5655 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u28 Z1415 28) u32 32),(R u63 (R u57 Z3029 57) 63),(R Z4954 u100 100)⟩,⟨⟨Z641,Z5775,Z641,Z641⟩,(R u46 Z1926 46),Z3716,Z5083⟩,⟨⟨Z938,(R Z6988 u44 44),Z938,Z938⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z4561 u112 112),Z5269⟩,⟨⟨(R u7 Z1141 7),(R (R Z7628 u44 44) u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2632,(R Z4841 u100 100),(R Z5397 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5449 u100 100),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1210 96),(R Z7823 u44 44),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R Z2741 u54 54) u61 61),(R Z4876 u112 112)⟩,⟨⟨Z478,(R (R Z5688 u100 100) u112 112),Z478,Z478⟩,(R u96 Z1585 96),Z3382,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u7 Z716 7),Z5824,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2013 71),Z3806,Z5140⟩,⟨⟨(R u28 Z984 28),(R Z7172 u52 52),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u62 (R u46 Z2360 46) 62),Z4745,Z5317⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5482,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1313 u30 30) u58 58),(R u63 (R u56 Z2834 56) 63),Z4905⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5723 u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u66 Z1758 66),Z3528,Z5023⟩,⟨⟨(R Z783 u32 32),Z6757,(R Z783 u32 32),(R Z783 u32 32)⟩,Z2083,Z3861,(R Z5170 u124 124)⟩,⟨⟨Z1053,Z7396,Z1053,Z1053⟩,(R (R Z2451 u112 112) u127 127),Z4774,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5535 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1391 u92 92),(R u121 Z2955 121),Z4933⟩,⟨⟨Z585,Z5755,Z585,Z585⟩,(R (R Z1844 u44 44) u52 52),Z3591,(R Z5052 u124 124)⟩,⟨⟨Z901,Z6864,Z901,Z901⟩,(R Z2210 u44 44),(R Z4093 u112 112),(R Z5220 u124 124)⟩,⟨⟨Z1105,(R Z7520 u52 52),Z1105,Z1105⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4802,Z5377⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5661 u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1470 u30 30) u61 61),(R u57 Z3034 57),(R Z4959 u112 112)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5784 u124 124),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1951,Z3739,Z5092⟩,⟨⟨Z950,(R Z7027 u44 44),Z950,Z950⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z4595 u112 112),Z5277⟩,⟨⟨(R u71 Z1158 71),(R Z7641 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2645,(R (R Z4847 u100 100) u124 124),Z5403⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5456,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u96 Z1225 96),(R Z7829 u44 44),(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2761,(R Z4881 u124 124)⟩,⟨⟨Z482,(R (R Z5700 u100 100) u124 124),Z482,Z482⟩,(R u128 (R u96 Z1642 96) 128),Z3413,Z5006⟩,⟨⟨(R u71 Z739 71),(R Z5833 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2021 71),Z3827,Z5148⟩,⟨⟨Z1003,(R Z7225 u52 52),Z1003,Z1003⟩,(R u62 (R u46 Z2367 46) 62),Z4753,Z5321⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5489 u112 112),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2872 u120 120) u127 127),Z4913⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5728,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z1787,Z3545,Z5031⟩,⟨⟨(R u96 Z796 96),(R Z6789 u44 44),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u121 Z2115 121),Z3868,(R (R Z5176 u112 112) u124 124)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z7459 u52 52),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2463,Z4784,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5559 u112 112),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u28 Z1398 28),(R u121 Z2962 121),Z4941⟩,⟨⟨(R Z595 u92 92),Z5762,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1905,Z3611,Z5073⟩,⟨⟨Z905,(R Z6876 u52 52),Z905,Z905⟩,Z2224,Z4215,(R Z5250 u100 100)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z7562 u44 44) u52 52),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2589,Z4808,(R Z5383 u112 112)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5666 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1496 u94 94) u125 125),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4967 u100 100)⟩,⟨⟨Z663,(R Z5796 u112 112),Z663,Z663⟩,(R Z1973 u118 118),Z3763,Z5096⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z7091 u44 44),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u46 Z2304 46),(R Z4655 u112 112),Z5287⟩,⟨⟨(R u71 Z1167 71),(R Z7723 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2661,Z4853,(R Z5410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5466 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),(R Z7845 u44 44),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨(R u66 Z486 66),(R Z5710 u112 112),(R u66 Z486 66),(R u66 Z486 66)⟩,Z1712,Z3470,Z5013⟩,⟨⟨(R u71 Z746 71),(R Z5843 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u56 Z2036 56),Z3833,Z5152⟩,⟨⟨(R Z1020 u92 92),(R Z7283 u44 44),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u63 Z2407 63),(R Z4761 u112 112),(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5499,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u28 Z1347 28),(R u56 Z2888 56),Z4917⟩,⟨⟨(R u28 Z554 28),(R Z5734 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),Z3564,(R Z5037 u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z6814 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2160 u44 44) u58 58),Z3882,Z5200⟩,⟨⟨Z1077,(R Z7479 u44 44),Z1077,Z1077⟩,(R u57 Z2512 57),Z4791,Z5367⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5570 u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1408 28),(R u63 (R u57 Z3019 57) 63),Z4946⟩,⟨⟨Z599,(R Z5768 u112 112),Z599,Z599⟩,(R Z1921 u69 69),Z3658,Z5079⟩,⟨⟨(R u66 Z910 66),(R Z6957 u52 52),(R u66 Z910 66),(R u66 Z910 66)⟩,Z2239,(R Z4527 u112 112),Z5260⟩,⟨⟨(R u7 Z1132 7),(R Z7584 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2610 u122 122),(R Z4824 u124 124),Z5391⟩⟩,⟨⟨⟨Z440,(R Z5672 u100 100),Z440,Z440⟩,(R u63 Z1566 63),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4972 u112 112)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5805 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1977,Z3780,Z5105⟩,⟨⟨Z971,(R Z7114 u44 44),Z971,Z971⟩,(R (R Z2342 u110 110) u125 125),Z4733,(R Z5293 u112 112)⟩,⟨⟨(R u71 Z1174 71),(R Z7787 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2665,(R Z4861 u112 112),(R Z5424 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z5446 u100 100),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u56 Z1195 56),(R Z7808 u44 44),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4869 u112 112)⟩,⟨⟨(R Z461 u2 2),(R Z5683 u100 100),(R Z461 u2 2),(R Z461 u2 2)⟩,(R u96 Z1581 96),Z3373,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5819 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2007 71),Z3801,(R Z5132 u100 100)⟩,⟨⟨(R u28 Z978 28),(R Z7163 u44 44),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u62 (R u46 Z2354 46) 62),Z4741,Z5313⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z5474 u112 112),(R u66 Z181 66),(R u66 Z181 66)⟩,Z1288,(R u63 (R u56 Z2827 56) 63),(R Z4896 u124 124)⟩,⟨⟨Z525,Z5717,Z525,Z525⟩,Z1755,Z3505,(R Z5019 u124 124)⟩,⟨⟨Z758,(R Z5864 u124 124),Z758,Z758⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3858,(R Z5163 u124 124)⟩,⟨⟨Z1044,(R Z7351 u52 52),Z1044,Z1044⟩,Z2440,Z4768,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5525 u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1388 u92 92),(R u57 Z2945 57),Z4927⟩,⟨⟨Z579,(R Z5748 u124 124),Z579,Z579⟩,Z1825,Z3585,(R Z5045 u124 124)⟩,⟨⟨Z877,(R Z6854 u52 52),Z877,Z877⟩,(R (R Z2188 u110 110) u122 122),Z4031,Z5214⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7508 u44 44),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2544 121),(R Z4797 u124 124),Z5374⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5656 u100 100) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u28 Z1419 28) u32 32),(R u63 (R u57 Z3030 57) 63),Z4955⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5777 u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u46 Z1929 46),Z3719,(R Z5086 u124 124)⟩,⟨⟨Z940,(R Z6990 u52 52),Z940,Z940⟩,(R (R Z2291 u112 112) u124 124),(R Z4563 u112 112),(R Z5270 u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z7630 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2634 u52 52),(R (R Z4842 u100 100) u112 112),(R Z5398 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5450 u100 100),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1213 96),(R Z7825 u52 52),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R Z2743 u54 54) u61 61),Z4877⟩,⟨⟨Z479,(R (R Z5689 u100 100) u112 112),Z479,Z479⟩,(R Z1605 u127 127),Z3385,Z5002⟩,⟨⟨(R u7 Z725 7),(R Z5826 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2016 71),Z3809,(R Z5141 u112 112)⟩,⟨⟨(R u28 Z987 28),(R Z7198 u44 44),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u62 (R u46 Z2362 46) 62),Z4747,Z5318⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5484,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 Z2836 63),Z4906⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5725 u112 112),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R (R Z1759 u97 97) u100 100),Z3530,(R Z5027 u124 124)⟩,⟨⟨(R Z784 u32 32),(R Z6760 u44 44),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u57 Z2086 57),Z3862,(R Z5172 u112 112)⟩,⟨⟨Z1058,(R Z7409 u52 52),Z1058,Z1058⟩,(R (R Z2452 u112 112) u127 127),Z4776,(R (R Z5356 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5544 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1392 u92 92),(R u121 Z2956 121),(R Z4935 u124 124)⟩,⟨⟨Z587,Z5757,Z587,Z587⟩,Z1871,Z3593,Z5063⟩,⟨⟨(R u66 Z902 66),(R Z6865 u44 44),(R u66 Z902 66),(R u66 Z902 66)⟩,(R Z2212 u44 44),(R Z4095 u112 112),Z5225⟩,⟨⟨Z1108,(R Z7537 u52 52),Z1108,Z1108⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4805,Z5378⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5663 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1472 u30 30) u61 61),(R u121 Z3058 121),Z4960⟩,⟨⟨Z652,Z5790,Z652,Z652⟩,Z1954,Z3754,Z5093⟩,⟨⟨Z952,(R Z7029 u52 52),Z952,Z952⟩,Z2295,Z4603,(R Z5278 u112 112)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7683 u44 44) u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2646,Z4849,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z5457 u112 112),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1231 u120 120),Z7841,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2764,(R Z4883 u112 112)⟩,⟨⟨(R u66 Z483 66),(R (R Z5703 u100 100) u124 124),(R u66 Z483 66),(R u66 Z483 66)⟩,(R u128 (R u96 Z1652 96) 128),Z3415,Z5008⟩,⟨⟨(R u71 Z740 71),(R Z5838 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2022 71),Z3828,Z5149⟩,⟨⟨Z1009,(R Z7246 u52 52),Z1009,Z1009⟩,(R u62 (R u46 Z2368 46) 62),(R Z4756 u100 100),Z5322⟩⟩,⟨⟨⟨Z287,(R Z5490 u112 112),Z287,Z287⟩,Z1341,(R (R Z2873 u120 120) u127 127),(R Z4914 u112 112)⟩,⟨⟨Z546,(R Z5730 u124 124),Z546,Z546⟩,Z1788,Z3546,Z5032⟩,⟨⟨(R u96 Z798 96),(R Z6791 u52 52),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u121 Z2121 121),Z3875,(R Z5181 u124 124)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z7464 u44 44),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R (R Z2479 u44 44) u64 64),(R Z4787 u100 100),Z5363⟩⟩,⟨⟨⟨Z334,(R Z5564 u124 124),Z334,Z334⟩,(R u28 Z1402 28),(R u121 Z2963 121),Z4942⟩,⟨⟨(R Z596 u92 92),Z5763,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1911,Z3620,(R Z5076 u100 100)⟩,⟨⟨(R u66 Z906 66),(R (R Z6879 u44 44) u52 52),(R u66 Z906 66),(R u66 Z906 66)⟩,Z2236,Z4295,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7564 u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2602,Z4809,Z5384⟩⟩,⟨⟨⟨Z386,(R Z5667 u100 100),Z386,Z386⟩,(R (R Z1497 u94 94) u125 125),(R u63 Z3231 63),Z4968⟩,⟨⟨Z679,(R Z5797 u112 112),Z679,Z679⟩,(R (R Z1974 u110 110) u118 118),Z3775,Z5097⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z7093 u52 52),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R Z2321 u61 61),Z4675,Z5288⟩,⟨⟨(R u71 Z1169 71),(R Z7727 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2662,Z4854,(R Z5413 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R Z7848 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2770 u118 118) u125 125),Z4889⟩,⟨⟨(R Z489 u73 73),Z5711,(R Z489 u73 73),(R Z489 u73 73)⟩,Z1723,Z3471,(R Z5014 u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R Z5845 u112 112) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u56 Z2042 56),Z3835,Z5153⟩,⟨⟨(R Z1021 u92 92),(R Z7285 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u63 Z2409 63),Z4762,Z5329⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z5501 u124 124),(R u66 Z291 66),(R u66 Z291 66)⟩,(R u28 Z1349 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4919 u124 124)⟩,⟨⟨(R u28 Z563 28),(R (R Z5736 u112 112) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z3566,(R Z5038 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z6816 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2183 u110 110) u122 122),Z3883,(R Z5201 u112 112)⟩,⟨⟨Z1079,(R (R Z7484 u44 44) u52 52),Z1079,Z1079⟩,(R u57 Z2518 57),(R Z4792 u112 112),Z5368⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5575 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u28 Z1409 28),(R u57 Z3020 57),Z4947⟩,⟨⟨Z628,(R Z5769 u112 112),Z628,Z628⟩,(R (R Z1922 u69 69) u97 97),Z3707,Z5080⟩,⟨⟨(R Z912 u81 81),(R Z6969 u52 52),(R Z912 u81 81),(R Z912 u81 81)⟩,Z2240,Z4535,(R Z5261 u112 112)⟩,⟨⟨(R u7 Z1135 7),(R Z7586 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2611 u118 118) u122 122),(R Z4838 u100 100),Z5392⟩⟩,⟨⟨⟨Z452,(R (R Z5673 u100 100) u112 112),Z452,Z452⟩,(R u63 Z1568 63),Z3335,(R Z4977 u124 124)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5807,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u7 Z1984 7),Z3783,(R Z5108 u112 112)⟩,⟨⟨(R u28 Z972 28),(R Z7124 u44 44),(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2344 u110 110) u125 125),Z4734,(R Z5294 u112 112)⟩,⟨⟨(R u71 Z1175 71),(R Z7791 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2696,Z4862,(R Z5429 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19376 ok19376)
