import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s26595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733702887145500) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 963886874530332756) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 138003608354910) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 385041) (lf 7822257251347178405932) (lf 385041) (lf 385041)) (node (lf 3557187605) (lf 137998776573974) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278219) (lf 7674701309857208188966) (lf 51133398278219) (lf 51133398278219)) (lf 3162443)) (node (node (lf 118209782145171) (lf 954862083894837300) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 1130512368188047382) (lf 12819325111) (lf 12819325111)) (lf 6913040483) (lf 3391869)) (node (node (lf 1826971) (lf 963870383869182006) (lf 1826971) (lf 1826971)) (node (lf 972891882010476680) (lf 1103503965637296166) (lf 972891882010476680) (lf 972891882010476680)) (lf 1859795) (lf 819738701910687768))) (node (node (node (lf 872488965) (lf 7822338307344378200092) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1008922872817385556) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 8191210127429340741640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162395)) (node (node (lf 3422773267) (lf 8634031084182186917932) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 1103478674856214536) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 8191291221909447508030) (lf 6510321741) (lf 6510321741)) (lf 3359067)) (node (node (lf 5972893717) (lf 98964100300852) (lf 5972893717) (lf 5972893717)) (node (lf 6644392003) (lf 1130517866014703642) (lf 6644392003) (lf 6644392003)) (lf 13208400242012121219142) (lf 1008905279020367879)) (node (node (lf 123156108116120) (lf 100063075156022) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388921925) (lf 1130507971886301232) (lf 44535388921925) (lf 44535388921925)) (lf 974951) (lf 954846690732048408))) (node (node (node (lf 73735) (lf 85769423896604) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1008923971121053782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 7010456383720266088468) (lf 135804250415255) (lf 135804250415255)) (lf 3227943)) (node (node (lf 99516071190675) (lf 94564845912108) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405189058061565976) (lf 1130488178260787212) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 6376087639) (lf 3457381)) (node (node (lf 10404224881745549475850) (lf 7527109351664846848054) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11953940561512599404548) (lf 1130514567882424352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15906480301) (lf 7822122132363240767512)) (node (node (lf 55528357404707) (lf 963872582892437562) (lf 55528357404707) (lf 55528357404707)) (node (lf 130306155323533) (lf 1130514569895690302) (lf 130306155323533) (lf 130306155323533)) (lf 2056413) (lf 1008889886260592664))) (node (node (node (lf 1155085) (lf 810742496966901804) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8053882970) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 6493974574551758274586) (lf 66526426865689) (lf 66526426865689)) (lf 3473717)) (node (node (lf 7822122132367603810436) (lf 837768493582991412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124077) (lf 1130491477332590612) (lf 4094124077) (lf 4094124077)) (lf 123710025179345) (lf 3457393)) (node (node (lf 85837127663781805736230924) (lf 8633995060882726027318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13356277897) (lf 1103496268921569316) (lf 13356277897) (lf 13356277897)) (lf 974899) (lf 7822230218754297856024)) (node (node (lf 12282290339) (lf 954875278705459276) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (lf 3162371) (lf 7895981168451274506268)))) (node (node (node (node (lf 286739) (lf 819740900128636956) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 8634040113371674230868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972369477) (lf 5534689829625983565832) (lf 48933972369477) (lf 48933972369477)) (lf 3244301)) (node (node (lf 2214731789) (lf 837764095536480300) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 1103458883646619656) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 855777395071238186) (lf 52232909840411) (lf 52232909840411)) (lf 3490125)) (node (node (lf 18143619768341) (lf 963869282344288308) (lf 18143619768341) (lf 18143619768341)) (node (lf 516129) (lf 1130525562327777302) (lf 516129) (lf 516129)) (lf 7181492323) (lf 3506557)) (node (node (lf 999903581619568790) (lf 1053942375477100598) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 58829979639883) (lf 1130500274902138922) (lf 58829979639883) (lf 58829979639883)) (lf 2007157) (lf 7822257240352062128152))) (node (node (node (lf 2483134469) (lf 918820093407363100) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 116556286427220) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834291348) (lf 7674755336560062316552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293467)) (node (node (lf 14161191059) (lf 8265105209906579554348) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 1103489669972656136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241755165) (lf 999903578263633982) (lf 6241755165) (lf 6241755165)) (lf 3490139)) (node (node (lf 5972893705) (lf 1008905280094470196) (lf 5972893705) (lf 5972893705)) (node (lf 15235326147) (lf 1130493677161185312) (lf 15235326147) (lf 15235326147)) (lf 61030076801099) (lf 98964099989515)) (node (node (lf 3422855203) (lf 100063612108854) (lf 3422855203) (lf 3422855203)) (node (lf 44535388872717) (lf 1130514568956166192) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647) (lf 963853889181499416))) (node (node (node (lf 1122313) (lf 1008892086491807772) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 117655261184086) (lf 4228259887) (lf 4228259887)) (node (lf 9076770979996205891734) (lf 855765300443332628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195179)) (node (node (lf 117110136283283) (lf 94566053969964) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576115739) (lf 1130494775330652172) (lf 34638576115739) (lf 34638576115739)) (lf 1843297) (lf 3408231)) (node (node (lf 12550643867) (lf 8264979114614571089974) (lf 12550643867) (lf 12550643867)) (node (lf 14295867589) (lf 1130522264463933472) (lf 14295867589) (lf 14295867589)) (lf 62129856929871) (lf 6641602569237720039448)) (node (node (lf 10773132750418740527108) (lf 102262635184186) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898132620) (lf 999903578733396030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007277) (lf 83569729634328))) (node (node (node (lf 80999653353768227677749252) (lf 8633886968994110799916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92484965266054652776169490) (lf 8053981274) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564384981) (lf 8191147090228696973344) (lf 14564384981) (lf 14564384981)) (lf 3391803)) (node (node (lf 1237015) (lf 7896125296833490157620) (lf 1237015) (lf 1237015)) (node (lf 499741) (lf 1130507970007253012) (lf 499741) (lf 499741)) (lf 123709890961617) (lf 3424627)) (node (node (lf 88521223348365) (lf 954863182601158710) (lf 88521223348365) (lf 88521223348365)) (node (lf 1777863) (lf 134701181157412) (lf 1777863) (lf 1777863)) (lf 13651122103079349665842) (lf 810731502521712664)) (node (node (lf 1368229) (lf 112156897656908) (lf 1368229) (lf 1368229)) (node (lf 62127843418129) (lf 134703462858822) (lf 62127843418129) (lf 62127843418129)) (lf 3227907) (lf 8633850931400998748188)))) (node (node (node (node (lf 1204357) (lf 8633895967397272535068) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 116554944168020) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 7231799291609604079624) (lf 48933972254741) (lf 48933972254741)) (lf 3211535)) (node (node (lf 3288473609) (lf 918828888829296684) (lf 3288473609) (lf 3288473609)) (node (lf 1098977826827436180) (lf 1130488177992351752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765570287955624935450) (lf 8191237178713918963774) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424597)) (node (node (lf 2214797335) (lf 8634040095779488186420) (lf 2214797335) (lf 2214797335)) (node (lf 4094042145) (lf 1130494776270176282) (lf 4094042145) (lf 4094042145)) (lf 15772442787) (lf 3408255)) (node (node (lf 6509830173) (lf 8634085132875273601078) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918090) (lf 1130514568553513002) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 958517) (lf 837753101091291160))) (node (node (node (lf 11074084997) (lf 954848889621086236) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 1053958868554301524) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232775720983) (lf 7674521151578461880332) (lf 52232775720983) (lf 52232775720983)) (lf 3490077)) (node (node (lf 1220629) (lf 963864886311043116) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 1130517864806744072) (lf 8120623157) (lf 8120623157)) (lf 14832804045) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 98963563511860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161633475) (lf 1130500274231050272) (lf 14161633475) (lf 14161633475)) (lf 1630363545428901930) (lf 116556286296075)) (node (node (lf 11208532131) (lf 918836586618650682) (lf 11208532131) (lf 11208532131)) (node (lf 12249052440094493409292) (lf 1130525564072607792) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 8121147481) (lf 963853890657894424))) (node (node (node (lf 1188963496369373188) (lf 85769960865820) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449468971) (lf 1053959968602800214) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 7969741119849947774998) (lf 53332287348821) (lf 53332287348821)) (lf 3440941)) (node (node (lf 99516071190661) (lf 819754094268170292) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584834534455804051482) (lf 855760902866583564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332689952801) (lf 3391851)) (node (node (lf 1286173) (lf 837769593765707830) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1103473179177041956) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 7895981166252251250712)) (node (node (lf 12148121765) (lf 102262635282490) (lf 12148121765) (lf 12148121765)) (node (lf 5436465223) (lf 134702925987902) (lf 5436465223) (lf 5436465223)) (lf 7986864223) (lf 83570937610264))) (node (node (node (lf 112710479093893) (lf 7822239236948668891180) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 123153356292192) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 855771897513099296) (lf 14564384921) (lf 14564384921)) (lf 3522881)) (node (node (lf 84023517546404981246148614) (lf 918833286875807796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1130491477466808342) (lf 1564735) (lf 1564735)) (lf 141302345441441) (lf 3424633)) (node (node (lf 990878240020267148) (lf 8634031089679745056822) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027366537) (lf 1130500274633703462) (lf 14027366537) (lf 14027366537)) (lf 2007251) (lf 810731503863889944)) (node (node (lf 11879620745) (lf 112158239834188) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 138002266177610) (lf 1728595) (lf 1728595)) (lf 3293443) (lf 7527082315773431414812)))) (node (node (node (node (lf 1597587) (lf 7896044218846057807900) (lf 1597587) (lf 1597587)) (node (lf 128655344107691) (lf 116556286345300) (lf 128655344107691) (lf 128655344107691)) (node (lf 102762974726248130400518164) (lf 7010483398720960593928) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162391)) (node (node (lf 5436219409) (lf 954857685043019820) (lf 5436219409) (lf 5436219409)) (node (lf 4228309031) (lf 1130493675550572552) (lf 4228309031) (lf 4228309031)) (node (lf 6241869909) (lf 8191246185913173721150) (lf 6241869909) (lf 6241869909)) (lf 3424599)) (node (node (lf 5972893719) (lf 98962758123572) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1130507970409906202) (lf 4765294659) (lf 4765294659)) (lf 1603345245797105700) (lf 83570936971271)) (node (node (lf 10805813401) (lf 1053942375477182518) (lf 10805813401) (lf 10805813401)) (node (lf 15705145547) (lf 93466340999210) (lf 15705145547) (lf 15705145547)) (lf 991351) (lf 7896161310237346398232))) (node (node (node (lf 11074183301) (lf 963856090218020892) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 117654590013526) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 8191075021639542636556) (lf 119311441748119) (lf 119311441748119)) (lf 3277089)) (node (node (lf 46732801155093) (lf 94565516918828) (lf 46732801155093) (lf 46732801155093)) (node (lf 434201) (lf 1130525561388253192) (lf 434201) (lf 434201)) (lf 1826911) (lf 3514795)) (node (node (lf 972865490711117960) (lf 98964100399156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 55531042021443) (lf 1130511269347491872) (lf 55531042021443) (lf 55531042021443)) (lf 9224435015574619766954) (lf 6346382606463792283672)) (node (node (lf 11476983971) (lf 954865382295502906) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (lf 761917) (lf 1053925882802683928))) (node (node (node (lf 106507) (lf 6862999537914772619308) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 123153356161114) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 855766399954960406) (lf 53332287348761) (lf 53332287348761)) (lf 3309873)) (node (node (lf 117108525670533) (lf 8633895980591412068404) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998013082) (lf 1103503963892465676) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 12986944728738600517664) (lf 3285391)) (node (node (lf 15944730714125) (lf 918834385582129206) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 1103486373316771876) (lf 14430036163) (lf 14430036163)) (lf 202317723467824) (lf 774702706844860440)) (node (node (lf 1368103) (lf 954875277229064268) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1103503967650562116) (lf 7449731147) (lf 7449731147)) (lf 210014640652350) (lf 6715389547731715719196))) (node (node (node (lf 112160656171140) (lf 819749696892747820) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824099) (lf 128650914381926) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 855774096536354852) (lf 15101272217) (lf 15101272217)) (lf 3162439)) (node (node (lf 118207768879251) (lf 7896161325630509187124) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 1130496975025029142) (lf 4228309039) (lf 4228309039)) (lf 9445746397716005126304) (lf 3539321)) (node (node (lf 1564833) (lf 963870382527004726) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 1130512369261789222) (lf 1777873) (lf 1777873)) (lf 2023635) (lf 7896026202248525037592)) (node (node (lf 96768164659336) (lf 112157703061580) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107619411) (lf 134704670818392) (lf 6107619411) (lf 6107619411)) (lf 3383707) (lf 810733701544968220))))) (node (node (node (node (node (lf 286725) (lf 6863008536317934354460) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 8265105231896812109908) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 385035) (lf 837764094731173932) (lf 385035) (lf 385035)) (node (lf 4094074901) (lf 137999716098084) (lf 4094074901) (lf 4094074901)) (node (lf 51133398212635) (lf 7969849215037097885734) (lf 51133398212635) (lf 51133398212635)) (lf 3195211)) (node (node (lf 14429905047) (lf 8634031088580233429044) (lf 14429905047) (lf 14429905047)) (node (lf 12819316918) (lf 1130514567211335702) (lf 12819316918) (lf 12819316918)) (lf 7181475939) (lf 3416479)) (node (node (lf 1564823) (lf 1008906378532306998) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1130525563401519142) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 8633895965198249279512))) (node (node (node (lf 1409359877) (lf 8265060165114212745244) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 116555078467668) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834406036) (lf 855758703373565960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195163)) (node (node (lf 10134659219) (lf 954857686519414828) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1130500272620437512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 936853183480332350) (lf 6510321693) (lf 6510321693)) (lf 3391835)) (node (node (lf 2214797321) (lf 1008905279289163828) (lf 2214797321) (lf 2214797321)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (lf 13208400242012121219110) (lf 1053941275965161479)) (node (node (lf 1335331) (lf 100063612026934) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 1103489672657010736) (lf 44535388921869) (lf 44535388921869)) (lf 974935) (lf 8634031073187070640152))) (node (node (node (lf 188423) (lf 85769960767516) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1008923971792142422) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 6493974571253223391252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260711)) (node (node (lf 117108257235091) (lf 94566053871660) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 720652914045222924) (lf 1531963) (lf 1531963)) (lf 12913153249393756520526) (lf 3506533)) (node (node (lf 10404368996933625331722) (lf 7822257256844736544822) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13758931139) (lf 1103496268653133856) (lf 13758931139) (lf 13758931139)) (lf 130307833036972) (lf 702645110793535512)) (node (node (lf 55528894275619) (lf 1008908577555562554) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898132676) (lf 1130517868430622782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105589) (lf 8634085116382599184408))) (node (node (node (lf 42333143965709) (lf 8264952087519248678956) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 128649974825050) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 7010483408616565243930) (lf 66526963769369) (lf 66526963769369)) (lf 3522869)) (node (node (lf 7822230218758660702340) (lf 8633913994989921583156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124061) (lf 1130493676355878932) (lf 4094124061) (lf 4094124061)) (lf 141302345490649) (lf 3482023)) (node (node (lf 88521223397525) (lf 918834387058524214) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564335815) (lf 1103500666968145956) (lf 14564335815) (lf 14564335815)) (lf 811091) (lf 7896017195049270280216)) (node (node (lf 12215181474) (lf 954875279242330188) (lf 12215181474) (lf 12215181474)) (node (lf 62127843434573) (lf 1103500669249847366) (lf 62127843434573) (lf 62127843434573)) (lf 3187075) (lf 774704903854850076)))) (node (node (node (node (lf 548883) (lf 8264961085922410414108) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 963886876006727764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 5903624711100845686792) (lf 46734814781461) (lf 46734814781461)) (lf 3260685)) (node (node (lf 3288473613) (lf 8633913990591875072044) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1130480481410842632) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 8191210149419573297200) (lf 50033349713947) (lf 50033349713947)) (lf 3178833)) (node (node (lf 13745439023113) (lf 8265105214304626065460) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228259873) (lf 137998776516630) (lf 4228259873) (lf 4228259873)) (lf 6913024067) (lf 3539325)) (node (node (lf 1318945) (lf 100063611928630) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 1130507971483648042) (lf 58829979607107) (lf 58829979607107)) (lf 991349) (lf 7896044216647034552344))) (node (node (node (lf 4630618117) (lf 918820093944234012) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 1053958868151615572) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 12013723795) (lf 963864884968865836) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 1103490769484300296) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305045) (lf 3162463)) (node (node (lf 88520954929289) (lf 1008905280631341108) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624729795) (lf 1130494776672829472) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 100063611633675)) (node (node (lf 2886000675) (lf 918836584605384762) (lf 2886000675) (lf 2886000675)) (node (lf 12249052440094493458500) (lf 1103496269726875696) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7986667575) (lf 8265105198911463276568))) (node (node (node (lf 9739988966106397196292) (lf 85768752889884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 117655798054998) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 7010483406417541988374) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309867)) (node (node (lf 86321931657349) (lf 7527091336166825705524) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638576050203) (lf 1130496974353940492) (lf 34638576050203) (lf 34638576050203)) (lf 53332690051161) (lf 3424615)) (node (node (lf 102814874558611) (lf 837769592960401462) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295801989) (lf 999887086058979360) (lf 14295801989) (lf 14295801989)) (lf 7584211047) (lf 6715389545532692463640)) (node (node (lf 11611185315) (lf 102262635266106) (lf 11611185315) (lf 11611185315)) (node (lf 8707854107422429315212) (lf 1103503967247908926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007261) (lf 83570400722968))) (node (node (node (lf 81000833945388945089052676) (lf 810742498443296812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 123153356193888) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 7674701306558673305632) (lf 119311441764505) (lf 119311441764505)) (lf 3506491)) (node (node (lf 47832447000599) (lf 918833286070501428) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 137998642298900) (lf 4094074925) (lf 4094074925)) (lf 123709890961569) (lf 3252619)) (node (node (lf 121506572181645) (lf 8265096208204882935862) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564253833) (lf 137999716040740) (lf 14564253833) (lf 14564253833)) (lf 2023669) (lf 810731502655930392)) (node (node (lf 11879637129) (lf 112157031874636) (lf 11879637129) (lf 11879637129)) (node (lf 12396644407632502292496) (lf 138001997742150) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3252619) (lf 774704905868115996)))) (node (node (node (node (lf 1335429) (lf 819740902141902876) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 116555078385748) (lf 129205167022243) (lf 129205167022243)) (node (lf 102762974726248130400632900) (lf 7969669054559328321544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244303)) (node (node (lf 5435957257) (lf 8633995055385167888428) (lf 5435957257) (lf 5435957257)) (node (lf 134152566636692) (lf 1103469878763061256) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765561280206010400794) (lf 882809987951788094) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3473749)) (node (node (lf 48930482233367) (lf 963869283820683316) (lf 48930482233367) (lf 48930482233367)) (node (lf 401441) (lf 1130496975293464602) (lf 401441) (lf 401441)) (lf 128658095751330) (lf 3441023)) (node (node (lf 6509830169) (lf 1008906379606097974) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 1130517867088445482) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007253) (lf 837753101628162072))) (node (node (node (lf 10000375941) (lf 954848889755303964) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672459788) (lf 1053958869091172436) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232641372183) (lf 7010456379322219577356) (lf 52232641372183) (lf 52232641372183)) (lf 3522845)) (node (node (lf 46732801122323) (lf 94564711612460) (lf 46732801122323) (lf 46732801122323)) (node (lf 450585) (lf 1103500665089097736) (lf 450585) (lf 450585)) (lf 14832803997) (lf 3408225)) (node (node (lf 972865490711134356) (lf 98964100382772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235375299) (lf 855771897982861344) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 1008923970718318603)) (node (node (lf 11476967587) (lf 7896161328929044070458) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 134701986463792) (lf 114912724082885) (lf 114912724082885)) (lf 1693419988264583256) (lf 963853891194765336))) (node (node (node (lf 1188963496839159814) (lf 1053928082765594652) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4228243495) (lf 117655798153302) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 7305766419586253045782) (lf 66526426882133) (lf 66526426882133)) (lf 3457325)) (node (node (lf 117108257235077) (lf 8264961099116549947444) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 1103486371706159116) (lf 105015911211163) (lf 105015911211163)) (lf 53332555800657) (lf 3441003)) (node (node (lf 18143888236565) (lf 837769594302578742) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 1130494776941264932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 202317723713616) (lf 774702704831594520)) (node (node (lf 11611185285) (lf 1053944574903140410) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 138001460871230) (lf 6376005711) (lf 6376005711)) (lf 7986864191) (lf 1053925883742339096))) (node (node (node (lf 112711552835717) (lf 7896026213243641315372) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 8053899364) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 7231979450987862016036) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 10256777044238889312262) (lf 8633995059783214399540) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341815) (lf 1103472078725873686) (lf 4228341815) (lf 4228341815)) (lf 9445746397716005191888) (lf 3449251)) (node (node (lf 990879889489035404) (lf 954863184077553718) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1777861) (lf 1130507971215212582) (lf 1777861) (lf 1777861)) (lf 2007219) (lf 6863008534118911098904)) (node (node (lf 1450149) (lf 1008918474770874444) (lf 1450149) (lf 1450149)) (node (lf 5839167571) (lf 1103500669920936016) (lf 5839167571) (lf 5839167571)) (lf 3318163) (lf 7822230220953321111580)))) (node (node (node (node (lf 1597603) (lf 837755298638151708) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 1008922871475208276) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311307530389) (lf 7969714090555602108424) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 1103473177297993736) (lf 4228309015) (lf 4228309015)) (node (lf 6241869901) (lf 891817187206545470) (lf 6241869901) (lf 6241869901)) (lf 3490135)) (node (node (lf 18143619751945) (lf 98962892341300) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 1130511268944838682) (lf 5033730115) (lf 5033730115)) (lf 13134604253569890156580) (lf 83570936971275)) (node (node (lf 15100813469) (lf 100063075139638) (lf 15100813469) (lf 15100813469)) (node (lf 128656552321218) (lf 134701583810602) (lf 128656552321218) (lf 128656552321218)) (lf 8121147495) (lf 954846689926742040))) (node (node (node (lf 13221666949) (lf 1008892084881145884) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1053959967663145046) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 8191210129628363997196) (lf 122610110881991) (lf 122610110881991)) (lf 3178789)) (node (node (lf 46732801187861) (lf 94566053789740) (lf 46732801187861) (lf 46732801187861)) (node (lf 991285) (lf 134699302109192) (lf 991285) (lf 991285)) (lf 53332690034775) (lf 3375461)) (node (node (lf 1269787) (lf 1053941276368257076) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1103490771094913056) (lf 55531042086981) (lf 55531042086981)) (lf 1126029114627145898) (lf 6641530511643681980440)) (node (node (lf 15235113123) (lf 954865383637680186) (lf 15235113123) (lf 15235113123)) (node (lf 130305886871693) (lf 1103490773108179006) (lf 130305886871693) (lf 130305886871693)) (lf 208914994659388) (lf 83570400641048))) (node (node (node (lf 221195) (lf 7527082324569524437036) (lf 221195) (lf 221195)) (node (lf 7583703085) (lf 6845923418) (lf 7583703085) (lf 7583703085)) (node (lf 66526426882073) (lf 7453367393773962166294) (lf 66526426882073) (lf 66526426882073)) (lf 3277107)) (node (node (lf 117110136348821) (lf 819754095744565300) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126002723126591642) (lf 1130525561656688652) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 12986944728738600452128) (lf 3375473)) (node (node (lf 18143888187405) (lf 8265060179407863906358) (lf 18143888187405) (lf 18143888187405)) (node (lf 14362927298) (lf 1130507971080994852) (lf 14362927298) (lf 14362927298)) (lf 974965) (lf 6715425574329711493144)) (node (node (lf 10846928735012479320070) (lf 8265096220299510841420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 134703328641092) (lf 6375989319) (lf 6375989319)) (lf 210014640521278) (lf 6862963500321660567580))) (node (node (node (lf 112161729912964) (lf 8633895976193365557292) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 8053981286) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905638552) (lf 7010555472807673069606) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211591)) (node (node (lf 12282175639) (lf 954862083089530932) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 1103478675795738646) (lf 516151) (lf 516151)) (lf 9445746397715736690848) (lf 3187075)) (node (node (lf 1826977) (lf 963870382661222454) (lf 1826977) (lf 1826977)) (node (lf 14564335753) (lf 1130514568285077542) (lf 14564335753) (lf 14564335753)) (lf 2023603) (lf 819738701105381400)) (node (node (lf 1400875) (lf 112158239932492) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 138003205701720) (lf 5839151171) (lf 5839151171)) (lf 3178761) (lf 810733701679185948))))) (node (node (node (node (node (lf 548869) (lf 7527091322972686172188) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 963886875201421396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 9961593105863934033926) (lf 8264979109117012951084) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3557072917) (lf 138000118751274) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 8191210143922015158310) (lf 52232909905995) (lf 52232909905995)) (lf 3260747)) (node (node (lf 963870386017198226) (lf 954862084565925940) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516157) (lf 1130517865746268182) (lf 516157) (lf 516157)) (lf 6778806339) (lf 3441021)) (node (node (lf 1826967) (lf 100062269751350) (lf 1826967) (lf 1826967)) (node (lf 50032947060803) (lf 134701315375142) (lf 50032947060803) (lf 50032947060803)) (lf 1728691) (lf 819738702581776408))) (node (node (node (lf 2483101701) (lf 918820092602056732) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 1053958868151599188) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 7453367386077380771848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244315)) (node (node (lf 10403094675) (lf 954857687056285740) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 1103486371437723656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 8191327250706466537534) (lf 6241820749) (lf 6241820749)) (lf 3440987)) (node (node (lf 48930482233353) (lf 1008905279423381556) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 137999044952090) (lf 13624713411) (lf 13624713411)) (lf 13208364209366475784230) (lf 1053941275965161483)) (node (node (lf 2617548835) (lf 1053942375879884854) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 1103490772168654896) (lf 42336231399437) (lf 42336231399437)) (lf 974903) (lf 954846691403137048))) (node (node (node (lf 319495) (lf 1008892085149630492) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 1008923972329013334) (lf 3288719403) (lf 3288719403)) (node (lf 8191327264458147414166) (lf 7010483405318030360596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309863)) (node (node (lf 99516339626131) (lf 94566053888044) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638710399003) (lf 1103469879031496716) (lf 34638710399003) (lf 34638710399003)) (lf 15101321431) (lf 3539301)) (node (node (lf 10404369013426366930954) (lf 7896044233139708969014) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14295802051) (lf 1130517866417356832) (lf 14295802051) (lf 14295802051)) (lf 62129856929895) (lf 702645111464624152)) (node (node (lf 55528894341157) (lf 102261293006906) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 1103500668712976446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105581) (lf 1008889886931681304))) (node (node (node (lf 42333143932933) (lf 810742497637990444) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959857203) (lf 8053899354) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438565912) (lf 8191210137324945391642) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3211577)) (node (node (lf 7822230220957683957892) (lf 837768494790950964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499765) (lf 1130494775867523092) (lf 499765) (lf 499765)) (lf 123710025179297) (lf 3359091)) (node (node (lf 88521223397517) (lf 918834387595395126) (lf 88521223397517) (lf 88521223397517)) (node (lf 1712327) (lf 1103503965503078436) (lf 1712327) (lf 1712327)) (lf 811059) (lf 810731501850624024)) (node (node (lf 11879637157) (lf 963882478497087564) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192783) (lf 1103503967784779846) (lf 62128917192783) (lf 62128917192783)) (lf 3195139) (lf 774704904525938716)))) (node (node (node (node (lf 548899) (lf 819740900799725596) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 963886876543598676) (lf 102815948431523) (lf 102815948431523)) (node (lf 51133264076869) (lf 5903633718300100444168) (lf 51133264076869) (lf 51133264076869)) (lf 3293453)) (node (node (lf 5435957261) (lf 837764096744439852) (lf 5435957261) (lf 5435957261)) (node (lf 134152566751396) (lf 1103463281693196296) (lf 134152566751396) (lf 134152566751396)) (node (lf 12765570287955625001034) (lf 7305793463174249873470) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375445)) (node (node (lf 1677910037) (lf 963869283015376948) (lf 1677910037) (lf 1677910037)) (node (lf 499761) (lf 1130491477735243802) (lf 499761) (lf 499761)) (lf 6913024035) (lf 3359103)) (node (node (lf 2214830105) (lf 1008906378800791606) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 1103490771766001706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 837753100285984792))) (node (node (node (lf 4630814725) (lf 954848888949997596) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 116555749572692) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721043) (lf 7231799293808627335180) (lf 52232775721043) (lf 52232775721043)) (lf 3391773)) (node (node (lf 12013756563) (lf 963864885103083564) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3211615)) (node (node (lf 119307817394327) (lf 98962892423220) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161600707) (lf 1130496975696117792) (lf 14161600707) (lf 14161600707)) (lf 1630363545429098570) (lf 1053944574500093959)) (node (node (lf 3422904355) (lf 918836585410691130) (lf 3422904355) (lf 3422904355)) (node (lf 12249052440094493458444) (lf 1103500667773452336) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16577650871) (lf 963853889852588056))) (node (node (node (lf 9739988966106397196292) (lf 85769960849436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 1053959967663243350) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 7969714098252183502870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375405)) (node (node (lf 99516339658901) (lf 7822239241346715402292) (lf 99516339658901) (lf 99516339658901)) (node (lf 32439015923739) (lf 1103478675124649996) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018385) (lf 3457383)) (node (node (lf 12550627475) (lf 837769593094619190) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 1130525562998865952) (lf 117111747289221) (lf 117111747289221)) (lf 62129856897103) (lf 6862963498122637312024)) (node (node (lf 12148056227) (lf 1053944574500454458) (lf 12148056227) (lf 12148056227)) (node (lf 8707854109071898083468) (lf 1130525565012131902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941725) (lf 83570937593880))) (node (node (node (lf 81000834017446539126980612) (lf 810742498980167724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 123153356210272) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 7969849211738563002400) (lf 15101272279) (lf 15101272279)) (lf 3522875)) (node (node (lf 10256632912558071889926) (lf 8265060178308352278580) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094074909) (lf 1130488178931875862) (lf 4094074909) (lf 4094074909)) (lf 141302345441489) (lf 3375481)) (node (node (lf 990879889489084564) (lf 954863183272247350) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630345) (lf 1130496976098770982) (lf 1630345) (lf 1630345)) (lf 2056437) (lf 8633886957998994522136)) (node (node (lf 1450151) (lf 1053954470105006156) (lf 1450151) (lf 1450151)) (node (lf 15101206733) (lf 1103496271471706186) (lf 15101206733) (lf 15101206733)) (lf 3260675) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597573) (lf 7527109337371195686940) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 1053958868151517268) (lf 102266125508770) (lf 102266125508770)) (node (lf 102762974726248130400632852) (lf 8191029983444245594120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260687)) (node (node (lf 3288604689) (lf 918828890037256236) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1130491476527284232) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7674737351848366751806) (lf 1810525) (lf 1810525)) (lf 3490133)) (node (node (lf 1677910025) (lf 963869284357554228) (lf 1677910025) (lf 1677910025)) (node (lf 1441185969645944864) (lf 1103478676064174106) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 55531981545509) (lf 3473791)) (node (node (lf 6509830161) (lf 1008906380142968886) (lf 6509830161) (lf 6509830161)) (node (lf 129206375243971) (lf 1103503965905731626) (lf 129206375243971) (lf 129206375243971)) (lf 2007221) (lf 918817893578801176))) (node (node (node (lf 11074117765) (lf 954848890426392604) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 116556286525524) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 6493974566855176880140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178785)) (node (node (lf 29139004497941) (lf 94564845830188) (lf 29139004497941) (lf 29139004497941)) (node (lf 991287) (lf 1130522262853320712) (lf 991287) (lf 991287)) (lf 14832738461) (lf 3440993)) (node (node (lf 972861642219094152) (lf 1053941275965571124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 1130507970812559392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1126029664987136202) (lf 8053882887)) (node (node (lf 12013838499) (lf 954865381624414266) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323595) (lf 138000521347120) (lf 130306155323595) (lf 130306155323595)) (lf 2056427) (lf 1008889885857890328))) (node (node (node (lf 1122437) (lf 85769960947740) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 123152013983834) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 7969849206241004863510) (lf 48934106603545) (lf 48934106603545)) (lf 3522861)) (node (node (lf 117110136316053) (lf 819754094939258932) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078634) (lf 1130507969470382092) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332287299617) (lf 3457387)) (node (node (lf 18143888236557) (lf 7822338321638029361206) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 1103478676735262756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723713584) (lf 8264916047727113371672)) (node (node (lf 12148056197) (lf 1053944575440011322) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 1103490773510832196) (lf 5302214727) (lf 5302214727)) (lf 7449862207) (lf 83570937692184))) (node (node (node (lf 112711552966797) (lf 819749696221659180) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 128650914381924) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 7674701308757696561188) (lf 123709622493337) (lf 123709622493337)) (lf 3178821)) (node (node (lf 10256777044238822162438) (lf 918833287546896436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228341807) (lf 1130493676490096662) (lf 4228341807) (lf 4228341807)) (lf 8302034753247350751392) (lf 3473785)) (node (node (lf 1319067) (lf 954863184614424630) (lf 1319067) (lf 1319067)) (node (lf 14564237449) (lf 1130511269750145062) (lf 14564237449) (lf 14564237449)) (lf 2056439) (lf 7527091320773662916632)) (node (node (lf 1351817) (lf 112158239916108) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 1130525566220091472) (lf 6107603027) (lf 6107603027)) (lf 3449251) (lf 810733700873879580)))) (node (node (node (node (lf 106663500726404) (lf 8633913981795782049820) (lf 106663500726404) (lf 106663500726404)) (node (lf 128655344099490) (lf 1008922871609426004) (lf 128655344099490) (lf 128655344099490)) (node (lf 121510599237781) (lf 8191075019440519381000) (lf 121510599237781) (lf 121510599237781)) (lf 3277079)) (node (node (lf 1543675923) (lf 954857685714108460) (lf 1543675923) (lf 1543675923)) (node (lf 3691307031) (lf 1130494775062216712) (lf 3691307031) (lf 3691307031)) (node (lf 6241869853) (lf 909831585716060222) (lf 6241869853) (lf 6241869853)) (lf 3178841)) (node (node (lf 2214797333) (lf 1053941275965472820) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 1130512368456482842) (lf 5033746499) (lf 5033746499)) (lf 1603345245796859940) (lf 94564040146951)) (node (node (lf 15100813465) (lf 100063612010550) (lf 15100813465) (lf 15100813465)) (node (lf 15705137346) (lf 138000118693930) (lf 15705137346) (lf 15705137346)) (lf 8121147479) (lf 8265096191712208519192))) (node (node (node (lf 13221798021) (lf 85768618590236) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 117655797973078) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 855760902396821516) (lf 122610110881943) (lf 122610110881943)) (lf 3195173)) (node (node (lf 46732801122309) (lf 1008900882047959084) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120606745) (lf 137997836992520) (lf 8120606745) (lf 8120606745)) (lf 6510338139) (lf 3391845)) (node (node (lf 50029725442067) (lf 1053941276905127988) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042021381) (lf 1130512368859136032) (lf 55531042021381) (lf 55531042021381)) (lf 15906726093) (lf 6715317487938654404632)) (node (node (lf 8338730055520019054755) (lf 963872580879171642) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1130512370872401982) (lf 114912724033677) (lf 114912724033677)) (lf 2105595) (lf 83570937511960))) (node (node (node (lf 352267) (lf 7822230229749414133804) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 128649974808666) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 7674728322658879438870) (lf 66526963769429) (lf 66526963769429)) (lf 3309875)) (node (node (lf 117110136283269) (lf 819754096281436212) (lf 117110136283269) (lf 117110136283269)) (node (lf 499771) (lf 137998105427980) (lf 499771) (lf 499771)) (lf 12986944727638820388896) (lf 3408241)) (node (node (lf 85837127663781805736280084) (lf 918834386253217846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564253893) (lf 1103489671851704356) (lf 14564253893) (lf 14564253893)) (lf 974947) (lf 6862999526919656341528)) (node (node (lf 10847144907794593103878) (lf 954875277900152908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 138001863524420) (lf 7449731143) (lf 7449731143)) (lf 210014103650366) (lf 7527046286976412385308))) (node (node (node (lf 918828892453707908) (lf 819749698234925100) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 128650914431082) (lf 1482805) (lf 1482805)) (node (lf 52233044189267) (lf 7231979452087373643814) (lf 52233044189267) (lf 52233044189267)) (lf 3227975)) (node (node (lf 14429659287) (lf 8265096207105371308084) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1130500273559961622) (lf 516143) (lf 516143)) (lf 9445746396616225063072) (lf 3219847)) (node (node (lf 1269911) (lf 8634040096878999814198) (lf 1269911) (lf 1269911)) (node (lf 1712265) (lf 1130517866820010022) (lf 1712265) (lf 1712265)) (lf 2056403) (lf 8264961083723387158552)) (node (node (lf 32438747504683) (lf 1053954471044661324) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151123) (lf 122053643321438) (lf 5839151123) (lf 5839151123)) (lf 3211529) (lf 8633886960198017777692))))) (node (node (node (node (node (lf 286731) (lf 7822239228152575868956) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 963886875335639124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 1140957193) (lf 837764095402262572) (lf 1140957193) (lf 1140957193)) (node (lf 33538661720085) (lf 138001460928574) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 855775196047982630) (lf 52232909905947) (lf 52232909905947)) (lf 3391821)) (node (node (lf 1253401) (lf 954862085102796852) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 1130522263792844822) (lf 516145) (lf 516145)) (lf 6778806307) (lf 3473789)) (node (node (lf 1827007) (lf 100062403969078) (lf 1827007) (lf 1827007)) (node (lf 58829979623499) (lf 137999850258470) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450) (lf 819738703118647320))) (node (node (node (lf 4630585349) (lf 918820092736274460) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 116555749556308) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277083)) (node (node (lf 12013707411) (lf 963864884297777196) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 1130507969201946632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 972881980499361854) (lf 6241820701) (lf 6241820701)) (lf 3473755)) (node (node (lf 5972959257) (lf 8634085131775761973300) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 1103472079396962336) (lf 14161584323) (lf 14161584323)) (lf 13208400238163494748198) (lf 98964099989511)) (node (node (lf 2885984291) (lf 1053942376416755766) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140421) (lf 1103492971191943216) (lf 51132727140421) (lf 51132727140421)) (lf 7986798679) (lf 954846691940007960))) (node (node (node (lf 581639) (lf 1008892085283848220) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 117654590095446) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 8191210134026410508308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162411)) (node (node (lf 117108525670547) (lf 1053936878858616876) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064422427) (lf 1130491476795719692) (lf 33539064422427) (lf 33539064422427)) (lf 15034212566) (lf 3359079)) (node (node (lf 10404369013426299748362) (lf 837769592289312822) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 117111747289283) (lf 1103500666699710496) (lf 117111747289283) (lf 117111747289283)) (lf 7584211051) (lf 702645112806801432)) (node (node (lf 55528894275589) (lf 1053944574500356154) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707800064226900869260) (lf 1130522266477199422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2105565) (lf 1008889887468552216))) (node (node (node (lf 42334217805837) (lf 810742497772208172) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 128650914381914) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 855768598978215962) (lf 123709622509781) (lf 123709622509781)) (lf 3359035)) (node (node (lf 7822230220957885309060) (lf 7822338320538517733428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499757) (lf 1103478675661520916) (lf 499757) (lf 499757)) (lf 141302345490641) (lf 3391859)) (node (node (lf 86322065875085) (lf 7896161326730020814902) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382921) (lf 1130525563267301412) (lf 14027382921) (lf 14027382921)) (lf 679987) (lf 8264952076524132401176)) (node (node (lf 11208532105) (lf 1008918473160212556) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192781) (lf 1130525565549002822) (lf 62128917192781) (lf 62128917192781)) (lf 3219847) (lf 774704904660156444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740900933943324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 1008922871206723668) (lf 129204227498147) (lf 129204227498147)) (node (lf 51133264076821) (lf 7010438362724686807048) (lf 51133264076821) (lf 51133264076821)) (lf 3162383)) (node (node (lf 2214731785) (lf 918828888023990316) (lf 2214731785) (lf 2214731785)) (node (lf 134152566751380) (lf 1130485978969063432) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765570287955625000986) (lf 7969876249829001691198) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391829)) (node (node (lf 18143619768329) (lf 963869283149594676) (lf 18143619768329) (lf 18143619768329)) (node (lf 499745) (lf 1130493676758532122) (lf 499745) (lf 499745)) (lf 15772442819) (lf 3383707)) (node (node (lf 53328528777241) (lf 1008906378935009334) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 1130512369530224682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958549) (lf 837753100420202520))) (node (node (node (lf 9463472261) (lf 8265096193911231774748) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672508964) (lf 116556286443604) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 52232775721031) (lf 7453160222693544607756) (lf 52232775721031) (lf 52232775721031)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 8634040091381441675308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450613) (lf 1130514566271811592) (lf 450613) (lf 450613)) (lf 15101304989) (lf 3277151)) (node (node (lf 720660063086346376) (lf 1053941275965554740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 1103478676466827296) (lf 15235342531) (lf 15235342531)) (lf 1630363545429098538) (lf 116556286296071)) (node (node (lf 6644129827) (lf 8633995063081749282874) (lf 6644129827) (lf 6644129827)) (node (lf 12249052438445024641036) (lf 1103503966308384816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16577642678) (lf 963853889986805784))) (node (node (node (lf 1188959098322862084) (lf 1053928081826037788) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243499) (lf 117655798071382) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 8191075027137100775446) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 117108525703317) (lf 7896026217641687826484) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455804051498) (lf 1130500272888872972) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53332690018337) (lf 3359083)) (node (node (lf 102265051635858) (lf 8633913996089433210934) (lf 102265051635858) (lf 102265051635858)) (node (lf 954875284410613892) (lf 137999447605280) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449960551) (lf 7822194189957278826520)) (node (node (lf 99517413499043) (lf 102262098411578) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436465227) (lf 104461457276990) (lf 5436465227) (lf 5436465227)) (lf 1153058959936815324) (lf 1053925882802782232))) (node (node (node (lf 95118293049477) (lf 6863008545114027376684) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 1053965466160939104) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 8191210140623480274976) (lf 123709622509721) (lf 123709622509721)) (lf 3408193)) (node (node (lf 10256777027746147745798) (lf 918833286741590068) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094009373) (lf 1103469879702585366) (lf 4094009373) (lf 4094009373)) (lf 123709622460577) (lf 3408249)) (node (node (lf 990879889489084556) (lf 954863183406465078) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712325) (lf 1103478676869480486) (lf 1712325) (lf 1712325)) (lf 2007267) (lf 810731503327019032)) (node (node (lf 1368201) (lf 112157702963276) (lf 1368201) (lf 1368201)) (node (lf 15034097868) (lf 1130525565817438282) (lf 15034097868) (lf 15034097868)) (lf 3285391) (lf 6862999529118679597084)))) (node (node (node (node (lf 1335443) (lf 7822257242551085383708) (lf 1335443) (lf 1335443)) (node (lf 128654404575394) (lf 116555749474388) (lf 128654404575394) (lf 128654404575394)) (node (lf 102762974726246480931749908) (lf 7010456377123196321800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293455)) (node (node (lf 5436088337) (lf 7896161321232462676012) (lf 5436088337) (lf 5436088337)) (node (lf 3691405351) (lf 1103472077786349576) (lf 3691405351) (lf 3691405351)) (node (lf 6510321755) (lf 7969885257028256448574) (lf 6510321755) (lf 6510321755)) (lf 3359063)) (node (node (lf 48929945346057) (lf 1008905279020679220) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 1130500273828397082) (lf 1597507) (lf 1597507)) (lf 1603345245797105732) (lf 3506559)) (node (node (lf 10625756950164750401552) (lf 100062404050998) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13691871426) (lf 1130525563669954602) (lf 13691871426) (lf 13691871426)) (lf 2023543) (lf 918817894920978456))) (node (node (node (lf 13221601413) (lf 954848890963263516) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 117654455795798) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 7010483400919983849484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244321)) (node (node (lf 46731190542357) (lf 1053936877918961708) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120623129) (lf 1103503963624030216) (lf 8120623129) (lf 8120623129)) (lf 1008927826794610844) (lf 3490145)) (node (node (lf 972865490711134344) (lf 98963563528244) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 1103489671583268896) (lf 1613893) (lf 1613893)) (lf 1126029664987136170) (lf 8053882891)) (node (node (lf 15235063971) (lf 8265096210403906191418) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 1103489673596534846) (lf 114912724082829) (lf 114912724082829)) (lf 2056379) (lf 83569595334680))) (node (node (node (lf 1253513) (lf 6715425585324827770924) (lf 1253513) (lf 1253513)) (node (lf 7449600047) (lf 123152148201562) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 8191210135125922136086) (lf 66526963769431) (lf 66526963769431)) (lf 3178801)) (node (node (lf 99516339626117) (lf 819754095073476660) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 1130512367516958732) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 12986944728738600517712) (lf 3539307)) (node (node (lf 51129505521691) (lf 7896125297933001785398) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217821735768159698950) (lf 1130500274499485732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1657386792661942320) (lf 774702705502683160)) (node (node (lf 810742502000967812) (lf 102262635364410) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989323) (lf 1103500669115629636) (lf 6375989323) (lf 6375989323)) (lf 210014640652382) (lf 6641602571436743295004))) (node (node (node (lf 94568470126724) (lf 8264961094718503436332) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 8053981284) (lf 12282388627) (lf 12282388627)) (node (lf 14564368537) (lf 7969849213937586257956) (lf 14564368537) (lf 14564368537)) (lf 3195205)) (node (node (lf 100615582834835) (lf 918833288083767348) (lf 100615582834835) (lf 100615582834835)) (node (lf 516155) (lf 1130494776001740822) (lf 516155) (lf 516155)) (lf 9445746397716005191840) (lf 3506553)) (node (node (lf 1319063) (lf 8265105215404137693238) (lf 1319063) (lf 1319063)) (node (lf 1613961) (lf 1103490771497566246) (lf 1613961) (lf 1613961)) (lf 2023651) (lf 7822239225953552613400)) (node (node (lf 1450121) (lf 1053954470105104460) (lf 1450121) (lf 1450121)) (node (lf 5704933443) (lf 138002668830800) (lf 5704933443) (lf 5704933443)) (lf 3482023) (lf 8264952078723155656732)))) (node (node (node (node (lf 1089541) (lf 837755300651417628) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1008922872280514644) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 7969849198544423469064) (lf 121510330671253) (lf 121510330671253)) (lf 3293463)) (node (node (lf 1812127763) (lf 954857685848326188) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1130496974085505032) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 7969930293024530235454) (lf 6510321749) (lf 6510321749)) (lf 3277145)) (node (node (lf 1677893641) (lf 98963563429940) (lf 1677893641) (lf 1677893641)) (node (lf 5570650179) (lf 1130514567479771162) (lf 5570650179) (lf 5570650179)) (lf 61029808136231) (lf 819754091852234763)) (node (node (lf 123705863938201) (lf 1053942375477198902) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679437) (lf 1103486374122078256) (lf 1679437) (lf 1679437)) (lf 8121147447) (lf 954846690597830680))) (node (node (node (lf 7231862348606289805445) (lf 85768752807964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693907596) (lf 1008923970986836054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (lf 3162407)) (node (node (lf 86321931657363) (lf 1008900882584829996) (lf 86321931657363) (lf 86321931657363)) (node (lf 991257) (lf 1130485979237498892) (lf 991257) (lf 991257)) (lf 6510338135) (lf 3424613)) (node (node (lf 50031738724379) (lf 98964100481076) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 1103492970118201376) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15906726061) (lf 6862891440528599253016)) (node (node (lf 1351717) (lf 8265105217603160948794) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 1103492972131467326) (lf 121510062301325) (lf 121510062301325)) (lf 2056429) (lf 1008889886126374936))) (node (node (node (lf 614411) (lf 7896017206044386557996) (lf 614411) (lf 614411)) (node (lf 1450156) (lf 7517012058) (lf 1450156) (lf 1450156)) (node (lf 53332287332377) (lf 7674755344256643710998) (lf 53332287332377) (lf 53332287332377)) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 7822257255745224917044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124085) (lf 1130485979774369812) (lf 4094124085) (lf 4094124085)) (lf 123710025212113) (lf 3441009)) (node (node (lf 85837127663781805736280076) (lf 918834386387435574) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630405) (lf 1103490771363348516) (lf 1630405) (lf 1630405)) (lf 974931) (lf 7527082313574408159256)) (node (node (lf 10847144912193109417990) (lf 954875278034370636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 1130514570432561222) (lf 7449862223) (lf 7449862223)) (lf 2105568) (lf 7822194192156302082076))) (node (node (node (lf 139271) (lf 7527109346167288709164) (lf 139271) (lf 139271)) (node (lf 3557187621) (lf 137998105485324) (lf 3557187621) (lf 3557187621)) (node (lf 52233044189259) (lf 7305766428382346068006) (lf 52233044189259) (lf 52233044189259)) (lf 3293511)) (node (node (lf 118209782161559) (lf 954862083760619572) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 1130507970141470742) (lf 4228341815) (lf 4228341815)) (lf 1859683) (lf 3375485)) (node (node (lf 1564827) (lf 963870383332311094) (lf 1564827) (lf 1564827)) (node (lf 1777801) (lf 1103500667102363686) (lf 1777801) (lf 1777801)) (lf 2056371) (lf 819738701776470040)) (node (node (lf 58827026571307) (lf 112158240014412) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 134705073471582) (lf 14430150867) (lf 14430150867)) (lf 3227913) (lf 810733702350274588))))))
set_option maxRecDepth 524288 in
private def p26595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349e693804e9a971bac33e4d498c8a1ac433f4d45808a011c5bc4d2f8346087268dc5b51a5d2f7603f85b71a350d5e18e843306ad0a8628f835480ff07f45ee807f02f216dc18182950542061c0bf8d451a962b3a6a2c25100ba35246a283df062607bc6a64d3b99ba2f9a5eec07f17ba34c40fe8acb02f234ea6a9c61b01d934ee5c4808b00b2092c2db8b2d06060a840c3817f15f22e5c69d8b1299b7027c66d4d4f809600040764d4b84a201742db8b3106060224150818702fe2bf45d88b171a7704441ef81551a7501fe03f862103fa16dc0c3818302fe05e4181829503ce352c578831315f9352e6a583df15ea010c6a78b31162e2e245518111013e09440478cda9aa3351c0424d4f95ea092c1898d4d80862c3454a809f0122045466dccdb0109352e5d88d4986262d326a3c61b0dd6184a6a2c31315e1336e30a8cdb01d935062198a3a8cb317cc32c4d27800a0d5257ac05b00ba2c4a571c6fb0c3101fe2df8621047a07f40c3818302fe05e4693805d04a201fc5ab8af5161e2ca45b3809507be2b8c0888d3a95c705440a9807700662b8a03fc1fd0c42349c128805d02f2060c0c3807f16622bf45d883df1a7e07bc5514d3b808634ea69fc043004a023c08785ef809617ae04285e78bde17ea03fc1fd0c42349c0d3817902fe060c0c385bf047a088403f85b706060a542f5407f8b6a01fc04a80990bce2d146978b408bd7094402e85b506262c345788b4d013e010c1ef85e7010a2d043098cdd0bd62cf430d843301e9349e0bc817f0306061c2db8b8916262be45cb8b2d0496016c04f804307be025404286130bd6186c69383028bcf094402e85b507b214ac45b82070c92179c3088085012a2c342448b4c8c4316dc2da8d4283fb16fc2db85b503fa188469f8d41047a350e0dc821c9a8316dc1818d3f02f22d3c3108b6b052a0a8458580430222350407686190bc617ec0f58abd004a023c0254d41813e05fc5924d3f8b6e060c68d4d27852a0444076462182f2188238ec71d0c7d18865a7862103fa08ec6934d398df618fa310cadd03fa2f740bc8b4f011201642df8621173a09040c3818302fe30045858b2502aa34e40878d3e9a73010c6918d39010a09340f28b869a7f07c455e4d3d8dfa188a310cadd03fa2f740bc8b4f0112016410f85b70b6a08d410e8b6b003600a40bf8b2502aa01a430285e30c42061c0c1839d18022c2c5f8809f0912050a5eec5bf0b6e16d411f82430d0b06cc10e41fd82f207f233cc6fb0cf1189e1e88047010a183c30985e30bd61a2c33e83eb09760d4a1c6c6fd0c21080e1be8abc83fb080c6988b9d00ba2d3c0c3818302fe30045858b251a460444575809f03fa0224047809715ba2af45fb802f00f60e7c1db83bd17e22f74244831b02860e3431386d90d0907f604f804300ba16dc2da8d39010a07f40ff8141138e188425e85e30c6a065a69cc09f008634e269dc09f010a34e630786110c26178c2f385eb0c6a188c30d8197028612ec0774d378c3a34d636c86429a5b03b402588a78c321c7637d85fa840734b438e8d31173a16d42be8575030e060c0bf817918022c2c592809f04062fc466e8beb089a10cc4534d1b9a360c0a699c70f0dc934c62db85b5043134be1db83989a5b17042de85b50afa15d40c3818302fe05e46008b25169e130425e848915d62fc466e8399089a1f84454816f076e13e2695c7110da31c0c3684d298c8a02142f986169a4f0c4c5da48838356076a2f7c6fb0c1d080e5928b4f15d6348c02d85c10b6e16d424488b71106080c3f1814302de05b43118627006601ec2f385ef073e1844342838d010a0c6c04b8bdd077a2fda575c15102a605545758add1a4b00cc03b4d238b6a0f6c1eb8d2197d633745f84d1f8e2a1b862aa85f78bee1b8268ec5990bb232e665c85b29a3715fc2ba82a89a33164c1a484b10841345e07f82a89a2704fc0ae4d118b32176a35ac0cd0d2f165468845f58d6a17d468945f98d2e17e437685b29a2b0afc3ab4d138de216ca688c26b051d34262dd84db1a121c02687c70d0bf21bfe37f85ba8d231a442fa87058e0a16ea686c2bb10c9342e2d285da9a131c0c3594d078b260ffc23584b3019e108a682c59304da035414746e98dd215a2317c62f1a071bcc34846a18d421c3c315466b8d521ae43354d018d1a33fe38786a099fb1a8438786ec99f71a3467cc70f0d2d33de2db82d705b209e410b465f8de6197a67ac0170032144a679c5ab08b233c6075843699df0cfc00786750df61782676c5d70aa633ae386870f0db533a62d98ce789ae1bc437986b499cb0b6c671c1b3042d338614580a701bd337e195839699bb0cac1ce42db8b6e0b6a66dc6d90c393366136828c99af163428e81b78b761afc3798704836b06d40db858699ab12b41e44cd38aee16042234cd1897a136a355c6fb0d55333e05180e089cf12b41e6444b8df61a2a222c44b0af2111226fc4e709be173a666c4b50b9d332e24d8387199312342dd86a1198f1c3c37f4cc583720852661c6ef0d7b1c0c35e4cc1845e32fe2dd86530dc61c1a65ec49b070e124a65dc497091d32e63768cb78e1e1c32521ccb7143e114c5214cb788ae11745054cb58802100c00e4cb384b61562658cca91932147c6424caf8372078a656c49709760fe42464cab84b608ba2d9c58b0b65) (q (ReplayFast.packedGroup 6 0x93c1228ba081e7054417c817f008207fc30380f3010a093c1288bd281e7046c04a81750082183c30986fb0dd618d430d80ed01e6027455a84bf032d2ad65638d7d15c1181e09d89d302ea023c0498b45158e346c55a8b4083ff054409d89d30082021c6cd81ff0bdd0be60ba818102fe2f341848b4c823702540c0817f02360a6c5e6411b800e05d40bf80410b6a16dc08d8d8d16e62cac6978ae51a9e2db4698821d043e005c00d814f073a05445bd805f05f21bf430380691592367c6b4c30b16e10be630882f90109353e0038ae51a5e02540ba8b2b021e05fc5b98d8d0082017412785ee95cb00840118ac91afa2b9269fc027009934be2da8d68823736ac08d4ab58a562d3a08dc295012a05fc08d829b0c1b16d45e0839d0036078a08dc621012a04ec4e9817f023614ac14d8b8a82370a5408d81e303622daa08dc05f0c4202540ba817f17a62d3c5ce824f1a7d02560be817f15fe05d4041c30915e1001e0ba818102fe05f40208083000e2bc457f8b09011e094c5c480951b4a021430986eb0c8216d42db888303b634bc57c409582fa05fc0038aff02ea2bc41858afc800f05d402480070236023c04a8b308237020c0ba818102fa01042db811b04a6042c55a810f15c22d346be80a5158e053c02c81511a6e1914358860c9a6f16d42db888303b634bc596410b808234dc358864503b600240018d2c800f020c0ba8181008216d42db811b04a6042c0038b4d021e34dc35886451106076c6978b969a6f0104301861f1a9d042e08d8253010605d4020808f010e2b1c6be8d9f15c22cb4085809d110634dc07640078236094c04180411b4e1b6430a864303b6001c0428dab87be348a6d3c11b0106369c31c81750baa2d3a6d3c11b010605f40bf857f0aea07641568ade8237020c0bf8175030201042db8d7f166a2f34047810f009617ec2ff86fb0dd6186431b80ed01e6026c25f811a95bf16dc17b89468c7318e430e80410b6e043c07680f3013612ec08dc14f02a2065a041c08302ea05fc0be8af115fe046c1858b56823705f40c08b09171205fc57f825302ea2bc4047813b13a601042da85b71b4a021430786fb0c0a046c55f80211b4e2ad456f80a5029e05440358069073e087c1cc8d31160636a657c852b1615369e0be811b157e00840c08b09171205fc57f825302ea2bc404780411b4a17ba08dc17d03022c245c4817f15fe094c0ba8af1011e01046d280850c1e1bec2fd8d7d15be008c08d804a9b4b017402c8af91b47367c55f4b898b6a0f5c1ed8b0319ba2c02041c17502fe01042da85b7053e35fc59a808f021e012c2fd85fd0df61bf430786190c0e2e240418247049a2e845c58d311b3e087410f8ad5002e01a40a8814e971305fc0ba8b35021e023c0c08bcd008216d45c48ae9013a03bc2198bbd19ba2f0402f83d701092e260bf8175166a023c0c08bcd008216dc6be80a515aa053c02c8151010a0f5c1e983db1ade2f025abcba1053e2bf21c6c00f010a0e342f246858b6a16dc5ab8685171136866d08b24846b06cc11a4da185962e726cfc5b50b6e08dc10c4d6b9ad62e1a425c84b0109367637e86110109112e04283eb0896183a6c6c08f02ea2caa11ac5b50b6e08d410d4ab582163632089c1131569366e020808700d201346cccd6d0c11365e04f80ec9b2b125c1fc84bb091d364e02e82048c1b185c306808507a60f5c1ed8d6f168119a638186689b1b046c5784d558dd619f41aa4b498afe15d4152464b847635522f8c64b001e1ac42f84b078b761bbc38187008bcf179c026411382262bc40928a8e8227045c0898a94956b2c1c5a4810f1569361638886a38e061a8a378c6f30de1360634d86b90e2d1a3e381868e9ae70b7c13282d093a7274c6b98d851b1a36026c8cb3506262e826c7c21d171536360be857f0aea362e1538d898b6a16dc17b8d889b0b274c58b8d73060e2c626b9c9d302fe35cc58b49d393a605fc4e985b70606274c2bf857503060aa40c38b2303062bb40bc8b0d03ca07ac3108b0f152207f45898af507be094469f49d393a6361417b8b189b0b05f44e982f70afe15d41538aff1b0a07cc2da856d0afe0a3446c82bb134d361614e81ed16e5274e2b6857f0aea16d42db89d31b0a05f4153894f05f62bfc14e82af16e6238c0f2828c93a716dc2da89d303fa152c4e64d8985f6253a6c2cb190afe15d42da85b705f636144a74d839b062c626c3c5a3097e176a6c0cba1062636026c2c1ed0549360e1838b169b0305d459a4d7d8b6e35f26bfc5b70042008c56a8ae91afb02940b3814e9af7099c17f82d08e1b1c3c3868d109af32c4c2958b1e9aef22ec26088b09aeb09141238b6c9ae709645ee4d6987b60f5c6b446478df6191a6b8c5b5172233745c74d6f8b6a0e646b1839f004201aa6b6c6eb0bfd35ae2da83d907ba35a65bd8cdd16f1359e02180851a8e03d2333c70f0ccd359614e899e9ac716d466e839915ae0edc5f04095812a024454a4d61886228ea5eec18317b92f7e5bd851f17bd357e37e86069abb16d45888b1f0a3e337458e4cc78ad216ec66386e49ab7343c2ed4d598b16343c6884d57996e1aea699c5691a661aea6aac03500ed349e0aa808500d6212e30786fb0c0918fe3f387fb038a212a2f9c3d907ba2f7a2f1c63f0c8a178c2f985fb0cfe349a6a6c6130109) (ReplayFast.packedGroup 6 0x2140ab860f0df6181400f81830baa016c2da85b7171608646cf821f02162b52163c0410b6a16dc1c1839d00360c5c10e8b6d054235c20abc3df0226010402d80850c261bac33e86110dfa1a0c311860f0df6181400f8177030616d40ab8cdd07320e741cf8317058e0c941f08d1b05f20f3c1c48ad702aa35ba1e7c05b16ea2b24013815500d50e2602082a085f3010417c42c78b6a007c0c1817707be010402d80850c221bf4311868302ae0e7418b8cdd0c261bac33e82c705f32cac1508b3c858f007c0bb85b503060f7c020805b010a184437e86230d06055c1cc839f0c1e1bec34585d5178613441f5415780b60f7c2da85b700a617545438bc1091214ac4e38393058e0b342e8815680a716d42db80531669093629589c68227007c0bb81830106001c2da85b7011e02440438093161a2cd45a68b4f16622b1c5a28d9f1a362cb4029cb41059614ac24489c6803f020c00f8007008216d42db8aed15ee2c2402d80531712044c57c821d00362c2c12a824d032e02440438da315f909362ba857d0a3e2c041ad81df86d2111a0cbcd2903b9044e00f8b0b003e2bdc126808316122e240038aed00b62a0402085b50b6e044c58184890a56271c2e885d5058e0b3457f817915e2023c04286110dfa188c341839302af002c18f8321198e055c0a1411380a601042da8cdd073a2c0418b851f06aa19fc358864503b9025618b8d548107007c0c2818715fe05ec04140538b6a16dc0d181ab043a2be200fc01f000e025407a8053163205e458640f582f6061c59a405381d2007c04a810f00a615fc2ba8113055a2cd414e80f4822f1c0c373856881eb182c04f805b008216d40cb81db0c8a1ac430b861f1b2e03d408b8433178e2ef466e8bc107ae12240428093097e2f0c2778982832f09545e9411380a6007c2db817906060a540898255169d044e020809f032e2d041eb805b01d2012469b86450d62185c30f80851b2e03d4049811308662d141b18b3c832f16d42db8cdd073a2cf400d8433043a03d4596861d049a34d4441410f979a05e45a6409580a6007c07480070afe15d4178829f055a2b7c6c4809501e6043c14f82530082065c358864503be153c60041978082187c08a8d96821f0a7c12980e9008201240bd810f02260be46cb410f82f6027c02d8041021e2cf40cb8b4509c2131c21580f505f3187436c86431a6d065e0bd804101260f4404286130dd6190469b410f82f6016c02085b519ba10ec5a084c707120e1c26484e1168a024c22540f3964605ec5864095853e2b7c17b84b901d215d42db857d097a13044a4894508da111a029c01f01d2001c2bf85750b6a16dc2be8b11165605e40bd82ad16e62e0c026848916f633741ce8b79089a006c219821d16da0b2c17d8944809b0bec56f404b8082012a00fc10f011e03a400380410b6e025414a830301e60a7c58c805b05f2182c0cb8bc3009a007c0108025004e2b545ad8bb900f2192c1dc8b571782091c1e785eb00a501360038b19013e016c0c580e90312043c04780410b8216f42da804d0bf61bec2f08619001e03bc18b842b073a131c5e084fd06360c745dc835d1779065e0038b19013e016c0c580e90312043c04780410b6a179c02685fb0df6178430c800f01de0c5c215839d098e2f0426481968bcf007c010802715aa179c5dc4197800e2c6402d808f008201342fd85ff0df61bac2f08637001e065c18d86071771182e2da85b7034606ac6c7460782a605545748ad50066179e1de807885f3043c04781510bce065c31b86eb0bfe0be22f3c18b000e16dc14a8303053e2c6404f80e90312043c02084c9098e10ac07786190df617ec17cc10f011e046e020805281e716dc04a829506060a6c5b94095821e023c0038041012a03cc588805b1b2e186430e86fb0db217ec30a8d6b010a046c5a9804b804a012a08dc08f0082012c00f80211592192c03b8b71047235d2085c02105f103ce079810f011e001c0858255164903ce2f380f3021e023c0208d970c321bec2fd811b159e008402545e7821e023c123810a823701040878d970c321bec2fd808f0236042c0258255004a0bd217cc15500d10bd65ce823516d5046e087808f049a042a04ac0950b82062c003816f01e7010408780f31b2e186437d85fb021e023c020810b0096091c1268255004a1a146cf8b9c81e7043c04780070216091c1268b171b3e2c4a04dc041009902562e0818b000e05bc0a8810f011e03a402085b51622016c04f8d970c32187430d86fb0db21bac2fd86150c4a05040a1809516f60e641dc8d3f16e9025602d857f0aea12245c18187055a2dcc6c482f507120212003c57f0aea16d42db817d02fe06040ba8007012a046c04d82ad1b1a2dcc5c18b2b15ca353c5b68d31043a087c00b801b029e0e740a88b7b00be0c2c56f8b710c72367c36c8ac90c1601a204dc09502ea06040be862105f203cc6d5809a81e717042ba85bd0b6a15f402e805900be2cb45658b911ae2337468d8433089a13e45c984d10e65026e310811b012a05d40bf804101362e2c596808f021e179c042861301e61bac0008d528bcf188412b8b9c81e702540ba8621165a043c04780410bcd026e04a81150c0e046c04a817f0082026c0008d7f01da093c6a8409b8c0e046c04a80410b6e03cc0a7809b1a59181e043860683ff))) (q (q (ReplayFast.packedGroup 6 0x1224166829f17050e2e17d880280a716d42db829f16022c2c6d4805286430e1c4a083770785051e00085b50b6e2a74547814715790b26165857f0aea0ab4026848907163002162cb9d150a16d42db8b8f064225344c3899f05920b1424584830ba614a46634391980217042de839081030b2c1eb852b0baa02021ebc5c10b7a3004244837d072313e41c88bf6879f0a645c343939b3a00221c8c5b7059617544e184d1169d0e2e2958080871307dc5534007852a0134003848905322e0a1c2c0410bdd0c865ce851f16d9093633c85fa84172dcc00f85b5177a147c53142098b6a16dc5f38b9718023374165824d17dd07fe5b68d9f159107f656a8d9f171507960428d4701dd0016042860f0c261bec37585fb0cfa0d4c002804e835f11b427e41ad8b8216fc03083a3079216d42db89af0a9e26b20a3c29f021f14ac4a7400b973a367c56e40098c46192434182cb049e016c2458483001614ac1c7820b04120e7c00481a7035e06b410f85d3028205441778067198e29fc541810b806a01f2040cb83180216d42db8be700a7147c4e64049860e2ed200fc1fd17a5001e14c8b7a8003001c00f8087012600045608b211a36043a000c01f0126021c2da85b7009205e40bd80531ac60204000810b179a2fbc60082cb0499042e0008081003e021c04980531ac601240bc85b50b6e07944e3810b0baa051a085c0810b6e079400f8093009205dc5858bf7021626f421884bf17f613bc4e1410b809205dc00f809300a62fdc5f5817b02150796000801f0126014c04080871ac601240bd817902ee15d42da857d05962bfc5e98bc10a5607942238d61178d07960248179003e024c029800105962f0c1b18bbc80030004024817b02f2188418f410b8aea15f41b184468103007c043809300a6358c024817b02f207fc10282f900a601240bd8001040a18840d5817903fe05dc2bf85750a56362a029c04902f605e40bb801f0126021c00086210aea16d42db857d06a21134029831f02160b2c4e389bd064214ac0f28080864330042198b0a821715f42ba8351089a16d45e68aff17a62f0c56a84331a36051c51d4053809205ec0bc801f0126021c048810b03ca02042448053176107960f285d515b6346c5fa41e595ba346c5fb408185f22fc2029c0010c42007c0438093009205ec029817902160b2c0bb8385013e02040038af5063a1224600852b064207945b3410b979a2f0c56a848902150e161668abf1a362c12029cb9715962e4c2448d1b1721012600f8093010e023c0008621009216d45968ac7168a346c5a08b4f0a560e2459e805305e2060c03f8af1091204543dc8363026d014e00f808f010e2b1c0498b451a362d040008621165a2d3c29585b50b6e2cd402982cb0636271c59c8385077a26ba1c4c01f011e021c5638093168a346c5a080010c422cb45a7852b0aea16d42be8351063a014c1788183030e01fc578844d09123502029c01f011e021c5638093168a346c5a080010c422cb45a7852b01222cc4040800715ea2cd402982cb169a0614578809f064207945944321808200940d385f104150c7e04a8b8a85f317545f742cd9612122458142059802122410242c78dd617a2150c04105f108162da8d2083ff16d45de8bcd19ba12245e041ab9ae212245cb41478a562f0200fc00103da007a04ac0951739043e0008621000e03d64e98d79164902562ea8b9680ff03d4087401f8002007c04a807f1741002e12782cb001600340a3838b0415025600f8bb5012a065e1848b30812b05ec2ea8bb0803f01040038001062601fc3108095060e188457a80f5166a2c645438bd317162f340bb801f15fe021404f86110dfa188c34181970a5612241c9831f02860e440a3832105d212a42e882cd198d065e00f85b51782183466e8295177a10cc6b341578be62fac1ea8bf0828b2f340c28afe8227183c042410b9a362f0204ac1ff04922e2a00fc5b507ae0f6c5e08cdd1779000600f81830002020e041825504ae2dca041cb8704a62f4a000c113003e05dc0c18083000e01042da85b7012a2e1c5928b4f17a63004691805b010a183c37d85fb00022e7410e81b316d6048c0254001800e2c9402d80411a46021430886fd0c92188c2da82cb0356081410f8aeb02820514005800109122fc466e839917d60e7c6938add1a36189c5fb40958226007c0c18083000e16d404a8b83179a2c8c0858b970596055c1ec83dd1a762fba0abc10b172e06ac0038b2300b601042da80850c22184c37e86eb0c9219f4105852b17de33741ce8be7062e0a82085c0071646016c02085b50b6e087400d81b3073a2d9c5f7802507b20be204ac113003e05dc0c1804107be02540ab810b00b6021430986eb0cfa0b1c0cb8b2b1ad22dca0cbc197030605dc2da85b703460694305821d0d0a0c2c596419787be010402d80850c261bac320860f0df6195c0c18177032e076c14a83cf07122d04244804c879f16d42db8b8b1742086410f854b04b90e26185804d09122ea2085c01f030605dc003810a82af007c0c18177012a001c0ab810b96322c341858b16812b0f7c0898007008216d408589d307122bd45898d79010a14ac66e839d0c26357404a8b1c8713001c0208d9f1582016401082f9810a183c37d85fb009d042e00f81770306042c2ea8b3482170f7c089804100b6) (ReplayFast.packedGroup 6 0x6d40eb453787d60b2229ac53d0b9d02ae00b80ab028a075a194c53f047d0c9e19483270b0d14a604d88a701d90aae163839309ad0a8e151857b055514766a483548a37011c2f1451980b2366a027c041009d014602080508a2f163428d414180b605020edc04503b501b602c806c840f0174103414380b6050a1aac04706a90e3e02f838e86a7011c1a941dd808a0772077c04301dd03c602180f080d7016403542898b220a2220cc58f0831105e2c78416882b163c20a44138b1e104a270c2e71955122e2c6851c8913163428b44838b1a1462225c6f30dd110ee37986ca88631bcc34c44298de61afa162c7030589109e3818686884b1c0c32744238e0618b2089c6fb02250a3637d828c88431bec34043eb8ce619c21ecc6730cd90f5e339866287a719cc32a43cf8ce618ca1c9c6b90d6d0e4635c86a887131ae434d43718d721a521b3c6b90d110d5e35c863086431b8c36a431f8dc61b3217cc6e30d810a4e387829285eb1c3c36742d98e1e1b1a148c6b1052109a636c826885af1b6435742d58db21a7a147c6fd051d0b3637e867685971bf431e42c98e1616ea163c7090b750b1638085ba853f1c1c2dd42938dca15a2134c65b04d10a4632e8268801f17b4007428f8bca003a146c5e1001d03b604f804301d908d601c8ce08417165414842098b6a14da102c5b705ad080e2c9842283ff16d429c41fd8b2610a20d6c593084906ae2c98420832f164c21341578b6a14ea0a3c5b50a6905162ca828e821f165414940f58b2a0a32079c5b705b102562db82d4810b165466c400180022a52041c001151501a60008a90809b000455340498a1e0072005c6e30ca5001e0038175001636440058307032d002e0008389000e07dc0008abd030210ea003c0070002002c0f78aa68017001c0f7800b00020c1c551400b83da001e00580071b05002e0038049009a05ec0008aa717422dcc1be8bcd048e011402d8bc30016184c375864102ee2bfc14e860b03b5013602480071b2101260038049060e15fc2ba85b716e20a9414c804c80a7122c2418cc6809b362417b854712a1002e04c83d30109002630a8084800f16d42db800716322c7c588805f008a094c07a8b25046a367c10c83d9161e2b0410f802900120f5c04485d501e500260008a91074a0e8c58d83711641001e0038001154e0db4005400780160004003836d155d001e041800b0b8215fc2ba8007055a00240bd804d046a367c0b7805306ce016c00085b5153a2a3c55e8a9515322a2c022829f07b200a40aa80891022349c1c3880880a716dc2da804d0432087c6cf823500a6002a026c57f0aea001c156800b06da051a004c57f0aea001c156800b06a216d42db8009046a367c10c821f009a014e02d836d07d5002604a82cb079e0022003c00b030a001c026c367089500262da85b7129e251c2958204800f06140bb808300160d442e085bf169200246cf83c902de001c026400980b616d42db80690596014c6008209169a2fd41ec852b0012025c37e86110e5a0212029c4890baa0e42026c04d00a604fc270407f88f213f2034c5bd0b8213e42db8b93165a06ac5cb84d113060bfc4e140538b6a16dc4a78947070e2502005c05b1a8a055c041800b17822dcc00f8bbd0c160c7428f805315fe027c034852b171607f411a8b5b0052003c2f286fd0c2219ec0428357011201fa034c05315fe15fc2ba82ad16e6007c5de851f0b6a3592029cb73003e2ef428f85c101d205dc0a28b350912082c2958b8b03fa367c0aa816f107d002e2ba857f0b6e014c00585751a8a016c2e0857f0b6a16dc0d682ad021e05ec10182c503f608d46cf8219043a05bc10f81a305920b345bc8af7165607fc5a9831d013e05540148089001e0b1c03442cd80020a7c1be8a8e85930004164837d15390b261be8001155a2a2c54a851f02aa203a162c37d028d080e0008202821f043c00541ad80160614087c37d0895002e2ba857f0b6e002c029cb7b17e22f7c02982ad16060a7c040c2f71299014e0c282f88017020c2ba81571a8a016c2bf85b50b6e020415682c902f6002c0308d9f035a043c02981ff16fa2cac165852b012e0e4c4e34053853e014c1658af8821f16d42db82c50596043a0a3c001153e0b2c0a341ad800217042df85b50b6e2af45c38b0b1b420a7c4a78321128d002e0ab8d450b8216fc1e4816f00160b345be8ac916560e8c0d6815505fe2012166c5bf0b820f242f385d30a51002e2db8b8716162fdc56e800b053e0e8c1658940859315fc2ba8081055a35142e085bf0b6a16dc164831f1b3e086410e83c9059a087c0d1843105361742040c08302ae351402d857f0aea05dc0c2844b01020c7c11a82a5009a12245b38bf5169a367c2f58ada8017016c5fb800b05ea2d3c2f5c3a3011a00a469343eb80022af41ec8a9d008a0faa2f4c3f91995179e14f8b05157e0bfc0d645d19b3e07ec2da85290ba607fc2e88b7c8a5316d429489868ba716d428f8be115ae17461d1854f12c114a64cf838712bd10c602d8b0b17ee002c17a8beb013e10c2270c5b705ee200a225c001157a10ee2ea8ab888630c7401483a3011a01b400782c7858e1822166c5bf0b820f242db82cd160a2afc1d189ab05fe25621f5c001153a2ac454c8a8b04a600a41d1808d07af212c03643cf87ae08242ea83ce87af)) (q (ReplayFast.packedGroup 6 0x151c68e4b8b85762e26157899c970f0abc4d347ff85d21ffa5c1c2bb14ed2df62c5858f120d2dee2a5870096f30aec5374b4d88ae2d325bac19109d119b6336848296e704cc1ba812e96e30ba43fe4b6d856a1fb239dc1930e752dae621830718892d9e05280e496b70ad446c4b5791b60ad449f479988ae1e625a9c771056a1d6a5a7c5030c792d362a584bf16192d2622e845112292d1616286368fdf0ba416e87ee9683185c2984a91894e2a4229dc1d50a7502ae05180aa95ff168457f470b808a1c2a59ec46b0e1d2c3e1718b0e960b14fc582406d805201b24a6c49912992a8e2a38aa29563164c5584709804a1c224a3c3f3128d124624b84908bc302342f04b39892e3342319c4ab0c650d5625a83548d2b127c34a4b358b6e053c00c85b5073a05fc0034b3184da02521dfc033077d2cb601a81d68007147c0014b2b997e08c2594c27305492c9623481aa9647151c2aa4b2188e2111258fc5850551077613682048007000c0ee4b1d8072039234fc2dd0d3d1d7615f82bb0eb92c6e19d86f296330bb4177886c962f12ac1014b138f3612743a049f78d32120c28189f68bd313042f44b11945e0cec4fd451980421462129ca8f0aa9076e0d2825303b52c3e24e8d12961b166465c85d69617127c584c45d0c1d06e60dc8216960f14f42878395028d2c16108823c8d17140434c854b0d152c0e22a845908b62882565c51f15952c0625a81728dab12c40cb44ed89320fd420944e98daa1372116c4e909da173a036c22d00d92bfe2a585208e1f16b438743a598520e9460349498932252257ec2930dd92be62c0857708912bde2ca8ccc95eb14042444af18b32175a1aac54100ea0f32006c2f71a21000e006800306a92bb60588aeb831604ba574c02701360d0416685fc95cb125c6ad4ae18bf619e41a94adf87e6104a56ec5a10d512b6e08c8c0c95af04446044ad5981a0434605451b8246047c08a8c3e83bb146c0ee4acf84e60812565c25503b92b263a382bb0e752b061928396957f1014199c3330b0d2af615f878495730a7c190852c8d4f0c843534a9180ce0bbc5484ab58b3616ca558c3ff0b5a161a557c50309112ab625784f8954712f455185630abe2a9e2968d2b0bad2a8e25e86bf1531102e2b1840b0a2d1a0624f8680953f16b42214a9d8a8e19c628186710a592a6624b84bd09192a562a285090a592a460b0862f082d2a3e21486de9517127c2c7826705fe056a543c33b19ad2a16280858d198d2a0e5418c31074230b2541c3a3074a3172155c3e705552a0636a84d894ff0fb427e4a3b996e17624e9c3710825273625a83c8938f11dc10149c380ae04da330c2f90cc126f60588170935f12ac2338638935b140c2414987870e12324a6c45f12930fd420a4947894e16ac0758455016e10dc67d8414928b140c10083870a65229e14f85f70aa5220e370829e90970a7c17c8488907f0c84297480f8c2e14ba167cd0f0bb1056e17082ce82a7056c0a98c4502b230da0adc15b18c51cce25e848e8e5b112c389461d8c3a1c1238ec6910825183e2c5860e82b731040ad8c3282a7054c0aa8c2a8e1f03fc1ff81ab06be1122386c54f058a1c4438042cf84021bfc33382ce8377161c0dd82da83cb027c0f2470b84a63532384c1a503911c1e068810e8e0708dc03d47018b42176237ec70d0dd91bee1ac801c8bff12bc23383ff0bfd1bce28185168dd71554374c5f70de91b9e68186d28dcb140428489988dc7361424746d98442364a36bc021074601aa0a0c09f02811b561c982c68d9f14f410446cd851e17f20f2c04303c91b2e01e801c840f09140d38221040d1b1e29786c185e207ec04a46bf87221c5c35383210a8e14b435cc55d0bad1ade100854719111ac625a807502e51abe65b85d68d53152c676469f85d2205a34dc29b18a11a6628084828d2b0fcc22884148d17148c344c2d90d751a1e28082928d030fcc340468589b21a0e1c987168d0311446c384151a061c4a33fc2fb1a1519f606681448cef12ac0d546738a8e1762338c4890cdb10a43694663853e17dc2ac465d8dae0f4c270465b897a195e24b84d88cab1a3c35e84890ac6104a329c26d0289193e2d6844c8c9309ac31846458b5a0a9a321c3ff0359190602b81388c7b0a7c19085328c730ffc10146378dde186a31ac6ef0b6518ce23981aa8c6316b407f82a68c5b084416d45318a8e14c2315c41506e21bdc2d9462785e20812312c5ad01fe11c422346238b5a03fc23584468c430f3c1644491897a124230fc6a50c3b340c20a461b8b3216ca30cc0d9032d185e17a86fe8c2b117420a841301620cdc0b983cd03160f8426e44938932124a309c6670c55184610882088c1f2c1c2d9460d84220252305c2e5058d182606d810e8c0f1bc436943ad87ce0eb20afc19102bd181628185328bff036c101449387ea124a2f9cd5f0cf50d561aa85f1849a013a2f7c4af02e517b601780788bd715041e544fb88f213d627d85c709e900ae046802b075201b2024c51100910cb6197832d0b0d179e22586a5091917960d2804b0e3a076a2f1c26b01e9178601083a90136174e6cc806a8ba314f40ff45bf86fe04ca2dec0870042026a2ddc4b10b9d039e07080e7014e03d22bac46907fe34622b4c31906a503b614e80ec877f05ac1df80788a7703140e6801c8a73) (ReplayFast.packedGroup 6 0x9cc2d682db0372345a146c28d0cea0d0231ec1fb1b1d0ebe386854f0a121b1a1d5c9e713b1089e1c383ab075e1334113863d091939161fa8cba93b70fd465e49d993b6128424b89d893b7276c24d8a0e9c87157c38e473387ea1cca720c2e505ce21b257ec58b0b36142457e8ab49c7f167c2cd896e9c7b16942ec4e3b893e126452c4b539c162d4a71cc3f30e392ec624c8bb09c6f383404a4e35892e2862719c16d02fa04ca718c4bd123938be48b890b11da249c4958dcf07f213042c58cca9c5b0b9c42d486185ce2182715c2e710bd38a6259844f03fa033c70b892b122a11643b84e278a1215142974e258b3e16744674e238ee20acc46e4e2184da387e06d8144921312fc25e89089c3b0b9c4344e1b870e2a6270cc2bf0ecd385e709876708b6242a70ac2e710d5384e23184570ec53846250849711d5383e7068204994b1d6422c88b098d7052c6e644d59176365445844cf899e328426a8c6e899f133c2668c6a993f31b464f84d11949383613c827b0039382e15d82af05721e1a704ca7d04b6231a703c4a1092e2562702c39d07950aae25082aa964b0ffc2598b249c070e1c5514cdb87fe2c92021c04319b538063de8d07147937fe284854f0d8e1c026fec55f05e214bc65d8d9783f6365a6fac4b3019e11dc0fe4b41870e126c5a0829f0dfe07ec1908cb71bea02526fdc54b0aa537e615d8d529b8b061c67b4a99892e1bfc67f829f064212f42488a990276158c2af85331ab607ec6e24df7897e115c586495b9306126c4ad4ce187f233826fac2f11b5d2ca61398b289b5f151c296855d0bb126f61788dae84631644382829f0cbe002c144823100c226f2567c2f1159d37ce2a585549be3152c6f7c25b0aa937b624f849714290e6e192839a9bd71bfc357c5a10a9612fc3574de98612356a6f3c4310d490b4e16982a4946f12f451b4de585721ef26f1cde30936125c4f94de394b212844f84de185d61faa6efc2fb13152ca659480949bbb12f433f4ddb94c2125c5354dd9898212f45224dd79bae296424e88489baf125c25188429bab0ad415f875a9ba70afc3b54dd18b162464432892311aa12f42cc82e705f6356a6e7c2e710c5373610b82da9b97246424b89229b93162c5a24dc78ace36fa6e2c2f101e5370e2c180949b7f197c21482891b7e145a0afc06702bd3706157887c9b7f0cdc05881969b7b36f441584a1109136f625484a313e536ee6dd88ed09521fda6ddc4a109461fc26dcc8ef09521fe2313cd110276189a6dbc2bb120536d6509849b13bd35962a78d651a561c02417c969092e25aa416c82d092e1274417482d941e128c4164ce799ce186a6d9cd651a56368a4e9c9d30d8536c61fa83f3147936be0c583148faf0ba417387d69077129c41d4dad91a624aa4f4c499094a27a26d5c2eb038a335a6d4c33b0e39369e15d892e9077126424f883a999b16dc6664da5831613d26d1c54f0b42175a6d0c3f50e39367e19d86549b3b0b9c5a24d9b85ce0b1a6ccc499093e245a4f3c499094a127c4f34d97827603ca6c8c45d1319363e13082da9b1b10a434c4d8b83f618126c4c29f0e0a0be432f82890aca120a6a7cd4f0d85360e25f85d68c0f181c2964d7f8576204a6bec3510a4135e622e89248e3b163c38e4d758b5a03fc2234d718a9e24e2594c1b9165135a60c8818d0ecd2d3e1758d6886670cec2c782c70e0a2d3c1b38429075e089c58d433186620cca6b7c29f064235926b5c45308ba28fa6b4c1c51a35359e15a88569acb14242a7852c9097140c4254d6386761222411c429163520864118d63104212844174d63894612a44ed4823894a127c25388229ac300d403c4d5d906e12a44f14d55987e34ee69d8906987f0aec61f46618cc20a2269bc2bb1a6d354e15789949aa31224661861a9a9f0dc420c46378caa18da5adc2bb16b5351e157896497bf0fcc5ef46918d2210626a2c4bf150135062a787009a7f0abc15d89749a770abc4ba4d37855e204a69ac2af131534c617d89689a5f0bec6ac4d2d84e60c0404a4d298b3216845394d27897a356a691c17f012934860df8d1b8a06344e0db84829573140c55c4d018b6e173a67ec191031a1efa67dc37906a93386260848c99bb168c2608d5a99b30ae43e647b9857e1ee22fac5f509b12dc61728b70946f12fc51b4cd18da610a45574cb98b1616344994cab8a9e296a631c2f10bb5317615c87d298a30b9437f4c45880a0072621c41908260a142054c418b4a0bec2ec4c3f856a2332468c2b511a1185625a86ef0dee1a3c1c98614986f0afc3b647ef85ca1fba619c41706e21b0a618c2e90ff52fc61728bf0985b11bc2214c2b8b0215dc2214c298a963472606c2fb11b1302e15789a898131bbc2ae85b291a70ad44694c07856a236a5fdc4bb15012fde1398b8697eb09cc5ad4bf185d22002373c6e708292fbe55f839c8c7b158c31e4beb827608125f3c62102c12f86280884a97bf1a4420b4bd38da22f3636e8552978f16842a585d6946328c42a58a2a9787151c2a78a2c940312f425f8a009783151c2a78936977b0fd454c4b9d87ea2a6422e8b9c9773101c2c34bb586e613ca5d8c3f5092634042094a41898229025cec59917392ea653784bd14cd2e861578980973b33f42d945378a6e0c525cbc54716192e4e17b89ca97230dc437b861a971f)))) (q (q (ReplayFast.packedGroup 6 0x14c68386750463382c7114053942a125c11284b30cea163402982e50e0a1bfc67f84bd1d0e07ec118813b09aa32ec0e283f10ac6371a118c58d058a1c4410282f119ba176c458856104612a6619b81fc80a7125c2c6893d10da245428182e71b360e440298cac8713125c112858d127a21b446e891505ce366c25d83f90712332c67988f71cf21dc250ac2250cea285421589210572380250ac2250cea163449088a1147a12fc15c87bd142a1c441628e791bc528565338da314c91ae66f289208ceb387c11286750d7128262348638855b06e415648a185ce22ea3cdc1cd03aa007233ac45d1cca19d445b82e71cb119d622e86748e67058c0a246b9844a16642c586b9142a22846f684bd05ce356c37f82f105f633fc0ee89710276365450485ad16511ae61128ea70d6a19d4231874f0f360b9c6fe87a48ceb1664737466d85e22ca2112c2251452163c4618a6b093e19b4136893305d60b143888273133a19fc25e8a608cdb08945358a290b1e29d4461849f05ce0d0616286ff0e220bd46ff8a72844b0d0445f8225125607141758a6f1d5e163471d8d1a8a57098c2d2844a86833abc24f8225068221b446388bb05ca19b42a788c486833abc112834104c209cc5c3849f1d12163417386ff19fe1ccc09d83f50a06361466384b5153219b42d2852b046223721a0c58d1d5e127c11282e70e0a340c37f8cff058a1c4435c893d14ce19d415787330fa6269c09d820506820bc46c38a508d731634757849f044a0b9c72d86b91d5e0894173858d093e1bfc67f8d7102761ccc5a789209ae33abc1128d709cb7127c2c68e1b104607144904d8585ce3a241998d469ae3140c2c6849f05ce1bfc17a82db03f614bc1628711040a0bc46ff84b514ca12f46ad8561046235c267bc5ad1a2d1ae65a788f6844b089453788bf04da3abc2c68e3b14b23a646cd84b5072202140df8ce50276124c7348a70844b3abc24f826d044a1ad435c88c70eb2117c0c988bb097a396c26c88950d6612d434786a3129a33dc39946b98d6a127c2c68d8514ce1ae43e94d85893e09b42c682e71b360b1437f83910e220bd46ff8e5f14c908961368eaf044a22ec43e84bd05f619fc6c2871102761a3c672820b016203344a68758844b3abc11289a713160b9c6fe89a89b0b127c25e87331b0a342a695c5471c9a34ac2974eaf944222941738a33143237f451a4ead9d5a248e15d89229d5b09b433e82bf0f7d3aae15a82bb11a93aa615d88fe9a4316346904e819d0213826a9cd531255234615d88d09d2737044364c0b981624fa5c3cb871279351e6a388f69d1334d449044198676208c74484188dcf09b467282db041607ec05886e69cdf2ec474f422584da127c2c6822505ce3a4a111c58d04460b1437f8d1b0dba0bd42aa82211d0508961598e6e8447088c36e86bd0da226b41128e8299a333447414ea7856a0afc33e87769d4b19f474b4ea385ce183a411c58d10453a8615d885c9d3f16cc66189ac9d3329bc52c88bf1d3227ca74ec46108a61eaa74dc5b30dde1af434789ad1d12105274cc2e706653a5e15a82b30f4d379e15f87769477379c24742d794761b6a004c00905ae130a74ac58d1cd22ae2749cbb11a353a162d183f909821b8c2ed4c6b802e31aa6e7c2e51b9d155e28187110e2a1af421286d10bee1bcc119852d1d0a155a690cd2101e933de058813b19ed3a460388b009d1f0b9c3aa46858d0a176a746ce831a561772745c2e710c9014e24b86ff19fe0b1438885a31b0e365402982f1027609841024333870e0cca744c0b1037e082a743c4bd092e025416d82f10276356c2af8cba89d30f9c2744e5b88be1a4a35cc4bd1cb519b625e858f058a19b438886b89cbf397c3994dfd892e163416286ff0e2233fc17a84bd0a06151c2ee8dfd0bad39ee173858d058a1b7412d8b229b2f06fc07a466d897a125c16286ff0e2233fc17a85dd0e6614bc1788d968447140c2aa8223045619b474146e78dce3a0a734c38304b60b9c2c682c907a608cc03084e1053e0be4379852b066e39ec7344e8580c20cdc1c18e7a8463071411847a9897a12fc3d44cf782da05e467b4e838a0614ba740c6c5135906ee2db81bb1b991b161e986c49cff127c24b8a109cfb127c24b88fa9cf70f841e2483f853e140c41f4e79869237d26f3cde7086d39de17388b29ceb124c6c5c6a70a59208e4118704976306fc0424693870e0cec2768bb10d2604ec1908d8b05b538e619d8e389ce70cb41ad4e718b1a346a72cc58f093e0b1c1b8860f0abe3962737c67d0fa539b612d82e711051f0e33e87c29cd710141ac83349a3f152c68f8bc69cd3096c2ab86dd05ce0b1272dc2e708be396a733c4050b0d399625e83f5093e09b422e8e630d4a1c4c3998d1102760bc40ee4e639a06396272fc13b1cbd2a062cc82e71bd22a0272cce590829398612d88829cbf33940424e5d99fe123a72dc1931501396605881449caf1a9468184ec9cab12fc5e34e53942e096c44c4e518a8e31026d7c2f116f51b1e36e86db0da232dc2eb85dd0aba1b1a298c6dd0db61b4465b85310d8236ba727c4a1093e239a726c5470b4a175a725c2c50e22175a724c2b11349391e16287110bb91ba66fd86e915690ebe13983af1235363e1f38cb293cf240c7188e1d08ba27666ac8309150119d605c894c8683) (q (ReplayFast.packedGroup 6 0xe0c35385ad028a03d40b386c70f351a9e09d887d18821c44351848f0e6612e427a41af80a60fb40d785ad0b2a31ac02984af0b6e1a9a363c327078906be2c68053095e0b9c363849907ea366c38e837107220cdc20a80b10416339409d849307060f0c1e285c502ca06ba363c2e71bbe262c53485a5138d189e02983ed143228d445282e71466014c257825b0a8e189c48381c51d2a14c42aa4627914a28cc6358053095e16dc2ca862712ea16b4353c14501ea33943cd8167157e0d0c1e2462785ce169417d89c68aaf0ae448343418aae0d0446686a70c4e1634363869310c2231a363c89513ca0b9c36346a791421a9a1a0c58d141a229417388cd068228624ecc1491b8926f672e86fe9307168c1b385d68aaf16342ab8a33118e29441738a670d8f12641a0465d935a1b1411945578b1a1b1c2ab84990cba23244de8a528cbb12642a3865d0b46260a32ec2231161155e02984af114222ec51e8a6904b6168c2a389d9124207142ab85d905e202540fd865d1d05276651e85a31176228402984af138e0bc43e149c78a8e096c2ec8d970aad1c5e2d185a513011b1e02984af141a229451a85a305ce28642608717037e071407a89068a63151c363847f0a6126f617383409307130437185d702761c4405082da8dc7168c26083f90dc6175a48cc2fb1a1e2dea466c8cd0932126c4f148cd943212944f848659a661a62430ca3313fa0b9c6d446a7947a38e44f84675833e382a336c205137a05b2313c3f507f2283230bc2e71a4105062a2822280a7014c0a08ead14d5135625982028683130433a42d38f7e116c51f42ad8d4e32f20a0c053028229d46d38e2100a6050453a8a2514ba39946d3422588ae185a0a0c22500a60b4c112805309aa050424b86271a0e0afc3db414189aa089402982ad1a0e0d042c5814108c61d5c3db87690aea0bac70d87948683387c156c4d5044a014c1a0866d0b5a162c0a0845d08c6227450888ff0f3e0bac6cd8599097a03fc1c88d5b1d0e0bc415641418b160aec4328141123119b615d8dd0868319b41a086b510c21174231879e90c3162c54082bf097a1eda336c89d1cca22ca26ac22500a613543138e1f0576372a313c0531cfd1356112805309aa0aec31384571219135670f84d48c2f118c3d644d58c2e089402984d50cda0aec313466d8b161ad451b8a811a29189e2c58865121a12fc5404617844a014c7558e1f00a608947558053044a0d0615a834089ab35ac1c4c45714090d064b68e6513090b4e139826d1d55089602988c3044a24cc175859105a609cc4ce85a505f629846ed8d2685a7014c461822512660bac2c88ddb0681089613682d280a7089402982731bf2014c139826d044a36b2148c4991305089614882bb052208945fb8052861f033c4e34291844a014c1368bf512790896187822500a609cc1488d071c16341c139826d1ba90a4626a8053044a09cc1368d6700a609b473e822504e62344148845d119a12f41738d2e861f089415d822500a609cc1368d6707120894029827304da2344187861687130e2426ac2bb04490e26112805304e609b42c684d51cfa24245408d66844b08941c48d0700a609cc7058053044a0e24683827304da388a218c07b02dd0e261c4805304e637041c482e5044a12cc281805304e609842c2858d038a36fc38284971a690e26029827304da0e2449040538862014c5bc86270862014c33688611a0e218e15c87c690c3014c3368a59086209f46e7858d148a0fe46ec8ccb13e60ae473c87c68f87052410247178a8e096c2ab85d68ceb0fe41638cdd07220bc45f5848e8cdb0894313c2bb086319b4029862708620afc3b38d071cf238ba336ce1f0c4f014c313892708620afc3e1462780a6189c43188fd1b3239ec4944629893239ea313c6270862014c2c6862901ea19f40df89ad0d7632dc17a8dff143a12642308e8f1a3518a6313843100a619f450784610f69189e218859901ea06fc74f4567868e065a218c05305a624aa1b3cd81086d0b4e70f82248587159c247422781622a62029c2d300a506ee37786ed0d4632dc313848e814307ec3688e8280a706ec24b80530cea1634050845708c61174161822713ce2444683876c8587217c42e8d070e91089e28180530142118c22781bb092e19d42c682c309660c3c68383ff0356366c1738575066e0d9c1c88705044e1d7a187c50308ae125c2c68e131c5238ac73c83371b361c1447483670722089e21482270a2d0b0e02980a108ba06ec33a82e71bfa2412050c1bb092e014c33a858d014221a47188a80852316340a0c4bd1501028605081bb092e014c33a858d097a2a046b385ad0cda3564688871707260c3c26c40a18376014c33a8861052a140c24b858d121227642cc8e2b07f202841788095040a06e409d8a3b01d20a8a050c3f9092e05441618e851b0e04ec38887131b9a045c21881a3014210dc14886290281276624b89d890c306ec02986751ace185e71284971d45135622b8b4911f10ebe22b845d112d06ee0dd82d38576014a0ddc1bb00a619d42c683af123a21841698e11057e39e43b243af837619d42c6891d10c239f4169c617075d06ee029867511a1014e112805307fe285424b85930cea163426a85ad03762e1c17282c707223a1c0dc82d2970f24f443682e71c3615d447b44d5844a) (ReplayFast.packedGroup 6 0x17ae03a85ea905b20ec41647d785ca1f5a036c08b00d90f1e2c88cb8878b0f1c2e683c483b70a640ed451d8a3e147456541e580b60792603c4d70d06176a5fbc58d05892fd624d870497df06343174bcd83a203d25dec13f129d1e0e15f8782977311d458b4b9785ce096c18a4b8783a20212317c49d07ea02dc20a862f161d13660c884a309b12df602b80ff08e204d237ec6fd0c352de625e8d0a93cf27344f34b4f81ee0aa25a2c0ff1aea16143224b418af215ec05748d39bf2234a118c6a504612c8e0f081bc8cdb16643364b0187ea105a55fc2f70ee5296607e813681c700ec07149c79bb2271c52c4aad880a0cd2553c5ad1ccd2a6672b8bbc845f0804117485985ba2162540c3871ac929fe53f8a210942278a53fc49f094a27ca51fc181030e081251ec2fb05ee21ba51dc2f705a128de192801c81df02740774a25832e28562c28144941f0aa40c182a4940316445be466d8b4619b21e0c57707822be24c1c0e9130527f617b89b083130524180819901f606224f6c2f50a5d279e2d68bb893b3031400e49d184de09c400e49cd84ea2732220c185026d10e622084390b0d273613b801c8bbb175c2ee85a105ee27424e3c4bf14791eae50087aa918f12cc65a801d018e080a45bc5dd0e02299425e8a6c915f01d44e64897855e254a449c0ff054521d6066810e90d72a7c2d68585054921860cf84f48f6b16844d147ab9406130450747a98f521ed426087aa9047208c183831318dd208e645830918d11eee74b89748f730bec17b89528c9f040c32747a3814e02a42c347178b321c5a2f5c4b50bd51d4e17b8b7a8ea312e4279473388b61e92375ca350faa115452946e78e221af455746a78d4e114c23087508d4f225c22d874e8d270aec47c462982fa04c2303c0a1089e014c1f680530d26276427a4341914a22c422a87588143028402984af0c0e0d042c282730c52080c06786a68bd311241e0c18508850d061a082bb0c0d0d063148607068202842c686e7078219d448e88f309362d121e0c50300a612bc1e083ff03560cdc6a843c18dce16342f483c10f8517a648f8e15122617a447a46e780a61b1e257834907da34640fe84010d8e17141ce83c28d8f12bc27e8169073a0f12353c3410d4b0afc5a9453383f614ca303c607029209cc18082048d27066c029460781420d043148053095e1a4c303817d0462033c09946078c0e05b2349c053033e08c233ac2e51c3919b62d08a4e8c53028423980528a670e0c2994617918a071449c4607819e08c2298c19f09f91216281852c8683388405041af9c9224ea0b2c4c1068102860d780a104da09cc0b28b5a88331264252895882cb0594050827304da06bc15d8419090a21aa20cc2bb083211fe24c88d0883339ec6034165835e02841368273187d02860d780a102ca0ccc23f82e70576247c2cc84990c1d05960d780a102ca121420c858d05ce0aec48e8499168912165c78307090105966db8ea102ca39ea23fc2bb10d5106615d886887830bc45c7433385762412050c1af01420ccc1e08499094a27bc447848513d90f061e0841911260cec31b41bb942e126c4f041658c361bd42fb86ef0da2140c5cb85470aaa14b423f8e5281430ccc0b28499014219f40dd452b8f3603d2050c49901420ad44c486b50f7102862a38d1d0c360bc437780a1012906ee15f87ba82cb014c1e08419116e0fd430d8e630dde06ec352868f0caa130420a833702ca22ba20cc58d1b390f0630b82b508321ad41e082bf0ea510661e0887482cb02c4236820b07da059467243c18b320fd474d433386663a944b886b5057e1e8a199c50306660f0444c88a3172e151c30d847f0c0d0f0620c86b50782121612d84818a8e1bac30d441988323a944b9441984b63a944b4853116450cce2c6833311462d141828b8e86670ccc35a8e7b07830afc3d243339cf60cca1a0c3f919e10cce15a8972835f06bc139826d04c216341a08e41119a10641998d3507ea368419d89fd12ca27fc28183c0866723dc49e886d0666248223ec46d14fd10662c688a51466241c4ba8a3514320bac28185a50a8e0f0420c848108fa2a9a20cc5470b1a0b1455c8711090a39321e0c5470b4a14ac66386d30e2614b423f8e4c8683014c139826d0ae6163425785b71c8234ec1a08d3509320fd46d082c7066e0dc41c88415016219d40b68b010276123c24984b907060f042e283ed07850f0625785cf07822ab21a0c93d127e21b43148920835f06bc1a08419118e299c1fa88cd10c110660d788cd0682163420c8693112a0b9c16286ff0e220bd46ff89fa8833163445088bb13e21c144118d03038a10644904341835e22944f18a3305ce28642c68b41146906be0d783408cbb23240e2893e8c4f1af45e641af8b1a014c2578627035e231c53382e709320fd438282c50dfe3684681866f19fe0cdc20a80b108da0fb40b28e090cd905961fa8499095e04ec247849309720e0c27a8165078906be313858d035e390432e88bb09320a7c16283210e2237fc462465d8c4e06bc2c6865d093239ec5a7893e8cbb3904029892114d20abc4c585ad07da096c49081c500a611b435380610cb91a9e4908053095e16dc353819f1bc91a9e27e85c50b862fbc66a41af8a0631ac02984af0b6e16540d788bb119212641fa85470dce04ec23683ed1cea))) (q (q (ReplayFast.packedGroup 6 0x164c3b085e50b9615ac2e4857109f21d9c24f80b9016a03bc1e1835f06e6110a077c5950eca164c3b08383173902e62ca82f90dea2ad43b540b58b2a164c3b0840f09121954604409d813a096401b81210b2a1dbc3b58ab50dea17dc6f9409d857600de2ca811d0ee20a1401b81f7016a02740f98b60816b07cc54b409d809604742ca877105060a142c987a7017a02cc05885cb016a05cc01b809d012e02c42e585950ee202d40b985930f4e02cc05e87190e361f343d981210b86026c2fd8ae301de02e419c833b0d9a1e5c0d186b108fa2cb43e38b6315e6134421e8b64817302c42ca8771016a10fc12c85cb02e601842c987a7016602f438c871b0f9a1b34283811f0eb21ac411d8bed16c611b405c443f84b2172c0b980610f9a164c18b8505023e1d64358823b00de0d3c5ae411f84661b1428b409d84b2018438c871b0f9a164c3d3859516862c9c0f8823b15261d6459680930466068c32886cd0852141419c8516806f012c05885cb0b2a04743b880b502e6164c3d380bd0f6604841188295023e04ac078809b0bf619e4571809d0aa22d1c5a18aef087e2cec1e88353006e0c6459b45518b96170c1898bad17562bec21e84f9175e13443e3412b95260c4c550411f823e0c4c1bf8bac823f0dfc5a3411d8096047c08e8121168e0dfc549404b809604aa05cc7c707ce1e5a05ac0b5017202ec3a3404b9a422d44058804b16fa302a025cd2108e204840258bf3175a15445fc4d2196a2165448a8593141a02e46ef87b3033e291424f82850506292c527869905f238025a9cb53120d2fb62c98595127e372c51a4b51857604ac0588595056a2d4446dc91316fa236a5a8c2bb0256012c090859516a2243402b890f0b36140455a86ef0dea1af418f8699037e07e45bfc1d90a96148a5a8c47117e62eb42a883071a391da634c8523037e07640fc4693857e2fb22f2c595025b0afc15d8768825715ac2b98595046205e40bb82a68097012c095812d050a15ac2b981f303da2bcc1548b5105760a744c0412d8ad615cc2ca8915056a07b415488ce8257012c349810702421654096812b17e62acc0498d21122a0ad40f981ed16c62dfc2f2825517f13486090828503e62d8a349c1210b2a07cc5f6811f0d260a1415f891497db16543b182bb0f65012e2b585730b2a07b40258179054a08c2025c1ed03e607dc09080b1020e11c45f98b7f026a2acc5b18093009617ec69c81db03062f125a9c33b11ed1a4e54b837f16c5103e2ca876906761d7a078c09301222eaa04ec09d01e1048609086930822103c5a980b905762d4c3e685890fa20b945f04b53889e15ac2ca857116a62454499893f127214042d0854b09121aec65b82d9178e38242904b538b2a15ac2b984610ed21dbc3b585b11a422d4a090c6930b2616540908bec9b1b363438241218d26164c09082bb0f4d382e3768cb70dea0c7c2b5857115fe2f1c704c3510972110a5f6c1210ec11a4e22780b100ae1a4c09c424d849a014201bc0370b262cec549802300a217ec33c831d17da2cfc1dc834e9bcb165449980bb10992fb618e8317064a0d4c1e88bec9713078c0fc469381621a4c5be819d0b2616546aa85950822103c5c4845d11a52e262ca831b171216242ca8be103322fc2605c59518151a4e0ce85951bca1a4c208840f08ba2d2452582e51c020be42448501149d38062c4829e8d27164c2ca86929bfb14042448ded8d7632dc5e34de58b2a291415d890a9bbf16546ef46938d262832690c5011a41377e48a8593141a02ec41c4dd98ad615c40bd8177088d375650e84630f4102d62c98595120e1e9c05a88369ba3117423087c09b9f117423087c4971316545c489329b9b11843d64dcb81721f526e3c5a505fe0b8c167483b84b220ea6e2c2011d01370e13080f4845f0b841174dbf8caa18d203ec03300f9279e4f3801c9b6f17340b74dad87fe369e2d680ff089133a62ce84bb19d10d9e2d183670bb5349e2598d26805f00bc03d4da3806a01ea311c3ff0c4536864d784ab08ce00ec0d5498787f2261a297c5470a5d367625981969b37172c0b64d978e8e0ad439e4d85949e1f4422a8a2e80070f740014d81896207f2609c58f094e0b1228ec3dd034a0c6428e4b358222048c0938c1280d32cd40344c9f88e62c5a56bc26705a101ae08e818b0a362b5a014c155005201aa635c29d18d5133e2678c9e9ae3192c11b81bc9acf0cac1ad4d5781460412465c2b50576232a6a8c0ff026d34f606a810e8caf12ec32b4d3b93a2007406081449a6b0fcc2298b91082934ce2c6860f0aba344a3aac0d508ee06b23a7c0db0d2d175e2cd854f0bad1cb639685da8d4f1a9c3aa845d0e9d1ab645288bf08be1d62353c46308c2226a1a0c6a70681050e26181431a7a1ab2697c54b04a61a62693ccb5035534862a584890d7632dc16c8b7b0a46346e17881d90549345618f871499e7101c2244cf196f6355c34c4cc388f2218241dc50305f20c8441d848297a72f4c2964cbd876e0fba335c66b091d20fe2c6883e8637268c1578938801f0c6c016800e99730f6c2b4431d87aa0c741a94c7f87ba069428e430f89660c3a635c29b18fd31a62c18577055130fe130829295971a646618ab48d9b1b34027483b9d0606fc0fd823c8d1718441088dc28c2314fc30841098b421a2a077c10901dd) (ReplayFast.packedGroup 6 0x34866c5867511e624f415f876d1a3e24ec2c584791a4221826c5c67511e624f468f893b0b162dc46cd4d2187c2198a33ac3ed0ce91b8618386e08ceb24f433a8d210ffa330c61b46759b1619d4434893d1276096c2c58d9b910624d26c5c93d0b1624ec6c583550ffa2dc469082c5126a1c44441830716f5362e49783370692240c6c584991239362e49e82bf0eda13ec0cf8b710b162f8449a4d87894a367a6c0c541196621a2581c58f160534062a08d009aa70afc49e4d21893a247268fc49b12392a4619d83f3016e2a4268bc86905c20bbc47180530ff9345612d8d1e9a2302ec253815c96af2d5c15782bb135106be67681af0a8e152c15d8934835f06bc5e0854f05622682676cced14f6153c53e4ced8a8e152c53c411f85de019c254811e997f14045e38d1515fd32ae2a38627155d0b5e16b855298c3152c5474c5b896206aa627c2130379313613282df0511184e09f82e3031a0bcc587861315ad311617884b9168914de29e8ccc806300c429b858b08ba166444e889f188a34bc17282dd037e21740428880988b152c0778882986b033409c4537988a21b426488a508a222c424f858f0d5a00c461a853710f930d64618c35118914de32486b505e21fac0c882e90a6d3116452849f0b1e00c41728883118930962048cc68ed314043b44b2b89722f1a018cc2508ba114445884c90d5a127c2c788c3118a00c42d68c3510f900c6612845d0992231446185010d5a015c22888b1089e311443e80ff026e00c40cc87eb0a4b0ba4609403189921ab402b844f01fe04dc12c86c90a9600c45958448806303fc02b835106b214940ec8cf703f200c44e64c458992117424f86ad0b1e30d617d891919e2390417481bf10ea1faa613c1bf10e913362668bc68ed31c443b48712984b229426486ad075e229415d82b510ba21c460ecb5104d607a407a47698d7a10ec3b44c1b8e220c341624a9f88762bfa334c91111c60bdc6c342d18d262a7c08086fa8587344438886690d460b0c16847db85ce0b743ed46918b1e1a421d1cc2707463092570ca8318b5004e009801701c11b9e3738e4c91b7236c1e88ae0982b17c418e4b2b81fe05e45954c0b81523112604c4ab01aa080c2c2840108061e6c105462185c618845874079806601e2469c8d31aa52fce00d821497db14fc108824097cf0f9c2a94a5d995629725cec9d104151b561a686d48b8f171c1e64b7584d603441054b618abe129c30e4031807200c409a4b5184d633da5a3c2e905ba206a581c4a716052d0e1358bcc960702dc30e4a39919222fc1f3889494072c0c51c846108c6280a59acdd11ba928e65818a391489295e1f684e694732c0c22f8a0c8f3b28e425f8a568f331e643e387a708a21eca3ccc7991d3a1e723ccc45d0f312cb65968c4f022a3072596c12302223052595c5790b0a0a9a561cac317cd2a3e2808553151e122238ccb350e3118e6235863895e70bbc03384a916552bbe2ca85ce95b70d246c04ad5866e0e0c2f54abf88a60fcc19d84a508252ae61738bf6953b14fc10881fe83d707ac25384a3144127b629e854100a5277e71d8e351441270e2e385c500ee0f2a457c541115d103e2a28509081d220e2a588828a930bec55f420784da082a02ec05d0082009402785fb0c06191c32c820704ba1524089425d848a088412e409b811e049404d49b585fa30a2127c05d049e3532365c3270d95236e049804e84ab0264001c25500051f2615f87c8916f0b9447b45f98bf20ae415f88f6902f17642cc88b68ee311842318a1a8ed711c44e1471b85f60bdc4a5408185f6020238cc71918360454626471982522b6a366caa106162a92356c6a70d591b164e686448207040c349c5ad088d194625a83c28bf31e5c15d875e886f17e421b464d962229ca30fc03301c9179601d80e4854b0ba415245519a460b6a28dc19d09e9141e1fa861f091901ae28d806b15a9141625384a913bd13e60c88b0e89d3128427444d387ce1372265c3f308a6105223ec2c706ae057221fc3871b16123221ec58d1571103e117820113da19321e4cc3502b231821afc3f9091d0a962518b748507074443a423b89520b12119c23702fe0b6a0f5c837093e21220d1c4a3093e20c2095c12b093a126440b412b9036129c4da411d879a0f2419b8383153903be26584d319d902e6108809d80f20902025c58b110500de17784a30589008e01182bb009602c401b802301de027405c8d9b023a0a14593830902fe2d6208ec1f3013902e6058811d1bbd02760118285050600dc02581210162172c2c98589017202742388479141a377c5228173093e018452983e713ca1ac4458825b023f32fc11940ef80460abc01b804b016202d44c04023806e012c2ca802301de245208ec56b0ae6345c07f81eb025d02765d68313168d008e01b81070096048405885930b2a027408e88f9121a0ad405c805711b604e409584790046014448585fb121e127c1f286790b36140455a86ef0dea1af432a831f0d320ce40df835303f20764293411d809600dc077c0b1016902e65a18313175502d62388640813b00dc02580b100ae04e423882b50b2a233c2b5857303da0a941788121121e30a44894037806e0afc01b82bb009600dc3498121013a12e405a409d8096027405c803702421bf205cc309060e2cba05ac5c30b2a)) (q (ReplayFast.packedGroup 6 0x325e03a84b502dd2b9625e8ae4991f04fc24e8c8e9077151c41d4c8f8dfe199c6bd4c77895e067c7194c05994e323c6418c770a3a325a4a2c19100ce2b0a156c13f07f20ab44a24a838b0a19da1d4c5cd04850e960248542874712cc6bf43a1950604541d183a507420ea46024d7f9afe05c26cdcd9b06a933a624b8ce89bbf066409c444d830611326eac0db14293746009820a9b9705f41534dbf8a822bba6d6c2610415219628085a710c9368606686b093a70c4c2694195894a0cec0ca855d0abe274c24446359b0e18d26cfc4611605362e2a08075048120ee2fb883b0aa919c61c386709b070aec0c44d81818214aa6bfc17502e535d630f801d196a300e1a38c5a93b3035c4ec43a38746300a19fc319067d35761f987689a9f353c1054d5387ea2c0a6a7c585162d351e2a28dee9a4301d42a08242963f129c58f4c6b816218aa629c0db142a36722a9cc6b18a5142e2a28552851b142c1464b1f88a62b7a484c21305b522a62c68be08a5b15142968552913709dc31843af875e22a4229889a8a77006434b853b0bc5146e237851a80b7242458f89168087016c0214af98b5a112457c857d0b0a279a68bc58d0b1e28a2688c473095607f2553ccb5032d279e55389e68f33280c3cc4c5f8cf606b2617c4b70b9d2b860cf84af02d92a0e5418ae1185e0ea462f4a578a82295a27ec4fd02f613ca684cd1906920fb4200835b070132e6252845319cd30de35e86988db71ffc61b87fb0a961fbc3eb82110b06025417887f90ff61b6c2aa8259160a21a60df8cf08db70bc443486da986f1fbc30887d6981b0b9417487f08e470aec3914b838faa0ae449f4b6b948629c452984511469144629f85111647083c104432984220ca2399c1d1021d0f2618482f1060e0f245b545f388a61cca015c4d70be600aa58fc4c112152c2628785110cf514b61d0852c8b77164c2dd4af19aba129c252882a92cf230c4648cf11189251e4a38a528ad315a44b3878708a61de24b3c45508c226022b4c77712ce116c4ba45318b9a1714298424d8ad2009c1264add894a0cec6a78d6288fb0ba423e4ad780ea15047024ac9841e14445914a3b841e06f24dac0570701261e20180de8edf100c3b7493d88ee2b6a49dc3e70626156249ac20f0a2206f2497c44f0265249e2d084bd0bb5063e0c7845f0c5d212e2c6884a923b0f9c2ac476b81fe1daa161c2f7058523664e6801d0a222ac2312c4b90c49040e262810281cb006400a80e48ebb1d7446c4911894e04fc1fa866b8cd62b5a161c13f093a0b0a481cd7f0fd90e2e17b838a91e7072c0e9801c91df0ffc33b48e3857e1d8246cc8e505721e4a431c8631255220e24f87f690d332dc38047fd95921ff415f88008ffb0ae4564467f857623ba26cc4d90cfd1dbe03980de8edb232c6a3472586ca11120efc1df08991c8e15f876e8d8f2e0c4984683825a1f3415c8932815b02b40a7467b8186034c00e466985da34422eec5370d05159e2d18d828a0f126428340898936261a014c0890051153623986c68a1b11dc33d44d787a215a2209c4b10acd0fde2358dac82d310bc65c407982d201e21f2c3ff1b410eb657885dc82bf0b9c0af41658b460592055c01101550d4e16e8a3a862312841d6422b91a23a220d2c579163d0656250833b08ba36fa0c4c93b126a0624493822b06a606940ca8310834b0624493893d034a240c22e89b486a70624493893d034a240c24f845d04560fdc47981910ffa2ad437b83930dea17dc18f859b07ca15346c08cb309ae21a41ed80750a42158c30a422b927a062449381a51206117455a86ef093e08ac19b8655125d0c4639187251a9a352c1a98337127a062449381a51206117455a86f50bee1bbc24f822b03221ff41fb88f3186e345c1888d8b06a90fde55a86f50bee166c1f3860f062215621a9c93d0312249c0d2890308ba2ad437a831f0dde1a3c24f8adf0826158c1fb835315fd08ae49e8189124e0694481845d156a1bdc1c9859b093e137426983e111e62c2468b835516e106960d2893d0b1606244938495096612c43fe8b7111e624740c883e7097a34220d2cd530eda24f40d2858b0312249c115844f08ae143448883ff1a0e35d45b88c0d126a2364441422b9aa61db40c4893d124e186c37786ed196e2b74471866905ba08ac61b4add927a186c377858b0312249c56e886900a600dc3fe4add927a06242ef85931a0223cc6908adc89a712842694d9b84b2362e1f085589a430624718892690d70d440ec886a980f12fc6034683999a014a26cc68309b133362a08ccc8a1b0624493849712390a36280850d0519347e17f8c2899cf166c30741a5897216640c481a5197f10ac2634add9276062449384a107ce339a33dc0d3069606b2115c189124e127c25189031a0e1ff20d2c92f127624d42c689110312249c5e3854b0a022b7465f87110e261c541f383e50d7a10ec2fb88f30d32122429185550aea00b42b481a5120619ec24f82cb058a08ac0e44189831224f261bcbf7125d1da62c7861c831330dc02b81888e1f11d4255870e8313166449d8189097224d42a58bc70e2a17dc497855504b21da260dc345035526f606781388ceb127409f89bc831319d44798d1f03120c1c0c4893d11b3162c49d893518362dea0c4c93d057e0ad43b688d91b16348416e818911c5) (ReplayFast.packedGroup 6 0x25ee4bd897f856a1e0a4bdcd850d4a398c2d986f50bee1bbc15a858b15fa21cc1f98ec51d3e140c0df8dc3022d21ce4bf897b1a8e21ca762c99b10f2351c4cb4afd8d4a361415a82bf179a1de43c0826107e62bf26c2c2b51b0a379a756c2e905ce1f7a6c2ce630b661bc415a86a51d06345c2c582bf05d21c146b4c49d0ef52fd64ac880517ea2022401c2e905ba200a3ecc2e905ce1f6239dcd690e75345e15f8d968dab161436a4cfd9d5a1f5a505c26d141508ee2c8823a937b11d44de419588ba0652674c45719d1146e262851a96c3162c68b44138802104a002c0470009185624f86148ab7156c5b0405d848a01721e0c581078130560138c14887f126c21f40b98a7e02e23d0c7a11b09003e02f800e8637235c18d415f8946057a299cd8b0a6617aa475ccfd0e8a064c422473b8e761fda445c49d11d5207601d80e68fd31fa417782e110391fa644582e30fd1206616e88188e9b3b0c23082e705ba1d32761c2e705ba2202760c2e711393afe15f87728e7f0ba416e873e9bab036c6ea84d49d7b0b9c16e888a93670b9c174873908b61f823c5c2e705d21f723c4c78908a611843c547898f12116c4d9421d8a8207443998bcd04de2e3c0738073043a09025c7c21d1b150d3e01d834e947b327c3194481971e120412d8a3c907b125c251883c9d773aec253849910113aee4b4849d100d3ae64ec834718a53ade406849d13093ace70f879b021d1b561378e1f0daa2742417c2f7171d0a46417849f0521304e4b68c1310193736759860e8b3f183c2af859f1d6d367e4e88dcc94830ad42b4461d856a290205bc58b0e0a10a416286ef0b6615742af859f1b3e379c6b1861d0eea02dc4024d9f8b3e157c4b6877f1b3e203275bc0f5028a06fc0588d330ed225b264fc34b068a387c65a8c9e9d6b0ad415f873d09461df2759c59d0b3e0afc3bc4eb1892a06ac0fe84011c3d3abe17282e710b93ab602988589d4f0b944894e8b85ca3a2a752c2e511a90b4e15f8780844b08941694e8989663a22751c479186b067c61a4ea1924a127c4804e8791e212944804dcd9a76005c2954d818932373258bc473162d19d61fc84c10ce9282e6c086528f63060c09b45f38be6282c23087b09483290422e84630eed264e4c9845d12e52bae4808453121d190623c8640908f25bc229897a906720cc24f84a7108d20ce50e84a310651416743850515d5396e72d87f3094a1fc272dc4a70952239a4f0ce5b13c13a7622e845312153a6e4ae84a910193a661718c8e9d2f25b422989789493289c2298a489d2b24a422e890498630b946184e8f8272028c09b49e193c212a441a4e3f88d2190a71ace1f0289306e23b820308ee306c33d4dcf8292077207ec0fd147e2c824f4c3630669222617382dd111127764f489dd093628426d4cdcf12d920964128e349ad7157c2cf859b1c7e36a44af43899ad60e226d4cda9132d398e2cd8e6294831df4230896a8f3b1e7425e8a409d13036c5044e359c6a20c2743c5051065235e15a82bb11ad1f9e17482e70fcd35e66bc8900931f263c22e896e8f3f0ad44c747718ee21e7a741c0db18a60514740c34b068a2742734c6a51bbf015c06784771bbd393e72788fd094a23b24ecce6903aa07344ec4e7f9322127c4b84e759aaa127c4694c3580ae30d2737c5850bd139a607a810f01ae27424ecc9d113b20512437c2e705ba21ba42cc2e505ce2162733c2bf056a39963bb84a70e79209625384a5104938261368ce3810a338c0bf8ce499c709b40428ce3012937461378dd096db12a45b64a1b9436255425488069437129c25288048347068c7048a1a9cc716742cf897a9cbf0ad44af423f847e08f255ec2b5157920a672f88290936210272fc4a9093a27ba72ec46b07fe12c460186398cf618e24acc4a9093a256272dc4a7094a20a272cc9690936255272bc2bb119d394e16e82e7110d387615f877e9b9f12644c24dbb857636ea687c02f02e5220e44187f3094623f211dc2ed0475159e2508d0f0acd287e1398dfe8f4b373c50f84630f49247e47a8189070e247a67accb519e9373625289ee91c70aec4714cf58cf62ee2503c49d095227aa223c469030e111a4dbc9b308ae26da502cd67078908fe6b0823e8f4733d43d147e59c3a3734502479585ce0ba43f247578e8a1e5403387568f43394c503845b0f41394e23084530f5d35be17b8cdc95d7129441347bf870e35ba342c46308ae1eba1b3c3f3097e127c1b386810d0a02c40748aea8f3f1efc22e879e9c930d144634e3b857e1f026e9c2bb1ba538e615d890e9c6b12a44ee42bd8f520af402d4e31993e06b423484c690330ba440c43898712286a442c2e71109387e06e8e1e9c5f12c4715ce29040606ac1a3867a9c5312c42008cb50cf60d340fe4dcb84e6372c10247db85d21f6a712c9d90d2d1d8e3b1876108b623e23b1c45308c21d8a441c4a7110526f60cf89bc829f02940a74619896616144e6834b0c3123662da88d89c4711b402b819f1aa1387e064801c96070fcc5814e1d88b6114c3cf42c385d20b0a5a7c4a7093220f213bc277169d1f2e15f87ca9c37031c5534e1585762432709c2bb0ff1384615d893096eb07545ba4e098346129c4224e01857624b26f9c0a501c1270e1ca89c2981311d460448ef88ce23ba6bdc2e117ed2c5e06d8dd5162d))))) (q (q (q (ReplayFast.packedGroup 6 0x5042c5859909f225e44b68e9707e616cc4cb86ef0a12045c3ad826103a219f43ec8c1289f314b40d78599045e002c15a81410b1619c430782c5053e212c73886dd064206fc042877509f2114c439477587da0cdc22784ad0a82295c07a83c300e6274419589b48ce3002c15a81410a6714cc338452d835e166411782b5028214b474b860f0ee70b9c3f088788a5b0ad40d78599045e002c0a0858b0a061dcc30782c5053e212c36e83210eea2554423852d12e51dd6229833b12ad13e615a84f88ee717bc338c7e10fb117be0cf84af019a21d40b681bf02fa24bc74f45338c52181c43741af9d56140c1178d5500160ad40a0858b0a66232c338846f0bde212c16283370d920fb402b88d70702166c0d78d7c8bdf002c2568eab056a1dd442c854100ea17bc5ab46719cae1674229860f09f61dd2299ceab06762d5c33888d0845f002c0a08c090016050415a8eab045e232c15a8141001639a43ba884b066e23bc3b94423870215046b383c2845f3aac734877508ea162c425833711de19dc72b83f111a21304665400b845e002c15a8141084625441484423845e002c15a81411cea234c2518e79120508be15a858b0a66108c12882c50dba215c117845d10ee263c6a38992845f08bc2998423056a09442c582c50dde25fc4ad8857845e14cc15a842304a2162c16286ef12fe1c1421489ad037e021414f832109f321c44a1820112bd108e299822f056a05042c587e110ae108c4c685031096256c37f84090b6230fc5e6442382820ad411785330fc2215c22e895b12fe1ccc1418b870dde02c4406894b084613e44c2495b9ce2183c0df855f021e02c43b448578b1625ac163873305062e1c1ab80b1100e250c27c89688fc30a0c5c388028a6708bc4b1800a84a3215c3ec422f8a66234c6aa822f0a661f8400582b504a21bbc55a88d6908b115c307453380160ad4469884508ae14ca422ceab00160ad40a0895b1096183c19b859d108a395a4adc00b056a094437785b30b3a14ce2ba8e5684a31b4435e8ea519fa140c55789ad066e06fc2998774845f2c2c2cd88d680170ad40058e0712b5002e128858b056a0504005822f0e0a1bc44ae897b12ff0ad431d8ab5132d25ee12882b512ba162c0a0800b045e0a7c2fb83210a0639c442581bf01ea09844b785b1198e10244c789930a5a25524b7cd6b0c1d25762c582b502820944005822f058e0d5c682880b12de20344c6895d10f2252c0af813f130925be73881bf1a79202e06a8732845f08bc6828802845f0ba44058805101a0654403400b84a20ad40a0858b019a25bc14f800b0cfa21d43298261037e39c44a5873310f2056c183822e92df050415a82510506215e029886e8c7736444b6425192de0ad42c5897b0eea0b1c1ab814104a2240c15d88d31196064442b806702c211dc02b80b10c0b04e40bb813484a30ad42c5897b0eea0a7c19082c707220d5c0a0821f12060aec46988cb1d560644738884b005a0cdc23b88d1070e18142428cad04a2069c46781c90c8618ec0588647161e364a4bdce6912df234c4658eab032a35524b1c14112a3035449e494189723692457c4890ac6105a442c4530c6918561f986148c430cdc310485990b2181c745484588d60ffc62d45ef87da0472017c46f033e12bc06685ef005e05b23f8c3e1198519c62a386708fdb0b7444247e191a611746aa4629833e36820e7c2e905ce3ab422987e082e712ac23a80d5033e05cc0b681cf005f00bc314478394aa127442246d581aa104c36a867c8efb1fc424d87f48eef3a7447c845711f91dce23a80571a111d6e347858b07e6132c08b80b11b591d2e6b383808e7b09e4106855089f7067c23c86a51cd2015c0588d55026e114c1f981850c5613ec25283ed0ed9073e6888c9f039e353a352c4af033e11e47194621837e0b4a10ec4af033e033c23a8e32828325fc15a82bf0efe0afc15a81410eee087439e8e6505d214947388711037e0aec3ad80850ee61e043a98784843b0afc15a821d028215a422786a513b200543c08afd0a9e03d40df89ad0d7632dc17a87011bfe15220a0c2b5057e0874227877f02821e0c39e82e90d4a188447783371ad2212a310c73d05d2162c3be8eb50322212c7388337037e190c042877b016218843b94141856a0afc3bf87ed0e7a0ba46b482b5057e1a943c0821d0ef2115c3be844f0282212c3a5833715062f323f6c21d089e1e0e6ea86a48ecf0b9417387488e730ba417387388283050455e4761867619c22ffc76108ba1d9a240c355146e22ba10ec2b5043a1e0a169cd9b1a41087615a85ff043a25ec16986ef0d7a12047628e6711de0cdc55785751d351dd617482e50fd917fe15a821d09023ad4762448185d2345a169cab505a5087615a821d12f61a943ba861b0bfe1bb465b848112c625422ffc5ff04da02846c2887905ce167a10ec97b0d4a1dd42ff82b50b32186c3768cb7170e379c75f82dd0c1e129410e894092c7268417b8d4092bf25cc713896e9283258c4a0875312bd379e4b9896f0ea6250a3bac2b51d121dd4029886f1d8a379c15f849f0ef93b1630782bf0b361e023bace89056a1a945c38de7057e08743bf877d032a1dd2493c96b12de249c4b44e898d4a3a244bd4d85814236a20a1c94902851e8e3d180e090ff0b74173887e95fb15ec737835913a1) (q (ReplayFast.packedGroup 6 0x131c52289c70c52315a0d7c5490f7206bc22d82b708c625da338c0f5021e11cc234841d1aae1eb40d08085060615fc2ef8aef1b7e14fc00587b91b7a0dfc6768963179e19c23d6c37f0f011e360d088eb14d6292c5998d448f0b29b44d184d910a11e0607a877f84de2562149c535001506be3dc8dcd035e0bcc14947578f0a1e04678877e8c270bec50d45358b6a14d20aac7570f5a1d143c687b715a219d2091c3a10c2620aa041c08318aa045460f4083823204a460740699b9a1dec411404d983e048c6364001860601340348001010605541c546139362259430989f092c7258c0918111181d258e62581151831253613689d117e625324b0c58d1a25257e3e682b50efd0d1e2da8347138616ea4aec17d030608124adc2bf0566204a4acc25f1711255e4d6869914f10ab63e987470f661ef43c987cd0f2e0ab43ac49559b621da24a8c48b0d320cec4fc494f8a8630ba45ec8c9117a1f524a6c5830ba227424a5ca7d1ce229da4a3ce7119ae27dc34c833b145524be1368205122305f40ba813691f7143c10448d1842a0822317ca350faa2154534862f13ad1f163e28006917b27fc51a885514ee2a4452948b98f42206a3dacd5b0b4a1ed2451c6d5146a26a44a38854911f20944f08cf10a091d0e58984a709321d0a445c46d15f911362bd8585030e113243dc1f5070121ce40b88730e211f160f98bdc8ba30e542e847c18f8e1f1461487c082af143c0ab44d387060e542698a71146a29dc4ff8a6906762a62269c87710f2134c35988738d7a1a3c439487993e2141c4f14877944227cc535850914d921ce40d88730d321f32439c81b0d322984535894d145120c64ba898b0a0e2652403c3ab0c3625bc37786ed0d7a1a3c65b8831100e21c41708699139d215e3e88a2f08be29b201bc03716c2215a438ca271292297a01bcb61006e216642887d1145e29941778d5290af215453d8a6914e20bbc2d08ae490631664418403796f633c401b484593fe29dc53d8509146900de535884d006e1c4241ac33b146920c661488270c5625242b1848314b5209e4938a1d16f2284a40ec7a50fa9206e5328949145d205674f86990f9d20463b887cc831f215451a8a6913ae1f540c78a709017232453e89d714e226a45458a34901315ec2c281de900f22f44518507117120162bd837906ca39ba3f4c32d08911b9e4ca8a7114de1b9c5354507897a141a3f0c84d14c2272c74c899c8e1b269c3f48ba90e191de63bc89a68fbb213453089cb0c5e28a23bacac1028d00ee01d83250ee91de653a885313aa1de4533477d8faa1b54596477b8f6613043de47798b1a3a623bac9d11c691dce50a81ac879712c41e5475f872a367a3adc77909821dea34dc04904110a7634d829d0532315234dc69b19051c364298a3313aa244453342e385c619d2372c019002a0382073c0e7021d00f62fd8d3903b500ee01d803d021d1b5652984c114d11a962c183348ce31d1c3c38dc70f2503ae50680eb12e918a63e380eb1329080610088a48bdf129c24c88428a9f03d40a28039199d14ce40e810e8a13140456e44fb942e127441a41bb9b0206ea27cca07104d13763af849b0ec9108e02b83ed08450c4e3be84a91115094612884a909361f8a128c7dd093a223a0d7c1af0952126c40d41af9356127440a417382e61fd424c87f282e7129c24e88fa82bf271424c89b882832d3c508849d1061002e15a800b005e20440a0849d1311050600582b509f226640af8599005e204417481410b1630244b8899f0dca1c14214869915ea06fc6e1852c82bf057c15a800b005e20444c884a305d2050427c895112e21174673899e82bf002c15a8961005e20444c884a305d205042c58999032a25c427c80d502e621ec0d783ff08d606b44c483370592335c1e781bf02be081c5de41af856a002c01789911022128c174897d1cc621120b9c961132206544058970805f00bc00582b504a205044cc84f902e618a44b881af0c0e25f44a78453134a0bdc614899e805f002c15a8961005e126c4c4402f82820c4c12884f9050600ba189c00b056a09440a0897d043a25c469a80b10d49094615a800b13220504189897d1a0e25c422e8e7f133213e41418251184e34ca189c00b056a0c4c4b0814109ba39e473f44dd856a002c4c884570b3a16cc377831312c205044cc84f909ba21ec0298d7b129d13762a080750daa18544b84313856a002c4d2899102820c4c4be8d0712e206544cc431387ce12842ce84570b661bd437b85f70726156418984dc89f3002c5ad447f860e1552149c959100a126c40441af88de30d2005c141056a002c0d7829308fe3aec0a082b5001606bc149847f1b520a4c00581410b3217ba23fc4950b72162c23a80d503fa0cdc0b98eb7155e10a449e8bf482e715340b94293835e0ad40a0829309f211fc6aa44198832396227ccd07120612a42ba88ca852706bc00582b50282395c2ce82931aaa129c27d8902852739a4117c903093a23420d7c1af056a05042c5822f132e14242a78773101e1c340fd82f116621c6a117c141035e08bc15a84f9052514b62c58c250c1d0a4e73881bf010a21d4425858b0dfe199c28180f504c20d4c4ad84090b620a4a1a9c807128625a409f835289f3002c0a084f9035e0ad4299800b056a05043f0802f0fb113e60d7822f056a) (ReplayFast.packedGroup 6 0x14042968af484070bdc17d894282b307543834037806e1f6c09181bf16c2056400581eb0f7202b43828429135a1c320acc1590002048c0ea81cd0ebe01342878d3a82cb002c6768c41134502b64e5899d14ea099c0564159824600dc0df81590fb62d843f088210e0a10a466b815b8d322c420acc0370fb605640ad82b50c75056e410896e82b300dc0918159104206fc3ed815b16c21bfc65b870508521a643cf845d104d056e4108d3282b300dc4108123037e1f6c38d8b610e0a10a434c80808247000402b878081cf0ad41a940b7951629d2056c9cb02b6230a026c53d028d00de3ed83030002035469e8145039a09c401b87b91d66104c0858dbd015a013423583450ee501364e384c7179231946238c3b02b220e466e8842806f000406a8d3d039a002c23b81450b06161410187730b9a00ec0a34001800200dc026826d010a194c4ae8bcd037e07546f98b6119ca081416d8a3f02f207ec05b87430e72039c3ea875904b63302073c26d12ba039c27a87251482167a073c44f0b3d02de1368bcd010a194c0bc82f11a4a02c415f80b707da05341b984f4816f02dc0fa8718816f2d84227846d11461c5c05b87950fb222843c58ead067613b43468cb719f2176c0b28d7705de20e205bc44f119a0ea2026c037000201345e681d10e6614cc07386e516c200cc091873f016e1e4c3c38747191e1ef205bca57001614fc05b4123806e000402681d10a661ccc073803314ae015437280b1179a0c0c11187b9053a355c041896309de0e5c091429d88da020c0bb8185100a13d2149c4f109d62bba111c037009a002c29f8bcd0e6600040e885330dca039c0198a57016f160c1cb8146809b02dc0268549037e01ae03581a38faa1f4467887cc80d70ad43ab404d809a00041598eba809b000405b81bf009a068c5b087db00d6002c162871104de088c38b867314a2214c5818a3284df0acc2b4422394a628d4581885480d7000401b8303016e01340df81d503462d843ed81f500d6062c0bb80770106113c1b9814d1b92259c45e82c50cde2e5a0d1c7db07161c6c3dc81a31a6612742538d3083470bec2b4404d800202dc0ea81bf060600dc236804d034607d404141df801633b4653811918b1068e5b087db0e361ee4040869905f2399c14f418f8fa61e4c3ea86b70eb102de00080b6829b0fb429e84e6816f039c02a8dd112b102ae51684e1113d01ae4b1817d0a9e0a2c03b826e809b153c0558afd020900de02681d503a206fc000859503ea07a40f9806b04da194c4ae80b101c2053451f80a91c120814178818f006e20741498cf1102100de2ef803712be1ce405b8535092a34ca0c7c1a10e32113c23d81df0b2e00dc30d86ef0d7a063c0d187951b91063e34c88330fce183a01bc03712cd054e15f896680d706fc0d083030fb601ac2a4875712be0adc3e08223028a054c19a829c82a705f403b8153031e127c3a04223837e01ac2a4830312be0adc3ab828b0a9e088c14e42b7903a33c4149cb350fa1088e058895f0fb6177c2ca844f016e063c24a829303d5063e4b08dc90a021f4205bc821016e1e5c3e885090f4d01ae18181a1031e01ac0be8077044609be0a9895a844706841e4838a831f0684145854f0445013600080e701ea37441be80550afe02145b0818f009a1cfc13780850e7e177c00585990a7e2bbc24a861d0c1d01360878085060603d40d087191aae061440281af009a133c30e82b31329063e00080e701ea015404281a1089e11ec0c7880909720adc2a487c10dfa1e1c26c8746856f0214111418f8002039c07a8dd106fa177c5b0857f010a063c39f826f089e002c2cc853f15de1254307418f8002021408780b101ea14cc6e880e706fa00cc22785950afe06bc0c2837916c20c0c13081a1105a0e941e28383056e063c41885a508360ea434f8b4707ea2524283868d0d0e29b220dc8eb0fb90ea616287050e22340c5bd881a856f166430782b710050e962ef84b70b9e14fc0058ced10ee32a463884d119450df602a8958866b2d843ed81a1089e11ec40484b90446152437e826f8fa21e1c0f589190fa9088e1818963035f0afc3dc4001835e07340ea800102ab32d451e40698a022582000c1af03ea00040d781d503a207342ca8069028a03240aa85b71c3e32d460183451c120fbc024887b0b0e0d642d741558192068418187db1c3e32d4601834502163ac40a78223020a131c38c85490f5205545fb8c9118ca31bc6108c570e22023c0138d0b0a51088e1a281ab0b9a300c1ac85e90aee085419a88fb073101a61458e810ee500061bf8069028a106c0648469035e00042db81d503a216542d7858700923822000c46900d2051420e841b0192113c0d781d10fb60c0c0a28d570bbe06840ea81bf0b2a16bc0008535098e002c3bc8ced0f721df46eb896704461e32000c10b0002173c1d2858680d33a040d781d104da11a41388105051616140d08a251c6212543ed8303089e0dfc0f9806b00d106be07a858504de28f408780f5010a03743388afd1aae06bc2c28d1906fa17b41bb81f7075206aa1bec1a1060609bc38c8e810a921cfc75884c70f5231bc6ac8d9703221f1a0d7c0f504de161451e80f50ce2043c3bf85850af609bc0d08d19010a1f6c181836d06ee0df42f48eb11aae131c0d784cf08b6356415f87a888b7))) (q (q (ReplayFast.packedGroup 6 0x182400f89d905060acc0d788cd0f722d84138810506060954227834101060b9c18bc77b0f690956000801f056618244ec8283035e0004304801f13b20a0c466810f01621eec6d8876904aa21ba0d7ca41035e0ad420c42b38002007c4ec80151115074614581d11afe253403d4283868614f41ca83ed0ca103f62d980fd0ddd0956159824185ba1e4a114c2b50eb5085651a849914d101ae287814702fe36da00fc01f010a07d4000826d179a014c4ec8b070cfa38842db859500d611ec2d78327065a08061f7838080d7007c042826d0002388433e865313b22f340298b07037e01aa0b5ca3f088901ae2ca826d0b6e014c28784050b0e165c1ac895d016228fc222844f1b9e0bc403541539d82252473b406b82d601ac173815282d70eac5b0860f02d621da00fc001003e2762094c2dd111902de4258a788103140429086890905007e040834302520204000801b160e024c5f9802f0606314c05b85df19da202c00f8c8915ee08541ac8200842b1c5c2ec87110e2a1af42fb89570aaa06fc11088750d5a11ec6534201960e33b464d8bf31912324c62980b7085608041208aad01ea19f40a283c1037e02c4227887284030ed41dd89df102e328c61e8711005608a45fb4157946608044dd414f978628c2094c00101022c1c01787b8812707445c74081800202041918c53065e0cac181835906d20d94049802f0f7233b46498ca3194e053c2088799019a3122056ca230a96289a049c01b02ad020610a8001010200bc1818e830f7233b464d8c9d015a0cdc1bb837306de308c6538ca3012604a40a7811b0bf619e418e8451085e1b9a056c02f19da1ee45b08a7f060609046498bcd01ea19344058869015909062c286a4842b0c940008081005e1ee46298383062e0c0c6768c9b192608545e681d1050615ec63c802d0482329c737879884830dfc1bc847b1846328c21588da842b00bc3dc8b6114fe202c056829d0fda3af455188a08103006c287808102af051c0ab853f042905ae1d48ae514d1020600083250bbe314c1c185b5062e0c0c04081d10e660a0c29f824101622bbc657816b048607dc1f78381089e09543dc884510ee21e41f38c95190231d463f8ca284ab186c37786ed196e03f412a861b0dde1a3c2cc8949079218d470e8a5f14b6347c4e243c993de30a44f54255856a249a07ec68f0e36080c6c3894905ee26aa040c001064a314c1d5830307de03f433e887500ae09840f981e910f6113c2388081098e06bc4e38c99190a322c6548c2104aa32820d7c5990c36183c3778e531d86361c43f40fd80020fbc1928c530756005418180fd10f60e0407a81ef04c22bf43cc8081180903f600083c9064a314c23d844f0706143c2da859501ea051421c81bf016203f440381af0316134a1e4c00106fe00541e485cd08120a2c205c07b1afd102600d89588793143c00d88d086570cac4ec40b7939626744618a29016e29aa1d2c29f0d221c7417c840a871717ac1bec9d90a1e0cd65f985d084cf308461d851918ae045461040818e361ee410180810b3218d443f4241848205ac57741af889e06fc181837f01fa201c4b181a281fb06bc2a4403787da0f12000c0370002282c07e8b87160e3822091c3ed068621ea07ec001006e03f423c80570245088e17382e90fd5059612d811e81fb000401b8b87010a282c0fa80fc82b3096c69740fd8bbe194c0588d0504da16dc2ca894f0a1e03f42d781230b0e0fc4227882102b210543468371196e1bdc30d8845138e2f1c3c2415990423ab43d58dc902b103f61ac80fc82b3288441b84d912e9053e5108a3507ce278a091c92f01cf05e43d84037806e00040ac812301ce12b46cf805708f20fb41a1838106b2108a073c03703a2087c1818001020e09f402b80e700161ee419a40e78002048c02b803703a234f43998bcd0b0615ec130857f0b0a0c0c0ac85950a7e02746cf814f02ca32bc0fc825904ce0d4c0738775195e0c5c23c81070702137c6168c050446193465886d50a960df2073c3530eea039a1a9c32b028d039e657831708f21324181810707020f8426f8c2d180a039c111cc8d18e631f463f8c9281cf0c0c1118b6106a632c41be83df0cc6292428080e684471a7c229881881cf166418180e70a5a088a1becc23193610bc1ed824c86a70ad4423416584c20e2c38d861305d20202091c00102b200dc09185411b3e2f340e8821f0606041c13e805706860d4c00587b919da31e46498c23005a05921a9c5830ebe051a091c001006e074410f8303020e09f4091800b0f72015c19acced18f2308c012816580a217f416581c90e12069c6438caf1911048e00080370a7e074469e8bcd0afe177c25b8aee806f000401b812305de302400587db16c233b43dc82b702c90bbe0ac875f1b3e143c02642b78bde286424e883682470004091871b006e302441287db16c21bfc65b82b705ab272c53b875314e50ade15a899716f6266a091c001006e30241338122853b002c2c68ced0f72059637f8cb70e020592133ca1b056a2bc2091c001006e30243ed8123037e039e2c682c907b21c142148cd712c21a642ae85651622183c07384090676099c5428e5f1621099e2cc8b110b522592111c58d0a2a00b4663842d08ca1a7416a86ab0c02014460b8487098502062c6870508521ee404082030b32) (ReplayFast.packedGroup 6 0x73c0558141023204a40ac85048157162c162870505921c442148d0307a602ac524895102c502ae27081ef112202ac4608abf115907be34c8bc71166130445541a3860e34ba091c5b5009a00041358595024603f405681cd03aa279c28789d90b2a0004026812301fa09ac2da80ad039a07544f38581089e040c0d1400d8b160b1438881ef001a0afc3c741ef8b160b1438882bf001a2f1c3c840a9802202a408082d103bf061c32241a38b1620b43d286a7166a054e2a58e6c81fb1e241a085f30f421d4c2a580fc824716d4000826b0b2a2dd405681cd028a0304091814f8092279a091c145018202b40e681bf00022dd435a804d089e0454177814f0b8a1734095812307c213f20a7c04911a1051634b8000825704ac17b888e82471f6c2c582c50e221b740a28a490406048a0a2c58b0e0a10a434c812312a228b2091c58b058a1b743318cb3060e22d466e88ac822b16643ed858b105a048c1c48a43075e35ec17b871116f61e746ad40f781ee09dc0f38134809b0004026874f04d604540428653037e07340828d2d022207ec2cc85b30dde1af4212814f1b9220a42708250822b013400080ad039a075408a81bf028a068c3a781ef02a504560df874f04d616d406686970192068c08a81d180922ac208ac5990b661bb465b86f50bee1bbc35e81af0916031434c84ff1c3e0cd44148251022a13e20d7c7c904061f2a0c7c47309f9057e28080c482a70afc3db849d0e8903160628482828b000402680cd81aa1a5a062c2f90dea063c2d940ad8bc60002050ca0f013f078465a404d800209ac04f80f5039a06fc34b80d7016203140a28e25009a028430d86ef0dea1a3c2fb887102a637240ef8def042e02b2026c0490b3216cc377868f009a054c6e48b0713b9013635e84830d32158c0668193072a0132066c68f082a03320a2c00104d6027c07a81bf0d6a05140d7837d03a2057c30d82f703ea347410bc49914b9080e3a9854b1bde221a0fac6ed196e1bd42fb8143144d07be2cc85b30dde1af415f8814828b05147298dc883bf227424c88b283a316642d98e9f0dde1af434c8a63093228aa0d7c1a303262b2c4ee41a3828a394c307859b0f9105160a2855d0b3622244b041458b66183c37786bd0289064e6da8499094a27aa0c7c59b0b3a0afc3d741459ca61a64444409f828a063c04281bf02ee027c2cd87e71b91027e2d9809f0c1d063e0a287db1b9205de15f874282d7140429141458002051404281bf1a5a07ec2cc85b30dde1af4212814f0c1e0464270812882c71a64516414f8f2a1a643f341458fb6162c0a2882d02560464094825b0c3620bc17b86f50df230a437e85f707d6141425c8cb3062a0f840c584f508de0bbc531884f0cea29320a2c7db1b91050e0a78def11021d4c44f412989f6129c24c884082330464253849d1131049e3a583c2824726dc229845d137d04663ef84990fc504561d38cb28223037470f853d068d043e0c681931091043653a89f514e62a045304105842e154207ecceb1bdd03ae169833715e9036e19d8c331ac501ae0358536819b2ae444f409f8dde1e5461b87e68107215c42c88c480f701d41a18a5680d70a0c2ef403784b61baa017c3451c3d007e3e68a2914c2272c5f7884c80330b9c0944001803e00042ca80190b6e09b4042865313b22f3404f85af06620c9c0358ce502ce00dc00080190ca609b45e6808500d633940b3867d037e007c01780830b6e16544ec809f0b5e0c9c198895d0336150c0fa85b70e32113c11680a1074227d2035c0190b6e09b42ca800113b2007c04f85af066202140cd81d5179a0a0c3e1807b00d5027e00c8001003e09b44ae89d908da0d640b5409386b211b4091408383460bec3c340198002276400f80011d46006c04180930e66086c000802f0f720c0c6768c49003203f40c78105021a3162049c001010600bc00f87b91d06006c18180cd01fa355c04f809301b61f3412087970f4e129414e40db805e33b40ef837f01b5027e01787b9060633b46ab8c59016213240a8821b031e077c06d811901d604441bd836b18e21c5c2ec8ca31936058c272871107a2319c654868f013e10cc0a140fd8002020c017801f0f720c0c67680150036222c2368bcd194e086c0c781df024e05dc63840db98b2045461140838002020c0a2810f13b219f42d780db01ea2d8405881bf179a16d42ca832706620e2c07e81af119a259c17382c70dfe0a7c1b88cb705f20b540e886990f41074634c881a821f000408789d881fb1ee42cc80fc821f000400f846d06b20a0c000801f01062f3407a84af1b46043c2628444821f05f40bb816e81fb1ee4101854908c203f2041c01f00023a8c00089d9003e12bc00a81d10b0600044ec82550a7e0d4c00f82830c122d8408780b105660c0c041837f06ee07bc10f87b9119a30141378228843f0c0c2cc8a4101fa3012041c5830002276412a853f06a616542da801f095e173c141860916c2043c058827105660414181821f0f72233411480830526258a114c7b904820c5a10fc53f043e041400a830302a2166452080fd028e1a6c1928caf03f230140cd823709c6258c114826684ab000400f89d9050618245b082710566041418181af0f72233412a837f06ee0db40fb81ef180a1e842b483410dd6154c173825b1cc2147c63d42558002)) (q (ReplayFast.packedGroup 6 0x28a453082e708aa12646ae401f802600042f181cd168609b40828013000200345a185e303aa07340df869704da00bc088801f160e282a00fcb61044602c46f982db040a07ec17882b712ce043c01b8cc0803308442a84013801a007c00980010bc606fc5a1803b16c200640268215093201f2026c705129610a44ab804c8027004c0008b4306fa00ba026c9cb14e6230c0268a7480fb29944e488bb14ce013612d840e807703dc4dd401f805e3ae4009c00116861f6c006801319da086401d809f015a06fc00f403b80fa0034009800116861f6c01d80ad037e2d8400fc2b7003d00ee0a280ad039a06fc01780dd096200340098ced00022d0c01d85c5009a0fb40c7404d99da1f6c6eb84c7138e2ff400f403b801a05542ef84c7138e30042dd401f8e0a1bfc2148cb712ae0b52009c00104d62d0c017800d0a7a013401d85ad028a02ac08681a30b0202b40df81d5003e12b400985ad0a7a038405480a3054e061c03b864f06ba0d8c1e6404d805e00045a1800d028a013404180c101a2012419a8d9e81072d8405887db056e020c38286ff1a0632dc45c8bc70a9639b46bb404d805e00045a180c901ba048c02640f7914a28a451a8dc51465020e42a86eb0faa0634317401f96c21f6c15b801f1b1a020a00fc7cd0202007a03ec575005f00bc03e808503aa07341368bcd13b216dc2ca800101ee279c287810481ef00bc03e8e21010a00341368bcd0ca602c40df867d119a2d8407b83410dd61e84173825b19820a7c0fd82f905b6025434c813b05e229847428a4a81ef233408782e701ed043e5b0810e80fb00bc0008697016200343a785e3037e2d0c03e410f853e255417c8a2f0d3228a203ec019119a056a017c02f04da2f3404281cd020a01f4049800080fb0034017826d179a021411186530aa207ec05881bf021e04640068001005e02140878b6115e209b45e682230ca615440fd80b103aa06fc03e82c50c9a1c4409584790602050a095cdf3025636bc102411996c22bc403e829f058e193417c83710d32064a087c00d005e09b45e680850446194c2a881fb039a0414058810b03aa06fc2db85951a0a03240aa8cb5009236f40d081190b0e165c26389c7021e2d2c6ad8141060e33020a1c08503ba05f448881e7054501f65b0816313ea213457988c2805f01f40178c1d000100be000807d0b5a00bc08681e901590436000826b0a9e0aa204fc58f02ae2e62017c00100fa16b4135859507fe11a434b80c901ba00bc66d85c10bc614ac0e687e9030a0b42017c0010d2e048c017407d80022d0c3ed807d015a0034578809f021a06fc0bf8af1029d01f6006809f00022d0c0a2807d0fb6035406e80ad039a0ab4086858d02aa050a0d7c4ab09f9050e4e38dbd098e0684087814318720504033866d13fa356a0a7c7db021a16340a7410d9726043204fc1450162027c0008b430fb6003457880ad037e056e5b082c5053e1c4417c82d502b6058a04fc00d00022d0c2ca826b028a035406e80c90092027c2cb807d01621f6c05681cd02aa271c6de84c7034204640878b4b187205046ad814305ee019c4d8409f8b6a283c04f8586834707844684193949628a434a8a6a82ff01a43264177906a27fa0b1c2c7053e0dc417c85170ac6140420b8a2e82b3293c517845114d904660d08118825704ac3ea414f836e145c379850114f1050e08788391092210c22c8bfa828322c445d88bf194a2fea095c855031a22f208ccdbd0eb21e5c3a389450f8d0406514845f14d503f617482dd103d03de44a88c5114a1424461400d801a2d0c00040d788e2369a057c4b90bad024e0f481d5039a16d413585950b5a279c154850f02021e6a01dc26b0c9203fc01d80c1080e05fc057404d80920cd400e403b96ea16d4135859516a207840a7400d80020034049804d0bc61a5c0e680c90b5a09ac2ca8e1f01ae00ec3e286ca81af0ffc2d6844f04d616540d585c115621fa41968185185502ae06480dd04d616d40e84093815a07540e681bf009a024c000800d0e9e26cc65a8697005e113c33b8eb1044a258428086851c75024e00080cd001b0134000826b0b2a02ac07b80fd0b5a00342db80850ca633940ea81490f450036000804d01ee03f4055826b02321a5c07a80d7037e0734006812b01261dc2095c00104d6013405580f701fa046434b80f5039a035c0df800d0256024c3d2412b8002013405580f704d6046407a81bf01fa1a5c0e680d7001a16b408a8b350127024c4ec411599e2346c084400d8e9a113c08a89dd1816003425c82d0822b04540dd81930253068c6784119815603dc2c587db015a06fc08c8141058a1b7438881ae82331f6c0bb81159ce2258428082bf0f9d03f607e8bb1023103de055800104d6338c0008b75009a113c1358595022a16b43248b5101fe03dc12f81e115f200745ee832c822b000402680ab0d6a04a408a87db089e02b40df812b16ea1ad40a1807707da0d0c502887a8257162c09581b7128d050e5ba8d9e82531f6c2c58a4902820b1436e87110406050c2298a46824707342f140f784d6030407b820a81570134227800104d616542da8123010a194c0df81cd03aa02ac08c89e71816012408081df0d2504663f283410be605643d040ab8b2a0004135804d0b6a048c04281cd03aa06fc35a8a0b0a1e279c69681fb160e) (ReplayFast.packedGroup 6 0x78408681f91ae238120afc001001e07a40e981cb037e057c23483ff035a1c8c6e982d1039a1a620d6c3f719ee0d644e6415f8002003c0df81ad044a113c0af8dd2846b0aec70b422588ee003c0f481ad03df1dac0bc8892835b003c0df811500020894070800f037e36ec7388cd71b060cdc0d680b103de08b62c689610e0a1594280865f0f3a0a243fd88e10586246a112c4030802089208ac4730002045410e87231ba6028419b837706960d1430c88c703c2072c0fc893504b2360c2a2825315e902863198d110af216140504115822a08a623984ab000215d41a48d1915b6295c211876e822b08a42558001001e04440df8115045a03860708c31060a33c208ac1bf0b5a282459e82350e4604546e9422d837e08b4117c33719ad08b623985930c6621ec2bc857d0b0a39ca114c36f07da18cc68885790b0a100c200822501430364050422591e6003a03fc4af033e01fa10fc0cf0745085e29e8395068619420cdc4b5042d038e0008355033601d425a86b101c605ba10dc3950039083e0db84b50692346456d821b01b2362c1078cb48437072c0e98e1b11e5085e0ef820303c9082e6cc8e7d11f9076e30d86f50bee0c7c37786bd0b32140434c8af51bf630a42a585230a42076c6a484d68407052c05f816c81c7029407141f586e633ea0f2cb070d9e084c00e41df81963a420eac5ff08c2118c47e41a982aa24744734103921623f455f88ec8097000415a822f0b1a2d5c18d854b0576012a026c04d1509012e00585990206012c167418d896211dc715414f84222c145f681bb00e638341198e3682872414229891282070ba436d400f8002003c0a1800f0206051617482e50ff1050e15d8db882070aec2c582c50e223804498854b00962dea080c1e119ed003e0ef800f0202178c606410183be178c00782e505d21b6c5b883050fea0e1c6b28c3081cb13040a740ad8b3a2212007c00f0bc6077a007c111001e02ae15d88f111ea01962a580638156012e183804a809b09fc4b0400f809a003c0008dba801f077c2f1804d03be0aec0318dc9001e115c48784570b160b140ea8912801f16c415d82950b161fdc49286ff19fe1c14214890b0e4214045f08699122e016c17183f91992123c663813d035209a4007406383be018c5be80ff0b5a01940c683f680cb162c3828429058a1b740268dc9057635e40a2814280c7077c2f1804d0b160b1435982bf057604ac39d876516720f9c391404d83be178c02640598676105a026c111009a162c16287110b320aec0c48bc1015a247c21e404d8222162c382842903be3724227804d020609cc1058217066e0d2c1a2848909fe040467a404d83be030408181ef03ea09cc2c582bf0576013402c820310ba24040a9890480b3015c2c582c9079e0b14337842b01fe1dac5be8631031602c4072834f05e20c540b0815d01563564125805900ca018c03383df03ca0e1442e833b1821040e08881030416162c0ef8dc9089e0aec3878217066e2f8448787fb11c20b8c48d421780ae12ac0d58d110b021614200867b03c2043410ac25f03f1082e0ef858b058a1b246e4844f095616646e9850117c20cdc0d585790b0a1c8c5bf8a0e8207077c0608103009b162c471804d1ba5040e10a85851b92113c081820a842b082c31881790ed5082e15d858b058a1c441018901120a1d4c46f42038b161c14681804d157e243a0fac58b05761fcc19d804d0c7e335a0f7c2730031077e000800b03be1f5c00a87ee83bf00040ef88d30eda06546aa8dbb046211dc0f741df857600043b68b6d000208c40ef847503df2d5c46b858b058a1b74364850117c237ec57f833707c20d444da41df80021db46aa80c103bd077615d81dc83bf00042c5804d11ad077615a88ce83ab1c4436e84cd1bf506360698359031a1b120e8c58b09d1073e5e3842f15fd073625c8dec8377143c2e841b78802300a0d1c5a306cd06361ff8446830b000429c417f806635d20adc58d10c9055e2d18c0680bb024402e4155828623d20a7c3f9087d02e629f891d09420f9c12c82430a2201840378311076232d41c18337028e36740638048802b084405c8015029e160c691862c829f0e5c54e41458a0237ec6b183e711f9050e494819512090506478833b120104ae15d8e1882470aec48041198c1e0aec72740e981d2024a056c0ad060e19ca088c2bb0625043e1ff846b18bd04360f08a3a820b216c47a8df111e104060f08c4e81af16cc37786ed0da232dc06b8dc881ef162c16286ef1c8616ca070c2e50ffd035e5b887ef143e30c2068c2bb0ec503262ce859b1c71030615d8e5a815b151c02540ab8b16166416740a986de2ed204fc37706e604e474785e48127167421b408393ea29841c38a7480fb01f4421849b105501f6254849d13e101ae1fe8cee805f00bc4f9404d86762f8201dc4bb05e619aa01bc01506b500be22889e4803f20f43c1401394420cec4f9400d896a2b5a000c02f001a165400985b704da00045a185e3039a075400f85ad13ce00dc3a7853b16c201243038b2919da230c6948a2914c20bc41738499059d00de00980010bc607540e6859504da16dc00f89e70d2e302c2d6802f006e144c19680d70aea1b9201bc0010bc6024c00fc01300021a5c0588b4304da00bc0068595003e19f43a789d900d6181c4618a4b0f9a)))) (q (q (q (ReplayFast.packedGroup 6 0xaec15f87491b92113c07082c70eca0d5c1fa80d7066e10440308d831cf61c8a030c3ed095a14f41e1814d07060184664894102c1035e2c680d681c3238c3eb800f0bf206fc543401787ca26bc06f801703ae03aa068c7fd0952129c2fc857511c502e600680650fae015405c8dc901a20154033800d00ca1f5c05c8dc9089e12ac00687d70b1a1c1421480e1001e06dc0d6834915b60fb4019814d1c0a17140d740e1837e1a646e940b9857e0aec02a80650ffa12743b2406580aa02e447180e10e4601946e940e1857e0aec24c8764817302e40068055057e1d9c033858d01420cdc06bcbe11ba502e615d8055057e019c050834909b9019e02a812b01ae1ff425181a1001a1f5c05c85ad05761cec07082bb057e1d243fe84a30fae164c1ff8575001e17e40858067158e2b0c0c280b1069638fa06bc0550256003415d82bf0ece1d9424b80d701c307546738dd281af003415d8055057e04ac3b284970ece02e42598b2514120cdc1a2834b018e212c46c8d828173015411a812b0c361bbc00682bb057e1d2455c84970ec901560008055017202fe0ce876a817302e4006805500b61f5c15d81151b9235e40328e948173030402a40af81fe16b45be8471017e032c00e8c0b06b2112204fc2750201016e2ba8d07013e003a02ac00100a900de1f68479095a049c1c085311ace0f1401b807680ab0aec02b80b900aa003402d84ad08f20fb405780e115d6055428080c90d7a2bd419b840d024e21742e287511a2903262a586dd023237bc42f40af801a0fb423c84ad0576186c37786f50dda1af434785f7196e032406b81890a4a26b45578337024e171429884f3015e18fa06bc3ed08f212b429e8127066e2bd4276891a81930aec091885d1be20cca02dc0b9001a016c01f82bb1d5e23f473e8dc880b700fc15d805b1b32035c37e40b980aa11dc7178d190157078407d81a480ab000402a80b900aa003405580c905760552064c61b0dde0aec0d48dc91b0e38b2055c0550156003415d8e870a020324070854b019a103442e88f91a2a37bc2178a9f0dbd03362a58af5151e1aec1f08cb71656330a064ce870c361bbc37a86bd0bee2bd40de84a5020902ae00080c9001a00fc15d81031d5e18d4716405580aa302402a800d02661f5c06680b1001e06fc3eb858d022202ac38289610cbe1594280828910ce1fec0b28936826712ac0cf80cf1a1e26f2066c00f037e3444088822e80ab03340068133037e0152099c00f019e12cc6fa834b0815015623b81e900aa00340588039019e075c3eb8dbb04ea06cc2a8822c81d715d400740e38956057a062c17b02f22d1204fc62308d6061c0bd889303ce3542031ce790399015607d813302f20a8a006c09f00c6003400080550182238c3918dd3018a04ac1f680e2818b127c22e8ab50dde1bd435e86550bee188434c40558002015471188e30e46374c2fc84a500c901560008055018306643b5409f80c60034000809f0192238c3918dd301a218d42d98501018a17e437786f5037e1af42fb80ea813f015c031800d000203040e7854100ea07d40a0819f07da01ec66a8e8f03be027a0a0c0c9007e16cc37786f50d7a17dc15d8ea102821a6457a849f037e0cdc1698928839f03042dc80010192015c031800d020611e40cf80fb026d06f64738905074e1ba208cc6c90e22073a081c03f0231030602b8063020611e40cf8e8f0272032c060810308f2015c031819f027202c400082bb019200340aa85b30dde1a3c0d48635099623a20d4c90500ca24020aac0e115d601962a5806502870c34182855519d62dea081c00105760324031800d0b1a00fc2d986ef0dea1bc435e85f70206150403a81410caa0cdc38281431d4e1854494414386aa0f8418685588283241448086990c422bd2081c0c9007e16cc37b83930dda32dc37a85f70dde1a3c0aa8103028218d44748e5511e105060aa88e713a606a2060c54100ea0fb403d8cd5013f120447989cd15920e72031c09f0182003400081410286238c3fe87231ba6129c2a582e900c5050e1f6851a8283027c21580c1001a000407788e30e46374c095845d03b503be2a080010ed62df40f781ed03d2090c30f81791135038615d8142813f0004006809f11c61ff43918dd301a2129c61480d7860a372204fc00d0182035c256800108f2108c0ce809e81af0004006803f019216cc37786bd01c206fc08a80d701de07b4582814081df000408a80ef04e618b4308817d18d1050607781158576220a077c7ef007e183a070c699186220cc69940c1801a02e600080c1001e06fc05c800f037e038205cc96119ae140415d814080ab238c2fc8195025500fe15d8776801b03bc01f81f5069206dc107800c807f03bc08a81cd00021c8c6e985f90a02166c09583e7007e113c23485b3018a1bbc37a81bf084e17dc05c850b1b0500fe01f84b30002087c13a81e1039624d46c18545044a15e42bb81ab037a0cdc0fd8cd0807f01bc0e980550696036401f422584ea0784507421f9c92349a0e6c0571bea11dc187834b068a16042c28403118e23cc0f081bd03f21c0c10f41ad9a32261c56d415f996a306a077c00102be15d406484b1022a164c2c685df1a021fbc08687231ba60af42a58b0d1c9603bc095410d8a8212c41a4805708ee24f40d581b7018616042c28e2911e6) (ReplayFast.packedGroup 6 0x230c53b8a4b05d6376c0068deb14e5016e006812d00b63aa2059c0b3017a0a0456f828d022d03362c7859111fd031623c84af033e01d41f6816f03022182060ce790265013658c8de0805732ac56a8bd2802f0b94060400d801a000400b802b17e2390416e875d017201340068001002e2e0c07f8545028502e6139862d0c2201be287814b009223cc0378bec816f04fc49040a1827e35ca032c6610d31018636e8711017100ae0068001002e0184015800d0002005c5c1858d00ca1ae424c80c080d7168c26084991c950186030806b11de0cdc00b800108ce00345c180650a0216842a58af50d7632dc16c8b7b178e2bfc0b582f1097221aa035c00d002e0284000806b00ca169c35c84c10b1a2e0c2a58e4a8143018400b8001001a1ae424e849b0ffa17e41a480a080d7245415c87b280c3003400080171706163403086ff058a32dc36e80b900cb1f4415c893880c3218c24b86b880ab06dc463834d01b207f2026cc5d031100ae2ab87a6802f005c0158001001a2fc40cf876b001a0004015801701fe03ac5f884af00aa03ec7208479019a0cdc19d8423116d00ae015800100aa005c02b80bf00ca11e4006804d016e16340628061053e1bfc0bb85f7196e02e2026c479092a126453288cd08460cdc07082b68057000402a801700ae02fc032800d0b1a28bc51a89070e5e1cc4506866d0a96038c34c8af5038e070c19b80d1009a00ac03582cf07f60ff41f483e305fa0e32068c479092a108c4664065801a040403280d1006d019606b80c500ca163419d817702a62252080c0d7094e12644668037066e299457a86bd0dba03843f58df110a903860668a6881af28bc51a890702062292062cb1100c102de2568423066e01862c68be11272163466b8705050a10a468188ae806300c443682e111c900c617582df111900be139860c802f00040068017005e027c0578bf0805f0034030801700620cdc01780011c822fc41aa80ff07c219b42a5830505ad00c600080ea8057152c453401780c200bc02a81070002003414a80b70856027c5be876b015e02c40c581eb03de07640808017018a038406b802b1256071445f402b8a020cf419c80010b1a035c01581c503821ca416087271002199423e828f027a2482015c70508760b1c1ab87eb006205842ad82a50056149a070c61701ad005e000893f16fa02c432e8016816f0154000800d01c2041405b892b14da29141f985a713be0136280804c816f038405b849f0b1a030205bc49f001a16345278159016d0416006858d1442283451789df1bd501ae28085a712c200b40e1827f150a0fec0354103838a04a2071c6bb0d7a32dc36e80b8818b000448388a5145e071428086990d7603144b040e1801a29c451a8a5316d6127c2c680b6818316842a5829f0dc20b3a05cc54b017102de2d184bf1bd23512030c055000200340308bf101fe2bd43618371018203ec2dc82e5016e2b7c48a40ab85ca24aa030c00100aa00bc03080e301c202ac080c09f015e03ba055c00d115202aa070c00100aa003407080e302022df405880010b1a22a430b816282030034454858d0c2e05641d240e3801a277a070ca2f15ea1aec45480c5944207ac35780c11419018602a800d14e228d424f80e0805f0154000800d01c62d4c1728055001a038c588817700ae0314006801314fe040419d802f00c10406006858d13c628342a5856681c7003400080e301d603fc57a86bd0dba0b94186892b123a23da07fc2e5127103ee172890681d70b9449f40e380aa000407180c58ed611c406240e3801a29fc454800d14fe02ae0ac80aa81c316345f08a7a817311fc5bd40b792562d2448340ab8b1a0a7c38282f91a062bd45178c43127101862c6806106760f9c2748a0d0612055a030c9e313ca068c1848d4480ab018402a8e790219015602a800d00c200040318bf100ce034c0718275017202dc0558632816f163419b807d016d019e23a84ab177207f4200834b015633d2030c05500ce11d4717809f00c1019e006805501c2034c058821d0002390402b80e303c2097c03e806681c324f423a84ab03fa0cdc10e80011c8201f40324067800203840fc405580aa019c086800d01d6034c06181011b7a00045f8858d01f633b437f8cb7138e03fc69681fb107e29f45e38a7881ff36f42c686ff196e33b407f4101813e1bec1fb40ff938e0eb207dc47700ae14fc58480fb068a0d4c10040fb8186034c33d88f3139a2b22075c47700ae03ec09a40b797c202da05cc1cb1591019e033805500021f5c006847700ae24f468c80b101a6375c05c80e1837e035a064c077079502e665a81e10429019e006805500021f5c6de80b9016216341638393053e17dc1628065066e035c033809f07ee0d640874067938e032403340d78b1a0a7c17c8699002e24e2064c58d0a2a071449588f7127224fc06482aa81a30cdc03240b980ae11dc30240658b1a01945f088c480ab018c73c805480cf22fc44a84a11472232449d84da80cb16346d58be1127101566838001001a163402a8e41117622fc4588de319ba1bfc17882f719fe22346ca827317d5015600680011c82378c5fb80550dba24fc4958d8f11ed0156259847700a9018602b8349006d01560e28dab044e005e2c68d88801b000402a800d00ce019405c801711c603443fe87d70b1a)) (q (ReplayFast.packedGroup 6 0x12c059805701260cec0a984b50c360344074847102aa140406f85df1c1614d2049c001008603ec09e845d020a18da021c00d00963a0c006804b0166341c083813d01d20c3c22b861b0dee0e4c3768cf90dde1a8c6fb84bf0dfa095c2cc83f1025e024c21a814307ba365467480430cb5040673c80b2819b12d429e8651079a01c410d40c382ba1a841af40b781d60434499409d9a0e02ca01fc0b711c9001e059800719b60ffc3aa83c700ae04c42ba84691c7e04041cc85cd11de0584683800d00162fc4081809d06b239ac1c084ff077e090c37f81bf05ea258401f8a76813b04040038cdb0aea003400583ff0eaa341c5f883c70b9a38fc06188ef08d20584286810f11e61cf4066809c826304040038cdb0b9a0ffc3aa88ef08d205842868d070aea00340988359078e002c0f98bf1013a043c10680cc82630964080800707fe1d54477846902c2341c006813107c20f1c0058bf10cc60382098c469000e26d2080c00708d20ffc080851118bd040602b800711de11a42ba8359040103e602580ea800f0ffc2868345000e040420f851101f204c40bd8b7281f303e400e413188d2001c29f857519a62c8466f8146820328240038345161218e4003853f164503360fd81010ef233b441f4007800e0d141ff850d019a03545ce40cd9a0e001c2ba83370199001e003834507fe14342348593026206d400e867b01f2058c09a413188d2059407c80c316820604590817506c204c20b2c34511e504064ce8a6b14c204044e540078aea00342db85b50b82336c1cd800682c70d841ba8cf282c312540d5810482bf235405d880c81b7140406d40cd878e003c081807d17e2033445486ff05ea00fa0a5c245034e1b6204bc14b00921b3a021c0970085056624b84bd1c8d055e17f8e3c82230034481402180420442046c08d0dad0156259805480b3129402c4155801a235a0a9c00d119504360068b8a814f029c086414589322c020a1c00d0455036e25280da82830ca40f98bec81131afc044413d801a234a070c00101bd02fe1a483ed01c2349405f412f81260a6c37e412d833e02ca095cc4d001a254a01bc03710f904a623b80b2824f11e4220412381de237204ac5cf0ae6025201bc0371339047609780b28057151c25a85410055046608380b3800202ca03bc0771c09037e0068b56806700cc052816701bd0456006896b055e000447e4011802209ec31680768137009c04d41118b7a021c2e9410d85162c72015c50300ea04741f0802a821700340008d54820b041400682af05210416000820a82070034000831a8203169417f8ae481ff09b42a840fb801a355207bc00d0ed903be40980bb12e903ae0068eaa81d300340ee8ba11229038e4fd8bc713fd035e06c8cb4809b013458c8800818b0fe426085e680bf011c02f83d51a9902fe2e285c6817b003402540b3801a08c2057c00d0015027e006831a810718b42c18a9c80cf12644c540638b220bb414f406189361efa01bc1c500022372003c303000d007e2398ada801b000400640178b7e04ba006c017003e003405f8682803f00dc00b800d00c6027c00f8b7d0ed602bc7088923028a19fc030818b017a11740e8401f802e018c04f8037001a39745be876b015e007c7008923017a02c40c5859b08ba18ac2fa83f10c49018e0718037801a00dc36383c714d624cc4fa84a101ad01861fb83590cf500de00b800d0d06027c057800d002e1a0c04f8e5d01de00da02dc2dd05ca239201fca7501062a5200bc00d00b602cc03080bd01ee1b1c01f80fb0a96005c33f8cb908a62c3417486e909721fc47094017801a1b1c07d80bd078e27d449984a5002d018605984ab001a016c01b86c7007e018c03380fb01a6057c0e5800f13ea24cc426823b00c102f67548a28816700fc00686c701ee03ac07d854b1bee02f4535403f80b600dc006803f095a11e407b8423066e0d2406280b31c263aa458f8453172102ce1e38933109a2fc451480bb094e2f7a01fc05b01d239e4006839f01f6003407b85a701d61b1c72a87110e261bc4059803f0b6502ce34785a7078e24cc39b87351452064c24f845107e602ca074c03700b6003400f810d01ee03ec07585a701d2384c01f82e90c1d03a6499884d145202ec0c884510d2a1a3c359865714c103461f980d1097e03a207dce0114e503de70a8a4a81d7248c53540bd9a5227d45258a7307ce12fc354405b801a1a0a01bc05b006e02fc0754037806e03ac02b805b08f202f40068e150cfe167407b821d033e3aa409c845307e6129463540f7817a003433f800f037e003405e8e131a1a38442c58164806f03ac02b805b08f202f400683ed1c2238547458037069203dc7548e1308a60fcc700819f198604dc25c854b130500de02b803681ef0cdc1a48ea908a6129c07b40eb817a038e006812c81c30fb4256818e819b29ec53489ff0f7e29f205ec00d017a03344998a29001a29cc53b800d002e126453040bd80b602f40068933043a336205ec00d1266213405e83c714ee035e00b8a72817b1274530405b80b602f4006892281a3166425f8d3515da17d202dc0bd001a3a2c2cc8b0b00b60aec498890d169a24b205ec00d14d6003449980bd001a29dc00688c305d616445398d290a96034404f8471015e21342518e4b188a0b3a068c00d19b102f600683c71266) (ReplayFast.packedGroup 6 0x6c0198e050426025c098403380ea059c0988052803f002c1a48df50a9a007c1f68b17029a031c06680330261002e1a4800b08e6007c0138633036e150452b873d080601440bf400b801a017429e800b016615d44e38dd7001a1c5c02e854100560d242588477127a034c06a81ab036e0f1c02683f1058e1bfc1c88cb7091e04ec6318e0e80bb15d401583490962013c6eb89c7016611dc49e80d3031a06ac39e83f101920e0c246839101aa01341e382c680a303742588e1f00461cf403b404f80860082023c00101ed010600080ea807b151c0c44039818202ca016c0cf18ed005e1368016805700040a140298a96040a013c0bf003d009602580208047084c13c8d230261008600080b6802f19f405940058056181a001c0b300ae057400b8003000a07e40df8595016e027c1838cf08007008c0a88003002e2eac55080050232170c2ca80b303f201fc0df80b701be04f404f804307ce00b401080f71c8201d456640238046000c00b8aa1000a2dbc0788119004a17ec57185930b2a07e401c8b1d16ce028c58a80ed15f5008e001801717562a840028b6f01e20464014803d15ce165400680410046012c013815d02be0a641588c29125900f600b8acd004a17f46af81510bc200840468ba3073e2b045d34029802e2b9c0598029007a008c020c5930b2a03ea011c0410b2600342ca81230006005c0028b6f00460a5c0fc83f3037e056c08140418b263794514403d8052000c00b8bab000a170c2c985890b2a01fc0828153027a037c0fc83e7037e03dc04f80751c823632014c0030b861654014807f01a100a62ca800d01f1009e2298120800b009c0068caf000a005c2e4823d000602cc2e18595016e0144025807f00850016013800d00520012016c593020a16242ca8d8d016d001665780170ade1724104800480531724657856f0412002a013c00d0362078a012c119023500166768bb316d208845cd400386f2000c07380b2800700a400185c3007a005c2e5836506f20fb405484f7004a009c0208005175e2f941248017175e024409783dd17fd001600b802d17462f545eb809104920f6c21780048083005c5cf805d012217c2016c017005a2eb45f1809104920f6c097402d802e00b402785fb0cf205a45d2824900822fa2016c0170122021c5d28079085e04845734027802e2a845548aa515662aac55b8249085e011c1ed81690242352c0878a8d011601e454440038052000c0138aa5156e175455d4027807a0dbc012836506f200b465e8087009e17ec33c805d011e095c020802717b100b61b285710ad60de4221803d06de009409a802d012202aa016c017175e02bc4e34003807a005c2e48003048608f41de8cbd026a15ac014803d002e0d9402f802d024a02440938bb2805b350c6e58cae80070e7c2e18029007a172c2b9856d0b9200b404a820506de0d941bc8025000605d404d40038ae215ac22180170b26000c5d18ba5175a2ebc5d983dd085e280c12640038122013c2fd85fd0cf2357c02e808f049201045b2809100da2b640018cbd026a06e2020c3df025d00b62b780290b9200b40a38cbd076600f41b283790082005c5d9830717a10106012856f0b92082466281270226092c020411395522aac54b851d15350106043804f0bf635b433c805d00822f945bb83df0251010602083dd0225049e00b8ba3174a2d5428e8b6e810f005c04880871599049601e836f06ca0de401280ab809e17ec33c8127011f2fa45fc8bdb02d22ffa016c2190052164c082803d07c2005c1b7836506f2009402f802d024e2eca02fc127157500b6048804f0bf619e402e802d16ba2d7c5b1816916c901765db8bbb178a05a45e5402d81221624124812f005a2e341ed8b94805b024402786030cb217f416585fb0c8e088402e825d034e052c0e482df114d00a601e836f004a0d940bd8029005a0fb404d8091009e17f46b68d5f011e02441cf806d015609241858b3b158a0edc02f8b3e81572edc5dd8ad3076e2efc65f8c148137005c04d402d805a00a204dc6cd1525023e5ac830b164d00b60168027166d00b6013830b176d00a600b837906ca00f40128ba3174a2a845d68b2f173e2d5401380171746026c2fe82cd1abe17ec21086791ada023c09280470632164c2c48595073e0fb4574833f020a14540148cbd174e0f5402f831d071e093c12b845108a602ac4074029873e005c566802903022c52012c025155200b454b41358ade17240a3403d837e165406f81550079049e0578cec807b0f842ca80df016e027c3138698804f164c2ca80b701f60cec07b4025804e00945ae400397fe2e040018be4802f02cc0b1805703da07cc09a812700ae005c2ca803d01be05562a5809e802f060c00b80b102a9049e2e585c308f2049c27b41638166015c0f681f30b2a027c06f81790a9600f20aec59501bd055617885930b2a03a407d8681027901462ca8e92807b2da45c28abb17a20464012803d00a104d60fb80b308e204d20a9c595016d04d66ec8a58826309e448440d1808603aa002c0d1000900260688008825f0344150412981a21c2a089c0d10225043e0688d4c821b04a41a481b71c090346006810d01a20aec000871e821b0ad4068c0d1055e00043944107800e0452068c00d0e55024e136801880870034021800101f604f422e81050016))) (q (q (ReplayFast.packedGroup 6 0xcdc02180010fae22a4081401780b6002403d4003802e000c013801b0042040c280802d037e0b9c4b0402d8012021403d8103002e000c013801b0042163414f813d0bee037c0348d8f0081000e00b8002804f0184015401780360b9c00b80210056006c016810b09322fdc36e8026805b002401c402781be37c4081401b80120004018400982920022009c71708960fe403b8e5100e90026004812d001212bc0b78009003609b4009401b80120b6c11c80f5002700b400240098056006c004862d0b061842004c04b000600240238057097a0e1c6d981028013000c00d802100c2009c0258547001201541c3803b090a10f403886d3000e10a46818013022a2c6c0a281bf01620a1c10380048013012c2a380210a06163425e8e03005e0164003806d07ea00240fd8d2b1d1a2b3c0334009897a03cc16d82f104c209cc39685a5001100be70183f90b4601f438886d1022e18f429740278042006c2c682110c5a03cc014826d04e60bc40028df905ca056200dc01b004b0004002401b804a177c00d805500c204ec6fc802719fe019405c804a804b04ec010858d001a0174002803f0096140c001804b092e12f400485a504c6009470185471c9a1b8c38880590d46001c722806c804b015c1c385e7005e0fd403b8007004900fe345805d000a04ec010858d05e20b9401f405d801a04ec049805d092e12f402580091bba1c443518e451b2a017c032c387092233844ed810700e1000e2ef800280bf0164003806c80bb373c0a48179192d011602f804100ba0bac006806504c6019a01ec03d01420112030c49709360152007c0df000a1f5c02186ff196e00a4007402f8b46031200fc58f00d5001600280de801f0034620804e800b00ac00f8029001e012c00283c7058a1c44017803396f6040a007c005078e0a7c01580210a8e10f41c3800f00b9007e24c849b00660132007c5411075001602d800500ba00ac0108061003e0134025800f0ec10016010805b003e0014025406180ba0084030801f0096003c281800700de0394015406180ba00ac1e3849b058a1c44081854b00c22dec017804a80770e1c2608088800b001403c40338016017200fc0df00f200cc00f83830076020a019c7110052310405c804e803f00ac2dc86a319c201bc003804d092604ec00f8032805f0bc417b8c4100a600bc0274095826602ca045c52f0d8219ca03ec4bf0115010e021807c80e70abc0884043801600340398d3f008501ce02184a71a6d010e0008172806300c4021404180ba071402f40159ac20052008c02300e60ee400e8041014a0042028c2af0089012e006804b055e00040c4400980120142016c009005900c60048030812300244c54037801200da047c0090255023600480ee81170024071405b8012016a009c009002501f6004807c810f002407e40818012088a03fc0090f7101ee0048e4080f300245f840778012294a03ac009130101c60048a4480df002448a406d8012278a033c00912c9017e004889480bb002447b40598012279202bc00913fd015600489f280a70024472404f80122372026c009120d012e00489a6808f002453840458012254a021c00910d900f60048812804b002451a400f807a037a004c021001a02cc021804b08f230d4006800f0096010c059819f08f2015c3208e8f137a032c0858025008e02b400480e8808312c4553402580ea15041f6807b19aa1204288839c801f02f402180b308f20132004c00d0012341c01240098b32003c0df804f016a02c4000842b0042011c07d80df013e014c697854b032a0cec0848c610132091c0408dfd008a0f44004400f809e02d40588001001e341c015804100a7011c07d809f07ea036a027c00d004a067c02740519352269c7018964805b09f4059802d043a03ea016c0b308f200b402880b3033e014c0a48c9680a709f401080f7067602cc2c68057094a067c09c80b1005605141b8860a80a309f4059821d01f600343dc82e5005a02cc01082af12a6019c0cf827d0b1a1bfc38286671a0635cc09d8ae1192e02c407b833b028a00aa024c499005500c60068dc0805b00b4059802104fa0b9401884af033e05240b640318056033c07d80cb016212bc0cf82030b1a0fd424c87051a06016407b86070092066a016c27d01660034010858d00621ee406f8479005a03ec0158499058a1c445bd809e809b067c257864100ae032c2208137198605f41f68430807f125c25e8ae50dfe157c67f8cba807701bc54e40338422020c31680f319be1132013c59118a1007e03a821117da06ec0e98e0d0031000e00185dc8037000c666400b816612c41a4847703560fc449e80b101aa006c080800b005600342ba87ef01a2375c013801f007600cc4a985ab138100ee40985ab107100ce09f82af1302265425d81910185009e6eb87ef005604f440088e511ba245401f803a803f002c00d893d01aa003406888970016040400d893d01aa0d2406880b71bae1fbc258847703560fc41328a850205006e0808229004d002e005801f00360d244f684b1032e104c2c0840300662a9c026807503ca014a026ce0504261a6a019c4b100e205240b8401b8692002c00f80c701b2006c02a80d7003a00cc03a8053072a085c02489e88067002c2588349003e27b400d80d9018e0f2c10d810c803703641a489ed0962) (ReplayFast.packedGroup 4 0xb4000858f001e00560068003002a09f407d801504fa037c00a827d002e00642c882af003a1264048401d8dfe32dc3a981028033014400ac01500060004029401580020134024804f01be005c50082c50e2200a40ab4013817601ca008c2dd1add0026029800d00a1001600a8009000a084429f802100860044582823f037e00d401181bb1c1a007431680a50206194c03c8068802300540098009000a004410880ff0466192c0bc827b029e060c30f85ed023900560098009000a00441088bed065205e42a8818303e2029c08e40138d160012008c2110a7e00642c181ff028200541ca8010800b003402580e1005e001c01085030b1a00240218001000a01e469b80630dfe1c141908cb7004e004c015402f801200bc0008078805f003407080210096140c2c6800900860a7c37f82c9064232dc1e785470a5e07ec00080051a6e34fc01782f101e604ec1848668805f1c04081402d8002013200dc003001a006c13e87d700860abc010803700d2040a013c56504c21584045401b8002001c500800e800f001c005801b11de0cdc0108103000201ec45480950085006e000800700f6006c058800b08d20ffc013833702c204f406f8103004201ec1e3829f0bee01142a58be6804f008408188a9013a010a00dc00708d20ffc32184d50042)) (q (ReplayFast.packedGroup 3 0x140038001012a0182000c02b001a00040038003004216340088008801b000400940078002001c17d8005001600842c6800d0062044407b8307006e047a003c0050102010c01580210b1a003c0038cdd000203a2002c025001a008400b8043055e0014043858d05920f6400a802a802f003c6ef80b2802b01fc01e4013801e001c074400b8016003e0708015001e0b942c8827d0086042c00b8019000a0b2415783d70026023a00cc0170216005400782e50b2209f4021800d055e0234382865f011e024400d8029003e03a200bc00f002e00341578036802f003c2c8801505ca010c00282c50e22003403f8032801f) (ReplayFast.packedGroup 0 0x7800b0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26595 : (runProg 6 (evenMask 217) (s26595,get4 s26595 0) p26595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u119 := (R (R (R (R (R Z2876 u87 87) u103 103) u115 115) u120 120) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4950 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5753 u109 109),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z6708 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u7 Z305 7),Z5225,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1291 28),Z5886,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2300,Z7600,Z2300,Z2300⟩,Z3661⟩,⟨⟨Z535,(R Z5377 u115 115),Z535,Z535⟩,⟨(R u79 Z1591 79),Z6208,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5479 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1866 100),Z6438,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2961 121),(R Z4808 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5772 u124 124),Z1077,Z1077⟩,⟨Z2183,Z6853,Z2183,Z2183⟩,Z3441⟩,⟨⟨(R u1 Z404 1),Z5273,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,Z5986,Z1384,Z1384⟩,⟨(R u62 Z2362 62),Z7788,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3733⟩,⟨⟨(R u28 Z562 28),(R (R Z5395 u109 109) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1678 1),Z6276,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2634 u52 52),Z4285⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5500 u115 115) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,(R u63 (R u57 Z3029 57) 63),(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5033 u109 109) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5797 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2225,Z7059,Z2225,Z2225⟩,Z3501⟩,⟨⟨Z469,(R (R Z5298 u114 114) u115 115),Z469,Z469⟩,⟨(R u28 (R Z1418 u20 20) 28),Z6040,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,(R u63 Z2413 63),Z3780⟩,⟨⟨(R Z620 u15 15),Z5420,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1735 u36 36),Z6328,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u126 Z2818 126),Z4741⟩,⟨⟨Z871,(R Z5557 u124 124),Z871,Z871⟩,⟨Z1966,Z6580,Z1966,Z1966⟩,(R u126 Z3198 126),(R Z4884 u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5200 u109 109),Z247,Z247⟩,⟨Z1235,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1235,Z1235⟩,⟨Z2258,Z7296,Z2258,Z2258⟩,Z3568⟩,⟨⟨Z488,(R Z5335 u115 115),Z488,Z488⟩,⟨(R u62 Z1509 62),Z6112,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2485,Z3829⟩,⟨⟨Z678,Z5460,Z678,Z678⟩,⟨(R u100 Z1848 100),Z6382,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2941 57),Z4789⟩,⟨⟨(R u84 Z945 84),(R Z5714 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,Z6636,Z2030,Z2030⟩,Z3317,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4958 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,Z5757,Z1047,Z1047⟩,⟨Z2138,Z6731,Z2138,Z2138⟩,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z5230 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1313,Z5954,Z1313,Z1313⟩,⟨Z2310,(R Z7659 u119 119),Z2310,Z2310⟩,Z3677⟩,⟨⟨Z547,(R Z5382 u109 109),Z547,Z547⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6224,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2518 57),Z3878⟩,⟨⟨(R u79 Z754 79),(R Z5484 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z6452,Z1885,Z1885⟩,Z2965,Z4816⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5009 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1084,(R (R Z5777 u114 114) u124 124),Z1084,Z1084⟩,⟨Z2188,Z6869,Z2188,Z2188⟩,Z3447⟩,⟨⟨(R u65 Z422 65),Z5278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u92 92),Z5998,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2368 62),(R Z7795 u119 119),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3739⟩,⟨⟨(R u28 Z566 28),(R Z5400 u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1695 65),Z6296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2731,(R Z4307 u124 124)⟩,⟨⟨(R u1 Z819 1),(R (R Z5506 u120 120) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,(R u57 Z3033 57),(R Z4868 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5040 u124 124),Z141,Z141⟩,⟨(R u7 Z1137 7),(R (R Z5804 u114 114) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2239,(R Z7144 u119 119),Z2239,Z2239⟩,Z3519⟩,⟨⟨Z476,(R (R Z5310 u120 120) u124 124),Z476,Z476⟩,⟨Z1459,Z6052,Z1459,Z1459⟩,Z2454,Z3786⟩,⟨⟨(R u79 Z628 79),Z5424,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u100 Z1749 100),Z6336,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2828,Z4768⟩,⟨⟨(R Z885 u20 20),(R (R Z5564 u109 109) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1974,Z6589,Z1974,Z1974⟩,(R u126 Z3204 126),(R (R Z4889 u114 114) u115 115)⟩⟩,⟨⟨⟨Z268,Z5204,Z268,Z268⟩,⟨Z1256,(R (R (R Z5835 u109 109) u120 120) u124 124),Z1256,Z1256⟩,⟨(R u100 Z2270 100),Z7441,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3591⟩,⟨⟨Z493,Z5364,Z493,Z493⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6136,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2491,Z3837⟩,⟨⟨Z689,(R Z5465 u109 109),Z689,Z689⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6398 u119 119),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R u57 Z2948 57) u61 61),(R Z4793 u114 114)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5726 u109 109) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2046,(R Z6650 u119 119),Z2046,Z2046⟩,Z3321,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4962,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z5762 u109 109) u114 114),Z1058,Z1058⟩,⟨Z2151,Z6756,Z2151,Z2151⟩,Z3384⟩,⟨⟨(R u7 Z340 7),(R Z5263 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1339 u94 94),Z5968,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2319 u61 61),Z7773,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3710⟩,⟨⟨(R u28 Z552 28),Z5386,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 Z1620 32),Z6244,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u121 Z2551 121),Z3882⟩,⟨⟨(R u32 Z774 32),Z5490,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1895,Z6472,Z1895,Z1895⟩,(R u62 (R u57 Z2972 57) 62),(R Z4823 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5015 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1101 u54 54),(R Z5783 u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2196,Z6912,Z2196,Z2196⟩,Z3456⟩,⟨⟨Z440,(R Z5283 u124 124),Z440,Z440⟩,⟨(R u28 Z1398 28),Z6012,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2391 126),Z3756⟩,⟨⟨Z594,(R (R Z5405 u114 114) u120 120),Z594,Z594⟩,⟨(R u65 Z1703 65),Z6308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2743 u54 54) u61 61),(R Z4583 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5540 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1950 u54 54),Z6524,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u28 Z3081 28),(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5049 u115 115) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R Z5812 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z7223,Z2243,Z2243⟩,Z3530⟩,⟨⟨Z480,(R Z5319 u109 109),Z480,Z480⟩,⟨(R Z1470 u61 61),Z6065,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2463,Z3803⟩,⟨⟨Z652,(R Z5428 u120 120),Z652,Z652⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,Z2888,Z4775⟩,⟨⟨(R u84 Z901 84),(R (R Z5579 u115 115) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1984 7),(R Z6598 u119 119),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z3228 63),(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨Z291,Z5212,Z291,Z291⟩,⟨(R u121 Z1271 121),(R (R Z5850 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2277 100),(R Z7460 u119 119),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3619⟩,⟨⟨Z517,(R Z5368 u115 115),Z517,Z517⟩,⟨Z1553,Z6176,Z1553,Z1553⟩,Z2499,Z3860⟩,⟨⟨(R Z703 u94 94),Z5469,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1857 100),Z6408,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2952 121),(R Z4797 u124 124)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5730 u109 109) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R Z6672 u119 119),Z2083,Z2083⟩,Z3325,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5766 u109 109) u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2162,Z6784,Z2162,Z2162⟩,Z3422⟩,⟨⟨(R u7 Z344 7),(R Z5269 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1346 28),Z5976,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2354 62),Z7779,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3719⟩,⟨⟨(R u28 Z556 28),(R (R Z5391 u109 109) u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1663 1),Z6260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2582 u52 52) u54 54),(R Z4041 u124 124)⟩,⟨⟨(R u79 Z785 79),(R Z5495 u114 114),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z6489 u119 119),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u63 (R u57 Z3019 57) 63),Z4859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5027 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5791 u109 109) u115 115),Z1108,Z1108⟩,⟨Z2219,Z6943,Z2219,Z2219⟩,Z3472⟩,⟨⟨Z456,(R (R Z5289 u109 109) u120 120),Z456,Z456⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6020,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2401,Z3763⟩,⟨⟨(R Z598 u92 92),(R (R Z5410 u115 115) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1720,Z6320,Z1720,Z1720⟩,Z2770,Z4734⟩,⟨⟨(R u65 Z849 65),(R Z5545 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,(R u62 Z3193 62),(R Z4879 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5194,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5821 u109 109) u124 124),Z1182,Z1182⟩,⟨Z2249,(R Z7264 u119 119),Z2249,Z2249⟩,Z3550⟩,⟨⟨Z484,Z5323,Z484,Z484⟩,⟨(R Z1497 u94 94),Z6090,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2477 u64 64),Z3823⟩,⟨⟨Z657,(R Z5456 u109 109),Z657,Z657⟩,⟨(R u100 Z1793 100),Z6366,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4782 u124 124)⟩,⟨⟨Z917,(R Z5709 u109 109),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6618,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4922⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5216 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R (R Z5864 u115 115) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2286 100),(R Z7538 u119 119),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3642⟩,⟨⟨Z523,Z5373,Z523,Z523⟩,⟨(R u32 Z1558 32),Z6188,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2504,Z3864⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5475 u114 114),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6424,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2956 121),Z4804⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R Z5744 u115 115) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2095 57),(R Z6698 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341,(R Z4946 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4952,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,Z5754,Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u7 Z309 7),(R Z5227 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1300 28),Z5898,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2304,Z7601,Z2304,Z2304⟩,Z3663⟩,⟨⟨(R u79 Z538 79),Z5378,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6212,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R u57 Z2512 57),Z3875⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5481 u109 109),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,(R u121 Z2962 121),Z4809⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5005,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,(R (R Z5774 u114 114) u115 115),Z1078,Z1078⟩,⟨Z2185,(R Z6855 u119 119),Z2185,Z2185⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R Z5274 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u92 92),Z5988,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2364 62),(R Z7790 u119 119),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3735⟩,⟨⟨(R u28 Z563 28),(R Z5397 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2635 u52 52),Z4297⟩,⟨⟨Z811,(R (R Z5501 u115 115) u124 124),Z811,Z811⟩,⟨Z1928,Z6502,Z1928,Z1928⟩,(R u63 (R u57 Z3030 57) 63),Z4864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5034 u109 109) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5799 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2236,Z7071,Z2236,Z2236⟩,Z3503⟩,⟨⟨Z470,(R (R Z5301 u114 114) u124 124),Z470,Z470⟩,⟨Z1447,Z6041,Z1447,Z1447⟩,(R Z2423 u15 15),Z3782⟩,⟨⟨(R Z621 u15 15),Z5421,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u100 Z1739 100),Z6330,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2821 u114 114) u120 120),(R Z4743 u109 109)⟩,⟨⟨Z873,(R Z5559 u109 109),Z873,Z873⟩,⟨Z1971,Z6584,Z1971,Z1971⟩,(R u126 Z3200 126),Z4885⟩⟩,⟨⟨⟨Z262,Z5201,Z262,Z262⟩,⟨(R u57 Z1239 57),(R (R Z5828 u109 109) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z7298,Z2261,Z2261⟩,Z3570⟩,⟨⟨Z490,Z5336,Z490,Z490⟩,⟨(R u62 Z1510 62),Z6116,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2486,Z3830⟩,⟨⟨Z679,(R Z5461 u120 120),Z679,Z679⟩,⟨(R u100 Z1849 100),Z6386,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2945 57),Z4790⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R Z5715 u124 124),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨Z2033,Z6638,Z2033,Z2033⟩,Z3318,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4959,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5758 u120 120),Z1049,Z1049⟩,⟨Z2145,Z6733,Z2145,Z2145⟩,Z3376⟩,⟨⟨(R u7 Z337 7),Z5231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,Z5956,Z1322,Z1322⟩,⟨Z2313,Z7702,Z2313,Z2313⟩,Z3689⟩,⟨⟨Z548,Z5383,Z548,Z548⟩,⟨(R u32 Z1614 32),(R Z6232 u119 119),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2521 57),Z3879⟩,⟨⟨Z758,(R (R Z5486 u109 109) u124 124),Z758,Z758⟩,⟨Z1888,Z6460,Z1888,Z1888⟩,(R u62 (R u57 Z2966 57) 62),Z4817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5010 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1087,(R Z5779 u115 115),Z1087,Z1087⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,Z3451⟩,⟨⟨(R u65 Z427 65),(R Z5279 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u92 92),Z6002,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2386 126),Z3750⟩,⟨⟨Z577,(R Z5401 u124 124),Z577,Z577⟩,⟨(R u65 Z1698 65),Z6300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,(R Z4363 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5534 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u54 54),Z6514,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z3034 57),Z4869⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5042 u114 114) u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,Z7193,Z2240,Z2240⟩,Z3524⟩,⟨⟨Z477,Z5316,Z477,Z477⟩,⟨Z1461,Z6056,Z1461,Z1461⟩,Z2455,Z3787⟩,⟨⟨Z631,(R Z5425 u114 114),Z631,Z631⟩,⟨(R u100 Z1753 100),Z6337,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2830 63),Z4769⟩,⟨⟨(R u84 Z891 84),(R (R Z5575 u114 114) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1975,Z6590,Z1975,Z1975⟩,(R u126 Z3205 126),(R (R Z4891 u114 114) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5205 u120 120),Z269,Z269⟩,⟨(R u121 Z1265 121),(R (R Z5841 u114 114) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,Z7456,Z2272,Z2272⟩,Z3595⟩,⟨⟨Z503,(R Z5365 u109 109),Z503,Z503⟩,⟨(R u62 Z1518 62),(R Z6168 u119 119),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2493,Z3854⟩,⟨⟨Z696,Z5466,Z696,Z696⟩,⟨(R u100 Z1853 100),(R Z6400 u119 119),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z2949 121),(R Z4794 u115 115)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5727 u109 109) u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2052 u36 36),(R Z6652 u119 119),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3322,(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4964 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R (R Z5763 u109 109) u115 115),Z1067,Z1067⟩,⟨Z2157,Z6760,Z2157,Z2157⟩,Z3385⟩,⟨⟨(R u7 Z341 7),Z5264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5970,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2320 u61 61),(R Z7775 u119 119),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3712⟩,⟨⟨Z553,(R Z5387 u120 120),Z553,Z553⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6248,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2556 u114 114) u115 115),Z3883⟩,⟨⟨(R u32 Z777 32),(R Z5491 u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1897,Z6476,Z1897,Z1897⟩,(R u126 (R u121 Z2997 121) 126),(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5016 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u54 54),(R Z5784 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2207,Z6923,Z2207,Z2207⟩,Z3458⟩,⟨⟨Z450,(R (R Z5286 u109 109) u114 114),Z450,Z450⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6014,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u126 Z2393 126),Z3759⟩,⟨⟨(R Z595 u92 92),(R (R Z5406 u114 114) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1704 65),Z6313,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2744 u54 54) u61 61),Z4595⟩,⟨⟨(R u65 Z843 65),Z5542,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z6530 u119 119),Z1951,Z1951⟩,(R (R Z3092 u52 52) u64 64),(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5052 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1146 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z7258,Z2245,Z2245⟩,Z3531⟩,⟨⟨Z481,Z5320,Z481,Z481⟩,⟨Z1487,Z6066,Z1487,Z1487⟩,Z2465,Z3805⟩,⟨⟨Z653,(R Z5429 u124 124),Z653,Z653⟩,⟨(R Z1787 u36 36),Z6352,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4776 u109 109)⟩,⟨⟨(R u84 Z902 84),(R Z5581 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1986 7),(R Z6600 u119 119),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z3229 63),(R Z4899 u124 124)⟩⟩,⟨⟨⟨Z292,Z5213,Z292,Z292⟩,⟨(R u121 Z1274 121),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2279 100),Z7531,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3620⟩,⟨⟨(R Z518 u15 15),Z5369,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1554 32),Z6178,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2501,Z3861⟩,⟨⟨(R Z704 u94 94),(R Z5470 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6416,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2953 121),Z4799⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5736 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2086 57),Z6674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4971 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u69 69),(R Z5768 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2166,Z6789,Z2166,Z2166⟩,Z3425⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨(R u28 Z1347 28),Z5978,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2356 62),(R Z7781 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3722⟩,⟨⟨Z557,(R (R Z5392 u109 109) u115 115),Z557,Z557⟩,⟨(R u1 Z1666 1),Z6264,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2585 u54 54),(R Z4043 u124 124)⟩,⟨⟨(R u79 Z788 79),(R (R Z5496 u114 114) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6490 u119 119),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u57 Z3020 57),(R Z4860 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5029 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5792 u109 109),Z1114,Z1114⟩,⟨Z2220,Z7006,Z2220,Z2220⟩,Z3488⟩,⟨⟨Z459,(R (R Z5290 u109 109) u124 124),Z459,Z459⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z6026 u119 119),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2402,Z3775⟩,⟨⟨Z599,(R Z5412 u120 120),Z599,Z599⟩,⟨Z1729,Z6322,Z1729,Z1729⟩,(R Z2771 u119 119),Z4735⟩,⟨⟨(R u65 Z856 65),(R Z5549 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1960,Z6574,Z1960,Z1960⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R Z4880 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5197,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 Z1197 32),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2252,Z7266,Z2252,Z2252⟩,Z3559⟩,⟨⟨Z485,(R Z5324 u120 120),Z485,Z485⟩,⟨(R Z1498 u94 94),Z6092,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2478 u64 64),Z3826⟩,⟨⟨Z663,Z5457,Z663,Z663⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z6368,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,(R u57 Z2933 57),Z4784⟩,⟨⟨(R Z938 u20 20),Z5710,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6626 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4923⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5218,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u124 124),Z7579,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3644⟩,⟨⟨(R u79 Z525 79),(R Z5374 u109 109),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6190,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2505,Z3866⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5476 u115 115),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1862 100),Z6428,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2957 121),(R Z4805 u109 109)⟩,⟨⟨Z1023,(R (R Z5745 u115 115) u124 124),Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R Z6700 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3351,(R Z4947 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4955,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5755 u114 114),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5228,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 Z1302 28),Z5906,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2306,Z7602,Z2306,Z2306⟩,Z3666⟩,⟨⟨(R Z543 u67 67),(R Z5379 u120 120),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6216,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u57 Z2515 57),Z3876⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5482 u109 109) u114 114),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1876,(R Z6446 u119 119),Z1876,Z1876⟩,(R u121 Z2963 121),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5006 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R Z5775 u114 114),Z1081,Z1081⟩,⟨Z2186,Z6857,Z2186,Z2186⟩,Z3445⟩,⟨⟨(R u65 Z418 65),(R Z5275 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u92 92),Z5994,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2365 62),Z7791,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3737⟩,⟨⟨Z564,(R Z5398 u115 115),Z564,Z564⟩,⟨(R u65 Z1692 65),(R Z6292 u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2636 u52 52),Z4299⟩,⟨⟨(R u1 Z814 1),(R Z5503 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6506,Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5036 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5800 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2237,Z7073,Z2237,Z2237⟩,Z3505⟩,⟨⟨Z472,(R (R Z5305 u115 115) u124 124),Z472,Z472⟩,⟨Z1450,Z6042,Z1450,Z1450⟩,(R u79 Z2434 79),Z3783⟩,⟨⟨(R Z623 u15 15),Z5422,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u100 Z1740 100),Z6332,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2826,(R Z4745 u114 114)⟩,⟨⟨Z882,(R (R Z5560 u109 109) u114 114),Z882,Z882⟩,⟨Z1972,Z6586,Z1972,Z1972⟩,(R u126 Z3201 126),(R Z4886 u120 120)⟩⟩,⟨⟨⟨Z265,(R Z5202 u114 114),Z265,Z265⟩,⟨(R u57 Z1242 57),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u36 36),Z7367,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3582⟩,⟨⟨Z491,(R Z5338 u124 124),Z491,Z491⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6120,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2487,Z3833⟩,⟨⟨Z680,(R Z5462 u124 124),Z680,Z680⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6390,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u57 Z2946 57),(R Z4791 u109 109)⟩,⟨⟨(R u84 Z997 84),(R Z5723 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2038,Z6642,Z2038,Z2038⟩,Z3319,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4960 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5759 u124 124),Z1054,Z1054⟩,⟨Z2147,Z6749,Z2147,Z2147⟩,Z3378⟩,⟨⟨(R u7 Z338 7),(R Z5233 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5958,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2316 u61 61),Z7769,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3707⟩,⟨⟨(R u28 Z549 28),(R Z5384 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6236,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u57 Z2522 57),Z3880⟩,⟨⟨(R u32 Z770 32),(R Z5488 u114 114),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1893,Z6466,Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),(R Z4820 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5013 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R (R Z5780 u115 115) u120 120),Z1088,Z1088⟩,⟨Z2190,Z6909,Z2190,Z2190⟩,Z3452⟩,⟨⟨(R u65 Z430 65),(R Z5280 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z6004,Z1393,Z1393⟩,(R u126 Z2388 126),Z3752⟩,⟨⟨Z579,(R (R Z5403 u114 114) u115 115),Z579,Z579⟩,⟨(R u65 Z1700 65),Z6304,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2740 u54 54) u61 61),Z4405⟩,⟨⟨(R u1 Z828 1),(R Z5537 u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1948 u54 54),Z6518,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u121 Z3060 121),(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5045 u114 114) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1141 7),(R Z5807 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z7198,Z2241,Z2241⟩,Z3527⟩,⟨⟨Z478,Z5317,Z478,Z478⟩,⟨Z1464,Z6058,Z1464,Z1464⟩,Z2459,Z3789⟩,⟨⟨(R u79 Z637 79),(R Z5426 u115 115),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1756,Z6340,Z1756,Z1756⟩,Z2831,Z4770⟩,⟨⟨(R u84 Z892 84),(R Z5577 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1976,Z6592,Z1976,Z1976⟩,(R u126 Z3207 126),(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨Z270,(R Z5206 u124 124),Z270,Z270⟩,⟨(R u121 Z1268 121),(R (R Z5845 u115 115) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2273 100),Z7457,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3596⟩,⟨⟨(R Z514 u15 15),Z5366,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u62 Z1519 62),Z6172,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2497,Z3858⟩,⟨⟨(R Z701 u94 94),(R Z5467 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6404,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2950 121),Z4795⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5728 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u100 Z2067 100),Z6654,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3323,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4968,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5764 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2159,Z6761,Z2159,Z2159⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R Z5266 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5972,Z1341,Z1341⟩,⟨Z2348,Z7777,Z2348,Z2348⟩,Z3713⟩,⟨⟨(R u28 Z554 28),(R Z5388 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6250,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2570,Z3884⟩,⟨⟨(R u32 Z778 32),(R Z5492 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1903,Z6482,Z1903,Z1903⟩,(R u126 (R u121 Z2998 121) 126),(R Z4853 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5018 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5786 u120 120) u124 124),Z1103,Z1103⟩,⟨Z2210,Z6935,Z2210,Z2210⟩,Z3469⟩,⟨⟨Z452,(R (R Z5287 u109 109) u115 115),Z452,Z452⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6016,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2394 126),Z3760⟩,⟨⟨(R Z596 u92 92),(R Z5408 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,Z6316,Z1706,Z1706⟩,(R Z2766 u119 119),(R (R Z4685 u114 114) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5543 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1953,(R Z6532 u119 119),Z1953,Z1953⟩,(R u126 (R u121 Z3155 121) 126),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5054 u120 120) u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1148 7),(R (R Z5817 u109 109) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z7261,Z2246,Z2246⟩,Z3534⟩,⟨⟨Z482,(R Z5321 u114 114),Z482,Z482⟩,⟨(R Z1495 u94 94),Z6068,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2472,Z3806⟩,⟨⟨Z654,Z5454,Z654,Z654⟩,⟨(R Z1788 u36 36),Z6358,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4777⟩,⟨⟨(R u84 Z904 84),(R Z5582 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1990 7),Z6602,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z3231 63),(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5214 u109 109),Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5858 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,Z7534,Z2281,Z2281⟩,Z3632⟩,⟨⟨(R Z519 u15 15),(R Z5370 u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 Z1555 32),Z6180,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2502,Z3862⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5471 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1859 100),Z6420,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2954 121),Z4802⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5741 u114 114) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u57 Z2089 57),Z6680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333,(R Z4944 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4975,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5769 u115 115),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2175,Z6790,Z2175,Z2175⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R Z5271 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1349 28),Z5980,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2358 62),(R Z7786 u119 119),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3725⟩,⟨⟨(R u28 Z558 28),(R Z5393 u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1672 1),Z6268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2586 u52 52) u54 54),(R Z4221 u109 109)⟩,⟨⟨(R u79 Z791 79),(R (R Z5497 u114 114) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z6492 u119 119),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u57 Z3021 57),Z4861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5030 u109 109) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R Z5794 u109 109) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,(R Z7008 u119 119),Z2222,Z2222⟩,Z3489⟩,⟨⟨Z460,(R Z5295 u120 120),Z460,Z460⟩,⟨(R u28 Z1410 28),(R Z6028 u119 119),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u63 Z2404 63),Z3776⟩,⟨⟨Z606,(R Z5413 u124 124),Z606,Z606⟩,⟨Z1732,Z6324,Z1732,Z1732⟩,(R u126 Z2806 126),Z4736⟩,⟨⟨Z859,(R Z5551 u109 109),Z859,Z859⟩,⟨Z1963,Z6576,Z1963,Z1963⟩,(R u126 Z3195 126),(R (R Z4881 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5198,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z5824 u109 109) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z7267,Z2254,Z2254⟩,Z3560⟩,⟨⟨Z486,(R Z5325 u124 124),Z486,Z486⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z6100 u119 119),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R Z2480 u64 64),Z3827⟩,⟨⟨Z675,(R Z5458 u114 114),Z675,Z675⟩,⟨(R u100 Z1846 100),Z6370,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2939 57),Z4785⟩,⟨⟨(R Z940 u20 20),(R Z5711 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6628 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4926⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5220 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1288,(R (R Z5869 u120 120) u124 124),Z1288,Z1288⟩,⟨Z2296,Z7597,Z2296,Z2296⟩,Z3645⟩,⟨⟨(R u79 Z526 79),Z5375,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6192,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2506,Z3868⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5477,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6432,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2959 121),Z4806⟩,⟨⟨Z1025,(R Z5748 u124 124),Z1025,Z1025⟩,⟨(R u57 Z2099 57),(R Z6705 u119 119),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3352,Z4948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4956,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5756 u115 115),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z6726,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),(R Z5229 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1305,Z5918,Z1305,Z1305⟩,⟨Z2308,(R Z7604 u119 119),Z2308,Z2308⟩,Z3672⟩,⟨⟨Z546,(R Z5380 u124 124),Z546,Z546⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6220,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2516 57),Z3877⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5483 u109 109) u115 115),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1879,(R Z6448 u119 119),Z1879,Z1879⟩,(R u121 Z2964 121),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5007 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5776 u114 114) u120 120),Z1082,Z1082⟩,⟨Z2187,Z6858,Z2187,Z2187⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z5277 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u92 92),Z5996,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2367 62),(R Z7793 u119 119),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3738⟩,⟨⟨(R u28 Z565 28),Z5399,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1694 65),Z6294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2637 u52 52),(R Z4305 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5504 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1935,Z6510,Z1935,Z1935⟩,(R u57 Z3032 57),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5037 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,Z7142,Z2238,Z2238⟩,Z3517⟩,⟨⟨Z473,(R Z5308 u124 124),Z473,Z473⟩,⟨Z1455,Z6044,Z1455,Z1455⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3784⟩,⟨⟨(R Z625 u15 15),(R Z5423 u109 109),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1743,Z6334,Z1743,Z1743⟩,(R u63 Z2827 63),(R Z4749 u124 124)⟩,⟨⟨Z884,(R Z5562 u109 109),Z884,Z884⟩,⟨Z1973,Z6588,Z1973,Z1973⟩,(R u126 Z3202 126),(R Z4887 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5203 u115 115),Z267,Z267⟩,⟨(R u57 Z1248 57),(R (R Z5833 u109 109) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,(R Z7369 u119 119),Z2269,Z2269⟩,Z3589⟩,⟨⟨Z492,Z5363,Z492,Z492⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6126,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2488,Z3835⟩,⟨⟨Z683,Z5464,Z683,Z683⟩,⟨(R u100 Z1851 100),Z6392,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2947 57),Z4792⟩,⟨⟨(R u84 Z999 84),(R Z5725 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2044,Z6644,Z2044,Z2044⟩,Z3320,(R Z4932 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4961 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(R Z5761 u109 109),Z1056,Z1056⟩,⟨Z2149,Z6755,Z2149,Z2149⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R Z5260 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5964,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2318 u61 61),Z7772,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3708⟩,⟨⟨Z551,(R Z5385 u115 115),Z551,Z551⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6240,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R u121 Z2550 121),Z3881⟩,⟨⟨Z771,(R Z5489 u115 115),Z771,Z771⟩,⟨Z1894,Z6468,Z1894,Z1894⟩,(R u62 (R u57 Z2971 57) 62),(R Z4821 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u54 54),(R (R Z5781 u115 115) u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2194,Z6911,Z2194,Z2194⟩,Z3454⟩,⟨⟨Z436,Z5281,Z436,Z436⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6008,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2390 126),Z3754⟩,⟨⟨(R Z593 u92 92),(R Z5404 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1701 65),Z6306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4581 u124 124)⟩,⟨⟨(R u1 Z830 1),Z5538,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1949 u54 54),Z6522,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4871 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5047 u115 115),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R (R Z5809 u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z7199,Z2242,Z2242⟩,Z3528⟩,⟨⟨Z479,Z5318,Z479,Z479⟩,⟨(R Z1469 u61 61),Z6060,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2461,Z3801⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5427,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1763 u114 114),(R Z6348 u119 119),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 Z2836 63),Z4774⟩,⟨⟨Z895,(R (R Z5578 u115 115) u120 120),Z895,Z895⟩,⟨(R u7 Z1981 7),(R Z6597 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R Z3210 u94 94) 126),(R Z4894 u115 115)⟩⟩,⟨⟨⟨Z290,Z5208,Z290,Z290⟩,⟨(R u121 Z1270 121),(R Z5848 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,Z7458,Z2275,Z2275⟩,Z3615⟩,⟨⟨(R Z515 u15 15),(R Z5367 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u62 Z1520 62),Z6174,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2498,Z3859⟩,⟨⟨(R Z702 u94 94),(R Z5468 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6406,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2951 121),(R Z4796 u120 120)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5729 u109 109) u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6664,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3324,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4969,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5765 u109 109) u120 120),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2161,Z6770,Z2161,Z2161⟩,Z3388⟩,⟨⟨(R u7 Z343 7),Z5268,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1343 28),Z5974,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 Z2351 62),Z7778,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3716⟩,⟨⟨Z555,(R Z5390 u109 109),Z555,Z555⟩,⟨Z1659,Z6252,Z1659,Z1659⟩,(R (R Z2581 u52 52) u54 54),Z3885⟩,⟨⟨(R Z780 u15 15),(R (R Z5494 u114 114) u115 115),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6484,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,Z3018,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5019 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5790 u109 109) u114 114),Z1105,Z1105⟩,⟨Z2212,Z6937,Z2212,Z2212⟩,Z3471⟩,⟨⟨Z453,(R Z5288 u109 109),Z453,Z453⟩,⟨(R u28 Z1404 28),Z6018,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2396 u109 109),Z3762⟩,⟨⟨(R Z597 u92 92),(R (R Z5409 u115 115) u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,(R Z2767 u119 119),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R u65 Z847 65),Z5544,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z6570,Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4877 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5193,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1149 7),(R (R Z5818 u109 109) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z7262,Z2248,Z2248⟩,Z3545⟩,⟨⟨Z483,(R Z5322 u115 115),Z483,Z483⟩,⟨(R Z1496 u94 94),Z6076,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2475 u64 64),Z3809⟩,⟨⟨Z656,Z5455,Z656,Z656⟩,⟨Z1791,Z6360,Z1791,Z1791⟩,(R (R Z2902 u54 54) u64 64),(R Z4778 u114 114)⟩,⟨⟨(R Z915 u114 114),(R (R Z5584 u120 120) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1992 7),Z6614,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4921⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5215,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2283 100),Z7535,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3633⟩,⟨⟨Z522,(R Z5371 u124 124),Z522,Z522⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6184,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2503,Z3863⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5474,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6422,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2955 121),Z4803⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5743 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2091 57),(R Z6688 u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3335,Z4945⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4977 u124 124),Z35,Z35⟩,⟨Z1076,(R Z5771 u120 120),Z1076,Z1076⟩,⟨Z2180,Z6852,Z2180,Z2180⟩,Z3428⟩,⟨⟨(R u1 Z398 1),(R Z5272 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5984,Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z7787,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3729⟩,⟨⟨(R u28 Z560 28),(R (R Z5394 u109 109) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1677 1),Z6272,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2632,Z4255⟩,⟨⟨Z797,(R Z5499 u115 115),Z797,Z797⟩,⟨Z1924,Z6498,Z1924,Z1924⟩,(R u57 Z3022 57),(R Z4862 u114 114)⟩⟩,⟨⟨⟨Z87,(R (R Z5031 u109 109) u115 115),Z87,Z87⟩,⟨(R Z1126 u94 94),(R Z5796 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,Z3498⟩,⟨⟨Z467,(R Z5296 u124 124),Z467,Z467⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6036,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u63 Z2407 63),Z3778⟩,⟨⟨Z609,(R (R Z5415 u120 120) u124 124),Z609,Z609⟩,⟨(R Z1734 u36 36),Z6326,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2807 126),Z4737⟩,⟨⟨Z864,Z5552,Z864,Z864⟩,⟨Z1965,Z6578,Z1965,Z1965⟩,(R u126 Z3197 126),(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5199,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R Z5825 u109 109) u114 114) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,⟨Z2255,Z7278,Z2255,Z2255⟩,Z3566⟩,⟨⟨Z487,Z5330,Z487,Z487⟩,⟨(R u62 Z1507 62),Z6104,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2482,Z3828⟩,⟨⟨Z676,(R Z5459 u115 115),Z676,Z676⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6374,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z2940 57),Z4788⟩,⟨⟨(R Z942 u20 20),(R Z5712 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),Z6632,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z4927⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5224,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z1290 28),Z5878,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2297,Z7598,Z2297,Z2297⟩,Z3649⟩,⟨⟨Z529,(R Z5376 u114 114),Z529,Z529⟩,⟨(R u63 Z1566 63),Z6200,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2507,Z3873⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5478 u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6434,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2960 121),(R Z4807 u114 114)⟩,⟨⟨Z1027,(R (R Z5750 u120 120) u124 124),Z1027,Z1027⟩,⟨(R u121 Z2112 121),(R Z6706 u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353,(R Z4949 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26595 ok26595)
