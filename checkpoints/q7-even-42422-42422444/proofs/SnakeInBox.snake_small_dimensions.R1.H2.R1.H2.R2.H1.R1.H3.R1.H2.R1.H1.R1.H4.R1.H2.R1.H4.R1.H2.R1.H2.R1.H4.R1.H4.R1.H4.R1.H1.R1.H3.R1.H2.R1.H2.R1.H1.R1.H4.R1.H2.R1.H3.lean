import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 7010528450110397169700) (lf 155653)) (node (lf 1026919682161262724) (lf 7084387488397454164012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852041) (lf 8412724209487914467392) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913040483) (lf 1130512369127571492) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 837764092583575559) (lf 7969930285327948841008) (lf 614411)) (node (lf 3288719403) (lf 94566456623148) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1035940071998275660) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 1103512763743715396) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570256915) (lf 102263910547514) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 7527136373262611120182) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804051) (lf 8412724223781565628506) (lf 14832804051) (lf 14832804051)) (node (lf 206716307161176) (lf 7969759126551875895304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1286299) (lf 1117018061242564708) (lf 1286299) (lf 1286299)) (node (lf 13624713411) (lf 864793390150582330) (lf 13624713411) (lf 13624713411)) (node (lf 1117012018962530504) (lf 1130512367248523272) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211559) (lf 8191147079233580695564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3391845) (lf 8781532974780047196196) (lf 1597575)) (node (lf 2617548809) (lf 864785694911365164) (lf 2617548809) (lf 2617548809)) (node (lf 14564335817) (lf 8265060189303468556360) (lf 14564335817) (lf 14564335817)) (node (lf 15369789637) (lf 1130517866820010022) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552835717) (lf 954862082686615563) (lf 7674755369545411149892) (lf 112711552835717)) (node (lf 16040452267) (lf 8412616116499787612212) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 981901274516242516) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 1130534362313244752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 98966516678788) (lf 963882476215304203) (lf 98966516678788) (lf 98966516678788)) (node (lf 16711688373) (lf 8486421108292781178934) (lf 16711688373) (lf 16711688373)) (node (lf 119311441748167) (lf 1117012562812010586) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 7674728314962298044424) (lf 1040497) (lf 1040497))) (node (node (lf 1564831) (lf 8456634379) (lf 1564831) (lf 1564831)) (node (lf 97926681115941660810297348) (lf 954865383100809274) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224371956933029675162) (lf 1130500272888872972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 8191048005539336503318) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122437) (lf 3309935) (lf 8781505954281794551846) (lf 1122437)) (node (lf 102815948431523) (lf 7896161321232462676012) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300482) (lf 981894678385999944) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15504007367) (lf 1103489672657010736) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433745) (lf 837769590141796363) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 963869283820683316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 116556689129556) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 8781280757807751200776) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851398) (lf 1008923973335646294) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1126002723126591642) (lf 963870384271835190) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287348821) (lf 125351842627684) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 123155906789520) (lf 9150548916650155622428) (lf 123155906789520) (lf 123155906789520)) (node (lf 8412634141899923931268) (lf 8486529196882861523002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825498701915) (lf 1103478675795738646) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 8781415873493153955862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3219847) (lf 8781505956480817807402) (lf 1630343)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 1117002667207360584) (lf 121510062301387) (lf 121510062301387)) (node (lf 136354878750920) (lf 1130512370872401982) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 3288473609) (lf 100064887177270) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1116991671688364084) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1008923972731666518) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 6493992579054663139336) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 119855223881735) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 1035927977370370102) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8120967257) (lf 1103464381204840456) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927))) (node (node (lf 15235113123) (lf 7379508371979579588652) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 900825486107148352) (lf 127008023109831) (lf 127008023109831)) (node (lf 8265145767599913156766) (lf 1130511268944838682) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342663) (lf 8191264178321450680342) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 8781415881189735350308) (lf 286739)) (node (lf 6912663591) (lf 8412553061706957799468) (lf 6912663591) (lf 6912663591)) (node (lf 13490512069) (lf 8486529200181396406336) (lf 13490512069) (lf 13490512069)) (node (lf 15369789635) (lf 1130517866685792292) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 7305793463174249873470) (lf 1663115)) (node (lf 3154468903) (lf 7896026217641687826484) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 112158642618444) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 1130517868967493702) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1728659) (lf 105560632983563) (lf 1728659) (lf 1728659)) (node (lf 12819292339) (lf 8265006136212335362102) (lf 12819292339) (lf 12819292339)) (node (lf 14832804037) (lf 1008926171754922074) (lf 14832804037) (lf 14832804037)) (node (lf 2056379) (lf 7305703361494888349704) (lf 2056379) (lf 2056379))) (node (node (lf 1286285) (lf 126451354222603) (lf 1286285) (lf 1286285)) (node (lf 14161600707) (lf 8043681238323460374586) (lf 14161600707) (lf 14161600707)) (node (lf 52232909905947) (lf 1103500665089097736) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375401) (lf 8781505939988143390732) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7969930278730879074340) (lf 1335443)) (node (lf 162730271342600) (lf 900814490990870572) (lf 162730271342600) (lf 162730271342600)) (node (lf 7969930299079227113608) (lf 7896161336625625464904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 1103478677137915946) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 981883680853491723) (lf 8781587035567761784900) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 8412634130898297126964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1008922872280514644) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 5534653800828964536328) (lf 974931) (lf 974931))) (node (node (lf 954862087519223940) (lf 112157702848523) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16644571318) (lf 8043735279319965663286) (lf 16644571318) (lf 16644571318)) (node (lf 119311441649815) (lf 1026943868799320160) (lf 119311441649815) (lf 119311441649815)) (node (lf 991329) (lf 7453376393276635529224) (lf 991329) (lf 991329))) (node (node (lf 14966579355) (lf 136348771008632) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 8412679170193105797178) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853205) (lf 1130512367516958732) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 7010501420816051503126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 8191237165519779430438) (lf 11074117765)) (node (lf 837765199746654346) (lf 954857687458938924) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981896882577490058) (lf 9150593976835685220424) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911015) (lf 1103492971191943216) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695883) (lf 900819985864507403) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 981883683269722164) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 8265123247394833252438) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 7010438362724686807048) (lf 2056371) (lf 2056371))) (node (node (lf 153937533648904) (lf 1035945571099918422) (lf 153937533648904) (lf 153937533648904)) (node (lf 69823350956087) (lf 9150566945342316298294) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526963769431) (lf 1117018060370149476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7674521151578461880332) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1035913683316555804) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1035930175990972474) (lf 1630279) (lf 1630279)) (node (lf 69825364451407) (lf 1103490770423824406) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 7674638250666331865110) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899086345) (lf 819740897712504843) (lf 7969849220534656024624) (lf 4899086345)) (node (lf 130303739125925) (lf 1008900882987483180) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 963872580610506763) (lf 1187981) (lf 1187981)) (node (lf 169328347856932) (lf 7527109351664846848054) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7453223270889304653832) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 100064014712886) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 119311441764553) (lf 1103472077786349576) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490073) (lf 7453232280287582666764) (lf 3490073) (lf 3490073))) (node (node (lf 6778363941) (lf 9150395803058917769260) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489772093574) (lf 918839884616663104) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1004422578034032798) (lf 1130522264061280282) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375437) (lf 6272631660065350516762) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 7674638258362913259556) (lf 1106053)) (node (lf 127005875298467) (lf 837764097147093036) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 1035933474928508992) (lf 114912455614601) (lf 114912455614601)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 8191246185913173721150) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 837768493851426868) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8043744303011894837332) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 1130534361642156102) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 954873077803057163) (lf 14161240211) (lf 14161240211)) (node (lf 12819292311) (lf 864791191529979958) (lf 12819292311) (lf 12819292311)) (node (lf 52232775720983) (lf 1035947768579670106) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 7231979435594699227144) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 136348770959466) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 900822187572265018) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558297154224209946) (lf 1103512759717183496) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 8191246158425383026700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3457383) (lf 8781650068370359042084) (lf 1089541)) (node (lf 58826892337187) (lf 7896125292435443646508) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979639883) (lf 954873080621727816) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892455) (lf 1130512369530224682) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 1026919680415924276) (lf 8191264204709729747014) (lf 385041)) (node (lf 3288702993) (lf 8043735278220454035508) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 9150611997831264501844) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 6493884492663606050824) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 981901273039798283) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 954863185017077814) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 123152819372128) (lf 122609976533143) (lf 122609976533143)) (node (lf 794689) (lf 7674755336560062316552) (lf 794689) (lf 794689))) (node (node (lf 12953313437) (lf 819740901605031964) (lf 12953313437) (lf 12953313437)) (node (lf 125908377215173) (lf 8265123232001670463546) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305037) (lf 1130525561656688652) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 8191093041535610290198) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 7969930279830390702118) (lf 13221798021)) (node (lf 26941055131685) (lf 963864885371519020) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1035937872572366920) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 1103500667773452336) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 963870381587218443) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1008905281033994292) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 981902374027870294) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056518695862450) (lf 7969669054559328321544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029725442067) (lf 1117010364661170262) (lf 50029725442067) (lf 50029725442067)) (node (lf 96114251527134608856825886) (lf 1008906379203444790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8120901719) (lf 126452293828710) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 6051225687487578062860) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1116978477548781596) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 102262098444346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195735) (lf 1130517865746268182) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195205) (lf 7453340372176197894166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900799099506311300) (lf 963856087935844363) (lf 7674728336952530599984) (lf 900799099506311300)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 8412724216084984234060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1630363545428901930) (lf 1130512371275055172) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456905) (lf 1008908580441292858) (lf 11879456905) (lf 11879456905)) (node (lf 20669964324) (lf 8264979114614571089974) (lf 20669964324) (lf 20669964324)) (node (lf 8043744303020015894674) (lf 9150621006130030886998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7010510420318724866056) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 1117015860944044043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 7379562422871689527354) (lf 1581247) (lf 1581247)) (node (lf 136903762043081) (lf 1130496974085505032) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277083) (lf 7010528436916257636364) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 954868682575216704) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321437) (lf 1130494776941264932) (lf 15101321437) (lf 15101321437)) (node (lf 3178833) (lf 7010555466210603302938) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 8781505953182282924068) (lf 1597573)) (node (lf 1035927981061849222) (lf 8412580083304722071596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 1116998268758130752) (lf 14027399365) (lf 14027399365)) (node (lf 1603336999258325028) (lf 1130507971215212582) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479126669) (lf 864790093830291508) (lf 8781623061066245931070) (lf 112710479126669)) (node (lf 12819243183) (lf 8486367063997741006900) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 963886876006727764) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147990661) (lf 1008916277022687304) (lf 12147990661) (lf 12147990661)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1117012562409242714) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735103) (lf 7969849198544423469064) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375596055) (lf 136347495825419) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 918836585679126586) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245066907) (lf 1130493675819008012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 8781559983183671934988) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 7674638259462424887334) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 918828889097732140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 9150548940839411433544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400242012121219142) (lf 1130525563669954602) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 7583834161) (lf 8043744285419708792884) (lf 7583834161) (lf 7583834161)) (node (lf 101553901350691461298487312) (lf 9150621005030519259220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 7453115184498247565320) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 116555749425163) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911211163) (lf 8486466144289054965814) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1117015861346893920) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))) (node (node (lf 15100780689) (lf 9150503880653881835548) (lf 15100780689) (lf 15100780689)) (node (lf 125907840311429) (lf 9150566947541339553850) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 1103472078725873686) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 7969741119849947774998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3449251) (lf 7453277332776530870314) (lf 581639)) (node (lf 1351106279510458404) (lf 8265123224305089069100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12248998395249496195084) (lf 1117002666804592712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16711999689) (lf 1130534360165761072) (lf 16711999689) (lf 16711999689))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1035926877858742324) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8486511197877514797142) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 7305604282303086018568) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 119856096428122) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 1026920778115612726) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865737) (lf 136347898544234) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 7453178237092054122508) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1116978477951549468) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 102263038017594) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025162911) (lf 1130494776270176282) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 7969885249331675054128) (lf 1138699)) (node (lf 1062946280693907596) (lf 1035922480751755308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 9150593979034708475980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1130517868833275972) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 102262098051083) (lf 14027202705) (lf 14027202705)) (node (lf 1482917) (lf 837769593765707830) (lf 1482917) (lf 1482917)) (node (lf 186922681647172) (lf 117656200757334) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 19059154970) (lf 123154631475296) (lf 19059154970) (lf 19059154970)) (node (lf 4765294659) (lf 8043645209526441345082) (lf 4765294659) (lf 4765294659)) (node (lf 136904298930377) (lf 1130507969201946632) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 7674611223571009454092) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 8412535047308448284716) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 981890278997311552) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305041) (lf 1103486373316771876) (lf 15101305041) (lf 15101305041)) (node (lf 3375445) (lf 7010510435711887654948) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 7453250307880231714852) (lf 286725)) (node (lf 8412526040113556504708) (lf 7379535393577343860780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 1008911877164236864) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7181475939) (lf 1103492970386636836) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 918828887084204043) (lf 8191291214212866113584) (lf 1155211)) (node (lf 3288719399) (lf 1116987274044571692) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 1130534361507938372) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237139) (lf 1026926277485690944) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 8486511200076538052698) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8781415865796572561416) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 125352782102539) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 864793390553235514) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454570696) (lf 1130514566271811592) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227943) (lf 8781442889593360089100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7674737337554715590692) (lf 1204363)) (node (lf 3288653833) (lf 7527172396562072010796) (lf 3288653833) (lf 3288653833)) (node (lf 119311039013001) (lf 918844282260521032) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369789605) (lf 1130522264866586662) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552966797) (lf 963869285364187188) (lf 7969903274725300846660) (lf 112711552966797)) (node (lf 12819226791) (lf 900818889037381684) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 9150566961834990714964) (lf 16040714439) (lf 16040714439)) (node (lf 7583965233) (lf 1130525566756962392) (lf 7583965233) (lf 7583965233))) (node (node (lf 116558702723204) (lf 981896874993221643) (lf 116558702723204) (lf 116558702723204)) (node (lf 12886393012) (lf 918834387058524214) (lf 12886393012) (lf 12886393012)) (node (lf 122610110881991) (lf 8486529217773582450784) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040481) (lf 7969876220142187741192) (lf 1040481) (lf 1040481))) (node (node (lf 1826975) (lf 9329164400) (lf 1826975) (lf 1826975)) (node (lf 117111478853827) (lf 9150539925943575281722) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224371956933029609626) (lf 1103486371706159116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522861) (lf 6125057705276382412822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 102816082649251) (lf 8412670155297269645356) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 8486511190180933402696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007335) (lf 1130511270421233712) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695889) (lf 837769595577647158) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 9150548929844295155764) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 1117009263874408532) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 6051207670890045292552) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 1008923970718318603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 125352782151780) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507292) (lf 981870487788011548) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670170696942895236) (lf 1026922977138868282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825498701911) (lf 1130500273559961622) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211583) (lf 7010555464011580047382) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7674728333653995716650) (lf 1122313)) (node (lf 97318390292621) (lf 1008900881645305900) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 954875278705459276) (lf 130306155323595) (lf 130306155323595)) (node (lf 16644882632) (lf 1130514569895690302) (lf 16644882632) (lf 16644882632))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 98964503134260) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 8486529212276024311894) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7010501413119470108680) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 119855828156506) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299327646) (lf 9150620988537844842550) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8120901705) (lf 1130485978969063432) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 7674584201973245181964) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 7527082324569524437036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 900825487046672448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926708973726) (lf 1130512368456482842) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408201) (lf 7969930271034297679894) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 7010555471708161441828) (lf 548883)) (node (lf 88859811120685952352403462) (lf 837764095804915756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1026926275673751616) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369789603) (lf 1103500666968145956) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 94565113888779) (lf 7674728344649111994430) (lf 1155085)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1117004865827897420) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 1130522267014070342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 105562176995392) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 8412580088802280210486) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406084) (lf 1026940569324912730) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 7674638242969750470664) (lf 2056429) (lf 2056429))) (node (node (lf 1810589) (lf 126452897923174) (lf 1810589) (lf 1810589)) (node (lf 15235342531) (lf 8265042167208377647162) (lf 15235342531) (lf 15235342531)) (node (lf 52232909840411) (lf 1130522262853320712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 8781532961585907662860) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3359079) (lf 8781587017975575740452) (lf 1597587)) (node (lf 162730942447624) (lf 9150485875051465343020) (lf 162730942447624) (lf 162730942447624)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1130500274902138922) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 981883684142137396) (lf 8191327254005001420868) (lf 7527046286980976582794)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 9150593983432754987092) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 6051162634893771505672) (lf 974899) (lf 974899))) (node (node (lf 116560313417860) (lf 1117004867103031372) (lf 116560313417860) (lf 116560313417860)) (node (lf 16644571316) (lf 8486457137089800208438) (lf 16644571316) (lf 16644571316)) (node (lf 122609976631495) (lf 1035951066711900256) (lf 122609976631495) (lf 122609976631495)) (node (lf 991297) (lf 7674737322161552801800) (lf 991297) (lf 991297))) (node (node (lf 12819095703) (lf 7527046286976412385308) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 963872582355566650) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832853197) (lf 1130514566540247052) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 7231862349700968775702) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 837764100167843978) (lf 8265105209906579554348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 1008916276150272072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 1130514568956166192) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302663) (lf 954863185621057590) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1008905279691817012) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 8412697199984778100822) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7231799291609604079624) (lf 1859795) (lf 1859795))) (node (node (lf 18791202824) (lf 1035945571368353878) (lf 18791202824) (lf 18791202824)) (node (lf 69823216705591) (lf 981884782781349942) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288983) (lf 126451354255462) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 7969669056758351577100) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1035913683719208988) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1035930176393625658) (lf 56630687899719) (lf 56630687899719)) (node (lf 105785658228184424664121374) (lf 1130512368188047382) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 7969786155846221561878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 900805692213133323) (lf 8191210149419573297200) (lf 4899086345)) (node (lf 130303739125901) (lf 8486529189186280128556) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 963882477960216652) (lf 130306155323589) (lf 130306155323589)) (node (lf 58830516477995) (lf 1130525565012131902) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 11879456909) (lf 11879456909)) (node (lf 20669964338) (lf 7822257256844736544822) (lf 20669964338) (lf 20669964338)) (node (lf 14430134419) (lf 1026938371241181270) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7674584199774221926408) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 123154362925152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1116992771199991862) (lf 1581121) (lf 1581121)) (node (lf 136903762043093) (lf 1130493675550572552) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522841) (lf 7969741114352389636108) (lf 3522841) (lf 3522841))) (node (node (lf 6778429477) (lf 810742499382820908) (lf 6778429477) (lf 6778429477)) (node (lf 8486466157489704943750) (lf 918839885556187200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 6493992588950267789338) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 7969786163542802956324) (lf 1138821)) (node (lf 127005875364007) (lf 7379562415175108132908) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 1035933475868033088) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 94566456066059) (lf 7969903271426765963326) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 837768495193604148) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8265105231896812109908) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 1130517869235929162) (lf 16040902862) (lf 16040902862))) (node (node (lf 12147990675) (lf 963880280480464968) (lf 12147990675) (lf 12147990675)) (node (lf 12282290327) (lf 9150449851752004452406) (lf 12282290327) (lf 12282290327)) (node (lf 48934106488855) (lf 9150621008329054142554) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7305766411889671651336) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 8456585227) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 900822188511789114) (lf 1613893) (lf 1613893)) (node (lf 1558295504352788506) (lf 1130534357481406472) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 8781541968785162420236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3359083) (lf 8781415882289246978086) (lf 872488965)) (node (lf 58827831877675) (lf 8043699245025388494892) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 8043744296414825070664) (lf 58829979607107) (lf 58829979607107)) (node (lf 61029808365639) (lf 1130514568553513002) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647185) (lf 98965375500340) (lf 7969930297422576746566) (lf 647185)) (node (lf 7583703085) (lf 8265096207105371308084) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 1026937271729553492) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 7010393326728413020168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5838921751) (lf 1008922873824018516) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629418) (lf 8043744286519220420662) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571270) (lf 123153758896224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7969903241739952013320) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 9150404801462079504412) (lf 15100797085) (lf 15100797085)) (node (lf 117111478853765) (lf 8486484160886587736122) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304989) (lf 1103512759985618956) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 8781388851895389683734) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3252619) (lf 8191291208715307974694) (lf 73735)) (node (lf 26941055131661) (lf 963864885774172204) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1035937872975020104) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 1130522265537675312) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 981884780365135883) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 1026919678603984948) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 9150566962934502342742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 8191029983444245594120) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 117656804900950) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 1008906379606097974) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287332425) (lf 1117019159881777254) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 85770363551772) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 1116994970223198266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025195727) (lf 1130525562327777302) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 7969849206241004863510) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900799099506311300) (lf 981870486713761803) (lf 7969876242132420296752) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1026915281496997932) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8486511192379956658252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1630361895557480490) (lf 1103492972534120516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 1035930177937129530) (lf 14026940553) (lf 14026940553)) (node (lf 12148170917) (lf 8412553067204515938358) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 1035945570495938646) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 7231871349203642138632) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 7527136375461634375738) (lf 12953575601) (lf 12953575601)) (node (lf 123709622493385) (lf 1103478674856214536) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293467) (lf 7231889365801174908940) (lf 3293467) (lf 3293467))) (node (node (lf 125906229436579) (lf 7822239236948668891180) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 963875880890449984) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179345) (lf 1130496975964553252) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211601) (lf 8191210137324945391642) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7305793448880598712356) (lf 1138823)) (node (lf 1035927981531652230) (lf 8486367059599694495788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 105561572900928) (lf 114912455598217) (lf 114912455598217)) (node (lf 1603336999258325028) (lf 1130511269750145062) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552868493) (lf 900818886352863243) (lf 8781650082664010203198) (lf 112711552868493)) (node (lf 16040468655) (lf 864790092018352180) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 1130522267685158992) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295474309) (lf 1035937874518523976) (lf 14295474309) (lf 14295474309)) (node (lf 12953510069) (lf 900819988549009462) (lf 12953510069) (lf 12953510069)) (node (lf 103367511432038939215151174) (lf 119855224012890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523604031) (lf 8781505937789120135176) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858207) (lf 136348770959472) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 918836586081779770) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245001371) (lf 1130494775330652172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 8781650055176219508748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3506539) (lf 7969786164642314584102) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 918828889500385324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 963880279876485192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400242012121219110) (lf 1130534359763107882) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187979) (lf 98964502642699) (lf 7969930299621600002122) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 8265105214304626065460) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 1035944470984310868) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 7674476113383164837896) (lf 2007219) (lf 2007219))) (node (node (lf 819742003734659206) (lf 1117009265149542484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998078634) (lf 963870382929657910) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002144061472918) (lf 1035953265735155812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619))) (node (node (lf 15101075613) (lf 9150539909450900865052) (lf 15101075613) (lf 15101075613)) (node (lf 125908377182341) (lf 981886981804605498) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 1130493676490096662) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 8191102048734865047574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3506553) (lf 7674638261661448142890) (lf 1122439)) (node (lf 1351106279510458380) (lf 8486484153190006341676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104460) (lf 109959619362888) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16711983305) (lf 1103489673596534846) (lf 16711983305) (lf 16711983305))) (node (node (lf 1140957193) (lf 1026920779659116598) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 98963563561012) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 1008923971389489238) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 7674539163777948139528) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897477251082) (lf 119854284357643) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 9150611981338590085174) (lf 106115691405471) (lf 106115691405471)) (node (lf 5973385289) (lf 136347898544240) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 8781343810401557757964) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 1116994970625966138) (lf 127007486189767) (lf 127007486189767)) (node (lf 122610245099727) (lf 1130496975293464602) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227975) (lf 7969876227838769135638) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 85770362912779) (lf 8191246178216592326704) (lf 106507)) (node (lf 1062944631225090188) (lf 94565517049900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1008918475173527628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307430383788) (lf 1130522266879852612) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1204243) (lf 102263910432826) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9150422830154240180278) (lf 1499191) (lf 1499191)) (node (lf 186922882998340) (lf 1117010363386036310) (lf 186922882998340) (lf 186922882998340)) (node (lf 16577650871) (lf 6494019600652427411464) (lf 16577650871) (lf 16577650871))) (node (node (lf 156132597514252) (lf 125351439925259) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033730115) (lf 8265006138411358617658) (lf 5033730115) (lf 5033730115)) (node (lf 9150593986187843240136) (lf 1103489669972656136) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3473693) (lf 7969759128750899150860) (lf 3473693) (lf 3473693))) (node (node (lf 810742502000967812) (lf 819749697698054188) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 981890279399964736) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101272273) (lf 1130507971080994852) (lf 15101272273) (lf 15101272273)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 7674611236765148987428) (lf 548869)) (node (lf 1026919682631049348) (lf 7527109346167288709164) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 9150593972437638709312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 963864884028997643) (lf 8191327243009885143088) (lf 1269899)) (node (lf 4228259887) (lf 7084369478396991160372) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1035940072937799756) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 1130514570432561222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 105562445267008) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578646) (lf 7896071254737473241142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237829) (lf 1008926170412744794) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040025) (lf 7010555456314998652936) (lf 2040025) (lf 2040025))) (node (node (lf 10537361549) (lf 125353654730852) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454554312) (lf 1103496267042521096) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260711) (lf 7453340366678639755276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7969885242734605287460) (lf 1335435)) (node (lf 3288637449) (lf 7822320301741961707564) (lf 3288637449) (lf 3288637449)) (node (lf 14027399305) (lf 918844282663174216) (lf 14027399305) (lf 14027399305)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 963869282075574283) (lf 7969930296323065118788) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 900818889976905780) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 1130534362850115672) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 116560313417874) (lf 1026932871938015243) (lf 116560313417874) (lf 116560313417874)) (node (lf 136352328237236) (lf 9150503894947532996662) (lf 136352328237236) (lf 136352328237236)) (node (lf 122610110881943) (lf 1026943867859796064) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040449) (lf 8191237149027105013768) (lf 1040449) (lf 1040449))) (node (node (lf 10671579287) (lf 136348502573176) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 954865384040333370) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224362949183415074970) (lf 1130507969470382092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 7674728331454972461094) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 954857686519414828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1008916274808094792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577847527) (lf 1103490772168654896) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302667) (lf 864791188308672523) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 963869284760207412) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 116556689178708) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 5972877321) (lf 1026938371845161046) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244535) (lf 981884781439172662) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 1117018059967430756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795))) (node (node (lf 123158188507280) (lf 9150566931048665137180) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412670172895966150788) (lf 9150611983537613340730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69825498701903) (lf 1130507970141470742) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244351) (lf 7231916392896497319958) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73733) (lf 3383707) (lf 7969876238833885413418) (lf 73733)) (node (lf 130304007577771) (lf 1008900882047959084) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 16644866248) (lf 1103496270666399806) (lf 16644866248) (lf 16644866248))) (node (node (lf 5436219409) (lf 100064014286859) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 1116991672091082804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1026938369899003990) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7231862342004387381256) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073885339) (lf 119856096591962) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1035927978309894198) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 103972048137830297584173128) (lf 1103466580228128776) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3293463) (lf 7969732107153134878732) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 7896017206044386557996) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8412634137495366893632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926708908190) (lf 1130514567479771162) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 8191291199919214952470) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 7231916400593078714404) (lf 548899)) (node (lf 100617059360931) (lf 837764096207568940) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311039013063) (lf 1026926276613275712) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363))) (node (node (lf 24740152582149) (lf 94565516541963) (lf 7969876249829001691198) (lf 24740152582149)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 112158642667596) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 1130525565549002822) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12013723795) (lf 105561572507659) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 8486367065097252634678) (lf 12282388631) (lf 12282388631)) (node (lf 1761367) (lf 1026940570264436826) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 7969786148149640167432) (lf 2056413) (lf 2056413))) (node (node (lf 14832345229) (lf 126452293746699) (lf 14832345229) (lf 14832345229)) (node (lf 14161633475) (lf 8486403096093294919738) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224275530) (lf 1103503963624030216) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 7453376395475658784780) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3408231) (lf 8191327236412815376420) (lf 1597603)) (node (lf 162730942431240) (lf 900814491930394668) (lf 162730942431240) (lf 162730942431240)) (node (lf 50032947060803) (lf 954873079682203720) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307497435301) (lf 1130507971483648042) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980775231620) (lf 1008905281637974068) (lf 8781623064364780814404) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 918833288486420532) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 1008922873220038740) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 6124949611188743929864) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 112158642372619) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 954863184077553718) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1035951067114553440) (lf 118211661586583) (lf 118211661586583)) (node (lf 925793) (lf 7969885227341442498568) (lf 925793) (lf 925793))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 9150548933142830039098) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 1130517865075179532) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 7674584207470803320854) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3424627) (lf 7969885243834116915238) (lf 1351813)) (node (lf 837765199679471754) (lf 8412679162496524402732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 1026930673720262728) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1103496269726875696) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433735) (lf 954863182198259723) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1008905280094470196) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 8486484176279750525014) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 117655261069319) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 8412724203990356328502) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426882121) (lf 1117019159479009382) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 8191029985643268849676) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 9150620990736868098106) (lf 56630687883331) (lf 56630687883331)) (node (lf 105785658228184424395685918) (lf 1130514567211335702) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598025) (lf 918820090991050763) (lf 8781505959779352690736) (lf 598025)) (node (lf 97318390243469) (lf 1026915280154820652) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9150548943038434689100) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 1130534361105285182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 981886979388424203) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856932) (lf 7896044233139708969014) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 1035945569153761366) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969732104954111623176) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 123152819290123) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592305) (lf 100064014762038) (lf 4362592305) (lf 4362592305)) (node (lf 123709622509769) (lf 1103473177297993736) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195163) (lf 8191102043237306908684) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 6863008545114027376684) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 1130534358689366042) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 7969732114849716273178) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 8781442902787499622436) (lf 1204357)) (node (lf 819750800901554310) (lf 7822284272944942678060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 105560633327680) (lf 119310502125705) (lf 119310502125705)) (node (lf 195719848542276) (lf 1103478676869480486) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 81000834017446539126980612) (lf 819754097288069172) (lf 7969930293024530235454) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 8265006135112823734324) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 8412679184486756958292) (lf 14027448519) (lf 14027448519)) (node (lf 16040902830) (lf 1130522267282505802) (lf 16040902830) (lf 16040902830))) (node (node (lf 14295474323) (lf 981894675969933323) (lf 14295474323) (lf 14295474323)) (node (lf 16577388711) (lf 864791192469504054) (lf 16577388711) (lf 16577388711)) (node (lf 52232641470535) (lf 1035947769519194202) (lf 52232641470535) (lf 52232641470535)) (node (lf 137455329968348) (lf 7453340364479616499720) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6375596059) (lf 9329164394) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 8043699252721969889338) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610379350171) (lf 1130485979237498892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 7969903243938975268876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 8265105225299742343240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65428391780423) (lf 1130517867088445482) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647179) (lf 98963563118603) (lf 8191291226307494019142) (lf 647179)) (node (lf 62126769446957) (lf 9150539922645040398388) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 1035944469642133588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 7231754255613330292744) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 1026937269984591883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 8265105215404137693238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8191327264458147414166) (lf 1117015860944175200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 7969930263337716285448) (lf 3187075) (lf 3187075))) (node (node (lf 15101075615) (lf 819740902544556060) (lf 15101075615) (lf 15101075615)) (node (lf 125907571875973) (lf 981886980462428218) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 1130534357749841932) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 6494001593950499291158) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3375481) (lf 8191327237512327004198) (lf 188423)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1035937873914544200) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999717) (lf 1130525564072607792) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 9150611980239078457396) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 981902374967394390) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 6051225685288554807304) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 117656200593419) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 9150593966940080570422) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526963769429) (lf 136347495825514) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1116978477548830748) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 102263037968442) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025195679) (lf 1130534358420930582) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342661) (lf 8191210135125922136086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960827576454) (lf 1008892084880637963) (lf 8191237171017337569328) (lf 109960827576454)) (node (lf 792728653582860428) (lf 1035922479812231212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1008918473831350348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1130514570298343492) (lf 15906676941) (lf 15906676941))) (node (node (lf 1450129) (lf 102263910383674) (lf 1450129) (lf 1450129)) (node (lf 1482931) (lf 8486340043499488362550) (lf 1482931) (lf 1482931)) (node (lf 1531272257522516036) (lf 117655261233238) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 7305658325498614562824) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 123154363039840) (lf 1286173) (lf 1286173)) (node (lf 1581233) (lf 7822284280641524072506) (lf 1581233) (lf 1581233)) (node (lf 136904298930389) (lf 1130500272620437512) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375389) (lf 7305676342096147333132) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7896026213243641315372) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 963875881829974080) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321433) (lf 1103478676735262756) (lf 15101321433) (lf 15101321433)) (node (lf 3244369) (lf 7969903251635556663322) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7674728330355460833316) (lf 1204359)) (node (lf 8486322024707295297670) (lf 864785693971841068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 1116998269160849472) (lf 14564270277) (lf 14564270277)) (node (lf 195719848296484) (lf 1130512369261789222) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 95118293049477) (lf 918833285130780683) (lf 7674737355146901635140) (lf 95118293049477)) (node (lf 11745452199) (lf 864790092957876276) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 963886876946251860) (lf 14966972619) (lf 14966972619)) (node (lf 7584211025) (lf 1130525566220091472) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295670941) (lf 109958679560203) (lf 14295670941) (lf 14295670941)) (node (lf 16711606453) (lf 9150485880549023481910) (lf 16711606453) (lf 16711606453)) (node (lf 103367511432038939215151126) (lf 1117012562409291866) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7305793433487435923464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302683) (lf 8456634375) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 9150503897146556252218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 120410684874907) (lf 1130496974353940492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 6051225692985136201750) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 7969849215037097885734) (lf 4630814725)) (node (lf 96218878664867) (lf 9150503889449974857772) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 8265123239698251857992) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400238163494748198) (lf 1103486374122078256) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187975) (lf 98965375664180) (lf 8191291228506517274698) (lf 1187975)) (node (lf 106114751783085) (lf 8412679166894570913844) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 116555749605460) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056439) (lf 7969624018563054534664) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 116556688949259) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004372998078618) (lf 963870383332311094) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798001593970114710) (lf 1035953266137808996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 8781623031379431981064) (lf 3260675) (lf 3260675))) (node (node (lf 15101075601) (lf 8412679153700431380508) (lf 15101075601) (lf 15101075601)) (node (lf 8412670172896167502018) (lf 1008908578629353530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 1130494776001740822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 6494019608349008805910) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3539321) (lf 7969786166841337839658) (lf 1237127)) (node (lf 1351104630041640972) (lf 981879283881033772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1117002666804641864) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16644882660) (lf 1130511271360757822) (lf 16644882660) (lf 16644882660))) (node (node (lf 3288473613) (lf 100064618741814) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1116991671688314932) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1008923971792142422) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 6125057697579801018376) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897410068490) (lf 119856096477274) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 1026920779055136822) (lf 105015911309487) (lf 105015911309487)) (node (lf 8120901717) (lf 1103458883646619656) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 6493992581253686394892) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 6862999537914772619308) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 7822320312737077985344) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610245099679) (lf 1130500273828397082) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260743) (lf 7969885235038023893014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 810742499986800684) (lf 8781541988576371720240) (lf 221195)) (node (lf 1062946280693858444) (lf 1116987273641803820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1026932872743518284) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1103503967650562116) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 837769594705231926) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368595) (lf 117656200806486) (lf 14564368595) (lf 14564368595)) (node (lf 1117028512710705334) (lf 7231889363602151653384) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 156132597514252) (lf 125351842578443) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033746499) (lf 8412580091001303466042) (lf 5033746499) (lf 5033746499)) (node (lf 1008925627905638600) (lf 1130511267736879112) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3490077) (lf 7010555458514021908492) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049378) (lf 9150404810258172526636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976714764496) (lf 1103489671851704356) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424597) (lf 7674593222366639472676) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 7969759141945038684196) (lf 548871)) (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1008911878103760960) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504023779) (lf 1103496268921569316) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 1008900883859898412) (lf 8781623053369664536624) (lf 1400971)) (node (lf 7449485359) (lf 7379517383576880857140) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 112157703094348) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 1103496271203270726) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1466515) (lf 105562176880704) (lf 1466515) (lf 1466515)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368581) (lf 1008926170815397978) (lf 14564368581) (lf 14564368581)) (node (lf 2056411) (lf 7231916385199915925512) (lf 2056411) (lf 2056411))) (node (node (lf 14832345243) (lf 126452897808486) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 7527172404258653405242) (lf 13624729795) (lf 13624729795)) (node (lf 1794139) (lf 1130517864806744072) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7969849200743446724620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3506533) (lf 8781541981979301953572) (lf 1597579)) (node (lf 162730942447652) (lf 7896107278036934131756) (lf 162730942447652) (lf 162730942447652)) (node (lf 14564270217) (lf 9150503904843137646664) (lf 14564270217) (lf 14564270217)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933))) (node (node (lf 7526974222789667537028) (lf 963869285632622644) (lf 8191291225207982391364) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 7896125296833490157620) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 1008922871877861460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947))) (node (node (lf 116560313335940) (lf 112157300195339) (lf 116560313335940) (lf 116560313335940)) (node (lf 16644489396) (lf 918834387998048310) (lf 16644489396) (lf 16644489396)) (node (lf 135804250415303) (lf 9150612004428334268512) (lf 135804250415303) (lf 135804250415303)) (node (lf 991345) (lf 8781532959386884407304) (lf 991345) (lf 991345))) (node (node (lf 12819095707) (lf 136347898544139) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 8043744288718243676218) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305051) (lf 1103490769752735756) (lf 15101305051) (lf 15101305051)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3482023) (lf 7969876236634862157862) (lf 1155205)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1008916275210747976) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911047) (lf 1130512369932877872) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433739) (lf 900819990092513334) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 8265123228703135580212) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 1117009264277127252) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403))) (node (node (lf 18791202838) (lf 1026938369496236043) (lf 18791202838) (lf 18791202838)) (node (lf 69823350956091) (lf 981884781841825846) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973401685) (lf 125352782200932) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 123158188490896) (lf 1026906485403975708) (lf 123158188490896) (lf 123158188490896)) (node (lf 8412670172896167501956) (lf 1026922978078392378) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69825364451415) (lf 1130511268676403222) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 7305703369191469744150) (lf 3277119) (lf 3277119)))) (node (node (node (lf 139273) (lf 774704900767711243) (lf 7453340386469849055280) (lf 139273)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076801099) (lf 1130517868430622782) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940489) (lf 954865381221548043) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7379535399074901999670) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1026938370301657174) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7305649318299359805448) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 1026943869403299936) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144030826654) (lf 1116992771199942710) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622509781) (lf 1130488177992351752) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 8781388846397831544844) (lf 3408153) (lf 3408153))) (node (node (lf 3557138469) (lf 810742498443296812) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 8486421113790339317824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008928926440472734) (lf 1130517866014703642) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293515) (lf 6125057707475405668378) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 9150422824656682041388) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1035933474525855808) (lf 14027399367) (lf 14027399367)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 94567329038380) (lf 7969885257028256448574) (lf 42334217805837)) (node (lf 4228243495) (lf 819754095744565300) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117004866230616140) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 1103512763877933126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 14161207443) (lf 14161207443)) (node (lf 12819292327) (lf 864791191127326774) (lf 12819292327) (lf 12819292327)) (node (lf 52232775721031) (lf 1035947768177016922) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 8781442887394336833544) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 7517061131) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 900822187169611834) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224275482) (lf 1130525561388253192) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522857) (lf 7969885229540465754124) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 8781623046772594769956) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 9150539933640156676168) (lf 58829979623499) (lf 58829979623499)) (node (lf 9003074083391570215076) (lf 1130511270018580522) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 253969) (lf 1008905281906409524) (lf 7674755370644922777670) (lf 253969)) (node (lf 4362477613) (lf 7896161325630509187124) (lf 4362477613) (lf 4362477613)) (node (lf 62127843418185) (lf 1026937270790029396) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 6272523563778688778248) (lf 811059) (lf 811059))) (node (node (lf 3691241495) (lf 963886874261880843) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115739) (lf 9150539923744552026166) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 1035951068054077536) (lf 135804653068487) (lf 135804653068487)) (node (lf 925761) (lf 8191246156226359771144) (lf 925761) (lf 925761))) (node (node (lf 14966841503) (lf 7084369465202851627036) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 963872583295090746) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 1130522263121756172) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 7969732112650693017622) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1613957) (lf 3473779) (lf 8191264187117543702566) (lf 1613957)) (node (lf 1417261) (lf 8486466138791496826924) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1026930674659786824) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 1130517867491098672) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695879) (lf 963870384875814966) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 9150593965840568942644) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 981902373625217110) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7674521149379438624776) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 117655261069323) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 8486511180285328752694) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973401673) (lf 1117019159479058534) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 8781325796003048243212) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 1035913684658733084) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1035930177333149754) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 105785658223678075989245982) (lf 1103496267982045206) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178821) (lf 7305766419586253045782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 954848888546885643) (lf 7305793455477668479024) (lf 79174032212100)) (node (lf 130304007577765) (lf 1026915280557473836) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 9150566957436944203852) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630363545429098538) (lf 1103490773510832196) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187977) (lf 981886982677020730) (lf 1187977) (lf 1187977)) (node (lf 169328347856932) (lf 8043618185729653817398) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 1035945569556414550) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8781388844198808289288) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 123154631360608) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575601) (lf 1116992771602710582) (lf 12953575601) (lf 12953575601)) (node (lf 136904298930391) (lf 1130494775062216712) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244315) (lf 8781397853597086302220) (lf 3244315) (lf 3244315))) (node (node (lf 99517413499043) (lf 7084369473998944649260) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 954868681635692608) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338129) (lf 1103473179177041956) (lf 6510338129) (lf 6510338129)) (node (lf 3490125) (lf 7010528444612839030810) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 7969849213937586257956) (lf 1335429)) (node (lf 1035923583015338118) (lf 7896071249239915102252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 105561572851776) (lf 13490512009) (lf 13490512009)) (node (lf 195719848542244) (lf 1130500274633703462) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000834017453136398098442) (lf 837768496066019380) (lf 8191327250706466537534) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 8412580087702768582708) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 8486466160781729382484) (lf 14966989007) (lf 14966989007)) (node (lf 16040706222) (lf 1130525565817438282) (lf 16040706222) (lf 16040706222))) (node (node (lf 14295670931) (lf 1008916276754251848) (lf 14295670931) (lf 14295670931)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 119854284488794) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523735135) (lf 7674701293364533772296) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228112407) (lf 136348502524016) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8486421110491804434490) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245066955) (lf 1130488178260787212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 8191264172823892541452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 963880278936961096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 1130522265135022122) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 98965375549492) (lf 8191327255104513048646) (lf 647199)) (node (lf 4362477585) (lf 954862085505450036) (lf 4362477585) (lf 4362477585)) (node (lf 101553901283135817486237712) (lf 1035944470044786772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 7305541231908302716936) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 8412679167994082541622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571222) (lf 123153758945376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 8191291192222633558024) (lf 3195139) (lf 3195139))) (node (node (lf 12953297041) (lf 9150422815860589019164) (lf 12953297041) (lf 12953297041)) (node (lf 125908377247941) (lf 981886980865081402) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 1130488178931875862) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 7674593214670058078230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3408249) (lf 7010555475006696325162) (lf 319495)) (node (lf 26941055082509) (lf 963864886713696300) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 109958679838792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15504023753) (lf 1103512762401538096) (lf 15504023753) (lf 15504023753))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 1026919679543509044) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 7231817306008113594376) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1008906380545622070) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288981) (lf 8456634474) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 7305604284502109274124) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 85770363600924) (lf 15235063971) (lf 15235063971)) (node (lf 118210990497987) (lf 1116994970223247418) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025162959) (lf 1130493676758532122) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 7453367393773962166294) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109960827576452) (lf 85769423388683) (lf 7674737344151785357360) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 9150620983040286703660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1008918474234003532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1103496271069052996) (lf 15906676909) (lf 15906676909))) (node (node (lf 1712273) (lf 102262098051079) (lf 1712273) (lf 1712273)) (node (lf 12148170917) (lf 837769593363054646) (lf 12148170917) (lf 12148170917)) (node (lf 186922882998354) (lf 1117010363385987158) (lf 186922882998354) (lf 186922882998354)) (node (lf 16577781975) (lf 7674593206973476683784) (lf 16577781975) (lf 16577781975))) (node (node (lf 156132597514252) (lf 123153758814219) (lf 156132597514252) (lf 156132597514252)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 136903762026697) (lf 1103486371437723656) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565637) (lf 8043600165833586163756) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 8412697187890150195264) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101321425) (lf 1130500274499485732) (lf 15101321425) (lf 15101321425)) (node (lf 3342673) (lf 6272640672762163413028) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 7969876235535350530084) (lf 1335431)) (node (lf 3288653861) (lf 9150449846254446313516) (lf 3288653861) (lf 3288653861)) (node (lf 13490495625) (lf 7822338331533634011208) (lf 13490495625) (lf 13490495625)) (node (lf 15906676963) (lf 1130514568285077542) (lf 15906676963) (lf 15906676963))) (node (node (lf 112710479093893) (lf 918833289358835764) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 12819226795) (lf 7527172400960118521908) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 8265123246295321624660) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 1103512764549021776) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295670917) (lf 954875276826345483) (lf 14295670917) (lf 14295670917)) (node (lf 16711688375) (lf 900819989488533558) (lf 16711688375) (lf 16711688375)) (node (lf 122610110882003) (lf 119855224062042) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040505) (lf 7453367386077380771848) (lf 1040505) (lf 1040505))) (node (node (lf 1302679) (lf 9060728944) (lf 1302679) (lf 1302679)) (node (lf 97926681079912863791333380) (lf 918836587021303866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956933029675210) (lf 1103478675124649996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457325) (lf 7010456384819777716246) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 8191210143922015158310) (lf 9463472261)) (node (lf 102816082665643) (lf 918828890439909420) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 981894677043822664) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911075) (lf 1130507971886301232) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302673) (lf 837769590141796359) (lf 8191327260602071187536) (lf 1302673)) (node (lf 106114751766673) (lf 8486466143189543338036) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 1117009263874359380) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 8190984947447971807240) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 981902372551442443) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998013082) (lf 9150548930943806783542) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443))) (node (node (lf 105563720745104) (lf 8486466129995403804700) (lf 105563720745104) (lf 105563720745104)) (node (lf 7822338331541218279556) (lf 1008908579568877626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034767) (lf 1130496975025029142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506491) (lf 7969759134248457289750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3187075) (lf 7969849217236121141290) (lf 1368199)) (node (lf 1351106279510409228) (lf 9150566939844758159404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 109959619412040) (lf 114912724082885) (lf 114912724082885)) (node (lf 15436906696) (lf 1103490773108179006) (lf 15436906696) (lf 15436906696))) (node (node (lf 5435957261) (lf 100063074762763) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 98964503085108) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 6272631650169745866760) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 1117012563684425818) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 1035927976967716918) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288969) (lf 1130480481410842632) (lf 6510288969) (lf 6510288969)) (node (lf 3162391) (lf 7010501415318493364236) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 7084360466799689891884) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 7896107289032050409536) (lf 127008023044291) (lf 127008023044291)) (node (lf 1008928926708973774) (lf 1130507970409906202) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 810742500255236140) (lf 8191264192615101841456) (lf 352267)) (node (lf 1433647) (lf 1116987273641852972) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1026932873683042380) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 1130525565414785092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422773267) (lf 102263642112058) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 7379562420672666271798) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 1117010363788755030) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7674611221371986198536) (lf 2039929) (lf 2039929))) (node (node (lf 19059154956) (lf 125353654616164) (lf 19059154956) (lf 19059154956)) (node (lf 13356277955) (lf 8486367067296275890234) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454570708) (lf 1103490769484300296) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522845) (lf 7969786150348663422988) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 819749698637578284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 981890280339488832) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859683) (lf 1103490771363348516) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 7969741127546529169444) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p38026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b490ec04901491e063c0921b90c21e428fdc4a123f548663408d14a42f05545e552158ea6217c3a35213810600fc05252118e122f3c3408bc8a41f1c243838d111796054c4e5520d80ba0104038519b8926466a905c48b091e3a123a1c7e101721d0c3ae52098e76481e3ab80b8a40b02e41e887572407214c3ed52018f0e206c3ef51ff80ae016470e519b81061c1c8cd51fd86fa14641ea51fb8e0e47c28fcd167053e47de014824ca3eb1c2417d9190a3e706ec2f251f18a6217a28f7c7070916123c8f6ce4b225a391a8c5c085231547ae8968e8ca3d335c48f3c0ef23c5479607d80fd2346376a87fc04321fd4766072848523b1475e8eb80b8a3b7476c2428d86a3c7010403751e18082448a8efc2a3235147763b088530ead476e14391d11b0e476605c86a123af1d6c15d87a58e821e928eac191032a374a8e9c07d00fe376a8e8c0e501c2361a8c4c0e92311473e6ee81911b8547366ed81911b7d4626041818923111d7e42f875ea397017c03751c98a3204d28e3c2a300be0c3c10a4771907e1dc28e2c1a101ad470e31883d4a38307ac66b51b9861e0d8243ec1a110fa46e41b891bea35b060c8d651bf831206fa43ec87d237b46bc8ddc70b0e1209e413e8087053e44f28dcc87d0e161c2405d80bf01820d9415f80e904f246de13e913d83a6093243ed19d1c7621f48d78e5904a636d4074919d1c7646bc72c887d04a636d40418251227a3842878c44d0e0e44b423484651d223a0c750805909020de41f791b31d4e12742f285e90bd6143487851b590be1f5a8d9c48100b2065405c87530eae1cd439d87f10fb612d42de83cea36321843aa51af83421c2414c837306c946b63848707235702140b751a98e1206841b88364a34b039c03751a3834e459a8c0c103027544f6024818901491e163b1883f0f09284e384919090fb1c240d091a510fa0c6c8c091a306d121f68d2836f1cb20684509913d0e1207f470881eb043e21f471391a3234f0c3c1b451a38182468a8d2c1a10e120d9406080cd23470a8c14c8e271cb2088c10f8d931c22010c03751a1828201c42088532a33f2194424519d8e1246560439194a337119422351138112444a8ccc03f00dd20d64318834a32f0c4409d518b8e121c1c8c55195853e09228b5d0e51d4d0816026916a83fb07f400b8204a3271c24188919186e20d828c7c7090e0e46360429173820a05ca509ca13230245ca8c5c10b02e5462602380a4a30f1c1c2468489230b3a448968e98a3031c2406580cd06d145ce5099181230a0a8c14c8e271cb2088c8b98d92a30b284c38481a106d1460e8be8e10a2e745cc03751818e1245fe05f80c106d145f60e88214a2f706ac09d4a13a2ea1c1450951738e161b1435b8043008a18ba8b8c71f1459284e8ba916322e20c7c18e8655062245cc5098a29057239648bcc29921e945ce75291731d420fd41fd8e911d0601841bf9160a2e73a9438586c50d6e45cc7488061080a45843179177803200b40fd517387f20fc48b98d92a2eb458c8b751739d06011420d51718cb645be541916d8e4229fa8b4c70d0d8e1adc8b4516b81de01ba8b4c3b10a15459e384870722cb02140b951638e3e1c9c54051618d8e1af41f283e7094214da1b1c4a10bf90d861b180d106c1457e0698364a2bb1b5c1d685b50a1545468a887b8a2b7076c0ee86d08133026423d515982a605e28abc8570f53218c3d4451b8dd60f2c28d5155a23200ba8a9c2b914dd1ece43287b2a2a321943d3514f89b213da8a6c1330609213642686b28ffb1de43b4c8590ff91d163a28768a29701b42a78ed0a293205440e87bea28f1fe4406c865101920163fc886510094516384833d067e0b84123514385d645063bc87ab90b21eaa89fc72114e544f6539872114dd44ee014802b0c2144e6377854b02661472269c29d048d132e26580c309a544de2a184d709e944d600a802b077d44ce19e8341010e074c14f8246a263016c078806ea25f0bdc0838120a1d30e1c874512d8112126c1c3844aa257040c09051298c821b42893c121005208021a0c7090681449606180d30381448e02d80ef00e14486030849b223f0f9488ec6410c961b4288dc0c9019e00ba88cc1d503ae1b4229ac6f70a6a018424d83e4a22f018424d83e2a22b02246c79113893a112a888c6f30bbd443e17c81208847016c07b842300e1443625280d6a217042427851098b6211da883c6bf0d9614da2f0c49703461782882c0ef2207016c03751018b0e439487041c78b6211ea0e1c1c7017e070a87fc05b084a01ca87ec5f7092e134287dc70917a943e602d90f7883e01ca87ac0f521e70dd416350f1879e12d4877c7d721db217c3f850eb85361a62874c0890936110a29dc53b0d8214d2873c5f90e2943866c1858b1b1d17c60d181c10be21c522f1c08907024382202c49500c210141bf83e48bbf178c06985dea1cb068c2fb90e3892e179220dc05b01e6106c03850e188be124c22150df83f207cc01750dd8cf2436e36386b921b316e438a50d78542092286ac8571043218c41050d38d8e1ae433c90d18b621c52867c42f0b25433626084c901ad432e088816ca1934324654854519b943262a485551931431e27184e5005d40fe84d90910c6e40fa862c1d9053a0872861c5bd09ba1632860c209044d31e625784b318f1) (ReplayFast.packedGroup 6 0x4a5e3e5875084db46bc38686b70d8e377c07a92971bb249c4110828f0206375c17c804d024e048428581750c5607f4100824f04da09840e48d971bb6474c06d8033046e02443a7c79510361d3a94bc297058d4a566eb929381d609b41605291861e46bc9444c178e42305a90ec08301d609b490e528f80864412946c26d05914a2e0ec829d04994a266ec82231bb91cfe3ca800f10361cfa93fcdd30e3a375293cc2970429496e3d6878d908e1e320b7c7070e1205bc042925a82df05bc934927924ba36dc93f9283a3f2359a93fc1451bd20dd46ee82251bae0be43828326a4db02fc06591e2a4bb01740818b0f833e04ea548c6971ba9284e14b917c920b08946eb416f920a2c3c5098ddf06460dd43848a910e1638fc0b7819d235a37ec13e81e714152c3e4828b0f24da377c38488f524b949b6384836f06c12c3e384890511ea0be4587928306c12c3e482870b0e12377c9448e3f24b22e0413e82af14152416936890525162c3a3dcc2cf066a1ee443287a705d505be04287070e161c24155819d02e605bc8d68029003a00540db81fb00de09e46bc824d04460a7470c407980f2385a482d26d24fe2414945c3712513377c0429282a50f193c10d490586521c241908361120a49746ef480f90c6203a93fd27f0dd20b4438f9287066a1ee43dd886510b21e9c3db82e9060607ac10492890e423552944c7211a9619546a05287a4fe2b6e3908adaa50b103c266527fa4fe49969328d58a50749741b88ddea4ff0b449368c17066a1ee443287a706420bac56f526da4da1c241b5836124fe04b46ef86bd0d8e0ca494185bb02661c9467c85370ade1cc46995283810a1c1c3848e6b035245ca940c75b017149fe6ef918b1b891fee43187faa4fb0b3c175527b81e2478a937c24d1c5949a61b5870924de49a487d52798e1249ca93bcded1bba1c1c38490fb0e3a37ac8728de724eb1a845e85273a4de2e02938cdd91bbe1b2435e87091b6e0c6417f8af724df49bc1a2834b182d49be5b48347161d49b63928b68a4d71cbc6ab526986922bda933c6310d2549963938d56a4c70b3c17452619cc6122c736525f810a4976383870924b706748b9518b834a462a92cc0850e0e1c24082818502e1495e153925389321a5a928cddb0cd23792870d0e11acd490e3248694a47f297c2e38a54a46b126406b51e585020a0c70951cd894a17928e4c0551c7238c48f28199239102ce15580b314ba01e25fccbf906d146c6246848924a1468e38481ab06220da28cbc0e72425463e1538696a20301740d5919697f3034c34b4a7b85f207ea059c0b314bb0a9c8d440b3a3f202cc0c787070e1229ec52e8a0b044605548c78d6694f702cc43e919d232646a406380d514f648e48e64a7b8cd2088c0c787071ac6360c0c8844b1ace00ac8b340b3855602ca39cc237017246c43c84735a48648d46ce42b180b603cc2128074816b1c1c719912d1c6102ce03c887d23f2464c14387090e0e06848d483710182031c06a829f06c206fc17d817501660ac48dd80a3235a111c05a873501c247446b88d67220219a415b8bf88e6b474c91f40b5a3a637946e68d8301fa038439c40b38e0e02cc05a848509161244247874114f61cd43a3873b1d26439474b473b8e0e111c920844d0066024a158c70906e20d8417d91a9053e03540638057050e1c1c158842b0896491401591a323a602e43ab873b0f06088c6b88741247b073c31b820a85630ac41118d82856305d4384837106c20bec8d4829f01aa06848c98057050e020492991ad247a19a4158923f8446358c6b380fd0e710ac638380e123a2359c88082b114b91ce602b8707017247743aa82230a1a1ce46b385e90eda43840ac523d9b7e479491e923ea4a702040ba81a100ae0a1c92680b90eaa1ce43c892531b7e47940c0923ea4a7020414381cf0cd2088c11b82531abd493607080dd1abd492e10f82231ad5490e12b82531be547e602d91e694f7015c14387530172122c24782230e831c1c6c1912d1b0101e68c991df00f2490c43e87071b7a1d040c781910332376471291a9010a459c8d690e501aa0a7c01591bb1b363884709844b04a61a8470f866914f501e6384807900fa01fc6ec8e13034e47e2921c0d901c235bc02d924c8e83477c6de924300aa21f492782870e121c1c05c875b0e8221049298e13034246a41b880c101aa0d8417d91dd0a1a492c2f48e1d038a389489685111c3e388c33485fb1c421a8434685c71a2d49563348e1ea4a71c24043829f049209348dd8017003e074c6f88225234a35ba927c707249d494670f912d1c39493e24284911c42439471251dd80aa02e48ee8134a49b038406e8d6f2332366a921c0fb01fa490a925c7070a1a14642f48e24a493039405c524790ca1ee2922c0e101ba47448cd8d5ea487468c6ec52418e0e022489684471b521194744523f81021c1c8e68ddb01721d543ab87390e761db43b08159026a162c28685e91c7148f68ce80d901ca038406e8e351ae236740d0837100b600fc0388083015248ee26181c4a473069c8c752378a22333a91ac2511b3148ce70f86371d0948c64308748a45f38848cd8d9aa45b1c1c6ec8de50c6e44b46f1522b8a5217f2914c70701ca439471052279d1247ec74e52259b5247ec6d852238c2e467e359919f103d488638b8d1aa43f)) (q (ReplayFast.packedGroup 6 0x73c198824f046916fe0d18dea880b49a417f92af051e0dac096819d01a6034435e87090d8e16ec2df84050e3a0d1c2e38ded15da1a6c323853c880b0674383870b080a144428c85bd1bd2378c5ab912d0bf637942178b27252a4422202c8e50b7604b40ce818f00a61c3438386bd0e161b1c5a085370a7a44b46f28489085e2c9c96b80b923ba1d5c00488530f06082c94a863108f2101423b52d7833a034c05f80e31bce4b562fd840d09a116fe09685bb255e063c38386bd0d8e01f407e858b25a60d1c0a989b503662d5c2de85bf1682477429b853d01c601a48968b1f081a3a4a969c0fd00fa16ec096818f0d7a1c243638afd0b9217042e391dd15e22bb429b856d00d22b9a8c9c12d033a034c06880c50e0e1b2435e87090d8e37648d481a306323864712919325a2162c70f912d0896387429e802d0a320934709833115da0d245d752d18e0e1c24957834506922eea8c9c0d101a6464c9684b078e0e1c245838bff06962de28c9c1a31c4a034409691a91c321b2435e8319033a376438387090d8e1c748c98e1306622bf45dd858b1c3e04cc896853d175d464e0d18e2501a246a470c871d033a376406980c50e0e1c24126802d03a6112c6f88e1f0b162ffc1ba9192a5a31a5c713510f809a443a967cb650d022d82966c331069d4b2e06980d10d2d49be06880c50e1207240e7926ea59314342f585dea58f18c434d52c59c762e2c7085295833a03441118221252a3772961c28b050238fa328c6510d354b063348e96a3631c1c8d851c3852638ea6f9d29b22fa37ca10ec0d301a2032c06287071cc644b42258e61005a0ddc28c91c3043945f606880cb22f9460e17d80d10196460a95fc3f307a14af63188216a5770d4c95cc36b058d4ade06980d1256b192434d52b38922461a957c7070e122d2c1a38aeea55b02fc06882c6a54b0dac12782c0a53f1c1c244848d1b9a44b46e5528d81b2036c6cb837525191e563ad8235055b206c3ca4065855a0884111806504fe0a3c144913d253e46bc6fd529f97164a668d78e2ca27b1c246fb8e2b0f93021c89e4065855a1bfc03247c5839e1f141a7835306621c749538dec8f8b1f143e4885310361e0c3ad820b017218c424890eb230d1ade35b8dec9717074c94c4a93852a1a5a53dc7db079d171602e81ad0a4a04f2032c22104460194033806d0d921af42e291af06ea03d419583290632067c0df82f9031243d4385829504f60b2235bc3311c7517166fb85c51c7e0dc417c832a8b8b014c1a1870d0d6e1b2435e870b0e121b1c17c804d06560c9c1b592a505f60c646d0805d2316040c0cf912b00f63774093813d02ea06ec0c984f314f609e494e81fd069e18ac3e4850b103615a4292875b17262e2c72a85c5017129ee03d804d05f2021c0e98a7b040200bc12786130c560ddc0488e430e960e843e9c8530fa50ab603280670dfe014c38686b70e161b1c92f8dd9255a386494f8103055a01f40cf92af1526385c1128df105f2013488781270312142c31581fd04024aa60e9827895272a4c954837501ea02e419581bf0ea60be40ba818910be37c46cd87470122093c12a82c125630a5470942ada55a386415692af850a09fc87a8e16a55b46bc8d482a700f114a60819100855b0ab46cd807b1526019c03686ff00a64a7c081805d025a14fc0cf8147027a1dac28685290a4a1f3470e8e2510ba123438080b90dbe1d741e987cb0fc14a7e36486bd06320c9c19482f906ea37c48c9c2251c2d2a4e5498e190326065c94f4a93a47237640c891931b790ab692c8dd9055a2a4c0c881931b7a464c70c42ada55a385c1128285055a47946f88e1904ce02ca956c27f01d64aac709828b1c320dbc16352ab81061c241318248952749646ec86ff0e124aac9568df105f24a8c1958e1306e23864198871f15254ab692c8dd900fa011c033806d00a607941128e17255202e43a9875710be214c3f887db255a141c20e85850b0217ac28692af077e113423684b51c414abe1bb837f079e3872956d2a90d6e1b143858e1b0c5e199432e84130c6238741bc83d0a5571bfc173832b064e0dc495252a988fa493c71392a785361a5a952c0470d921af418c81892255485690a80b8a547012413381d303f54a863aa80b8a53f37648c58dbca53b38ac1988e3ea3731c248dc529b810e2b7294cc709010e098412551c783a2471a948c71f1a8d45ee081805d22f54a2e1988234a4f716f4694527780fe08d2136d25f04d93466385870904fa09ec67cc29504992b76384928a84db4a0c1368ddd02de088c6ec83131b6e49ec67c850d02de09b46ee92911bbe088c6ec83131b6e065c14282251bae013417c805305f61c14195836b1a322b741a987c500da214c62d87610ad204d407d81269a3305bc1368ddd2522377c1118dd924ee316632482a50d292b7629f87070e3e2b7468c806d24fa31643d885690f9a32fc401914e99f34a64382929b19ee1c7c67c529b84da377494c870502de088c6ec83131b6e1c1c94d85df0b0637ac20985191bc54a6e036826d1bba08946eb82f90e0a0cac0268707037617d40958deb0ae6316c2e38c3ea53309b46ee82231bb205bc1898db724f705146f4426d84da49c602d927a84db359c1ba826d24e24a646ec82211bae0be4382832aa5330c4c0b75271a35e49c414b80f5058d) (q (ReplayFast.packedGroup 6 0x38c06d80d301a21c1c38481a1034602c49208ea30d2e10140348e6b1d2e3a9c19887c480d31014751821d01b6038c06980b1248206843838709246e2ed45dd80690e3a4bda034cea30e121c1c91b8bbb01a2034c10e80e30d2e067c6ea8ea100d22e9c28885c31d4a17ec5d840699d46067c06880d3043a038c05886971d423a440d187070d7a1c243638537081a01a45c45237880a0344069821d01c602c434b8ea301b649040d181a1033e1c1c35e86c7066237147368e630cd24a7c29b92371cd14a7e0d080d3043a038c05884050662399c94f8e60880b03440698405043a038c05886971d46068c0d0819f2536032c3838e2d1c6236fc71c8e3b1c6a1c7496a8cd50a2238dc206930f8c9e0fa296ac0d101a6101410e80e301621a5c94d8e3b034238b40d18e390e3a067c71a8e311d461c1c35e86c70a6e10340348c409d47087406d80e301a602c492081a30342067c202929b01a21af438486c725f64be498783310d2e4c047518e970e3a4b5429b8e950a222eba96ac0b101a6087406d80e324823a8c749929f1d093a8e05881a3043a036c071819f261e162c74692d5028a3a8a96ac21d01c6068c74e80d3253f02fc96a49058bf61342058c1a30342067c10e80e301b6101494d87070d7a1c2436383c90a7a4a7c058931126260cc45da8ba717764c54334871d0e7e24146e953159d4e14646ea53138d8e1af41e4853d0e0e39ac6e28e6d1cce369428c919b25ee333a988c6c70d7a0f2429e87071c5a36fc71c8e3b0a321c7466a40b1a53e1b1c0d186bd033e0f2429e81a1043a038c06d80e1080a4a6c986930f255e0cc4482873f0b1602c472a4905a5262414972cdb123363a72482c70912094a4e6da919b1d411cfe74c8e970e3a4b92058c4052536087406d80e303464c340d092af0662067c98780fd253e02c40ce91d301a20df42c58ea71b6219a439f8e0d243a06c494952af9cd6399c6d2858b255d4c3e9818d9523363742986ce391b3a38d42c5919b1c651cfe0298035039a1cfc11d530b9cd64c264628e62a60f0cc40ae53059b8a37346f9843aa5831c74960517d86621c248be53039ba6162c6e653019d4e162c8c252ff9baa122c6e652fda53638c432880b5091638ea979d1c325e546163839184a5f71c1c7308e6b225a162c73152f9816a162c71c52f78cd2398a97ac681176d4bce716828d1cd94bc6225918707023972977c0d121e949fe8e987070e124bbc5dd815d01fa49fa977c6b7066236fc71c871d0a32173a10ec0d121ea0872976c5070b094bae2268446a5d3113425a434f817e034416242c184360b0417d836b069d4a9602980b90eb220fc3e3875710a61f6c3aa88610f220fcc1bc83d10c62085c10d81c905f608d4952834ea5cf005c10b52e58d8e16ec35e83c90a7a1c1c3848bbb175e162c28c8dcca5c3101494d819d25b709b49288deca56f36ac6da858b087719a421d51c38516470a8c3c75710a61f6c1bb802d00a60fcc95e83d0a307112c71949af83460684735421d880a08744d791df1c7d26be202929b043a38ac0ce8ddd0662034c06887070e1226bc723912d1c96194472c917d8cd21c645ea4df385160cc4005800d02ba10cc11d49af833a08746ee8405253638ac19892b71cb20f2435e87090d8e067c0d18dc30a7a3954482c5190e3a2eba10ec405256e0674202929b23a6014c38391df252a24140d18ddf1cda38b4735819f1b8a03f44d7821c920b4b6c202929b23be4a548c1890509164b82482c1a3080a477c94d929525b6460c0ce91d3031e014c05c8759107e1f1c482871d0b7e38e4198834f05f645f41128e0c920b0674202929b23a6477c94a818f00a602e43ac883f0f8e4b6c1a982fb06a224141128df2920b0674202833122fa24128c1c19d080a4a6c8e9818f00a61adc0d18ea7230e02e43ac883f0f8e0d3c1129182a5b7014c0ce840523be4a6c94a836d25b54b86383849125c14b8e1288a10a5c3123c0d19192a5bf44b474b52dba536474c38381a31bbe39b47168e6b033e371407e821d0cd2162c3928d1a843b063c91080b90eae214c3ed87071cc6087489682fb1cc24b4e28c91dca417482c74884871d314afe3a980b8a55f466c731529fa56e101294ad2c3050a38b2946c6471c8d48863838489091a398c8968e60a3d747ac14882931c3147ae713828f1cd9464e8f58e969b8f1c1c7168e330e3a162c68a4a918c6e4afa3e2c669176910160cf840501a203143848dbd0f8a36fc12681d3044236ea3e2c40501a6034454884051b7a0a240d18dd3253e06746db87070f8a37344d7c58b118b19a491047c5833a36dc03e818f01a603140298707225a111c2258dcb089a00ac00c8377070218dc6e3803707e60f443eb87db10be214c3e78757073a02e427980db1b2a062409144058d921af40969193080a4abc1a1831905fe0a3c0ce818f01a6014c1118221135e16fc6ee8dd706ea2e2c94688c50f8a376a4d7c22104460bfc14781a3135e4a541ba8e54935f03449698331227a0dd45838b1502a617044d781b316114b4e383870925a62bba957d193255e088c71f837525b54b763348e2c880b10141b5919301a2088c8d492db817e03441638e3ea5b3218c96bc84b0d654abe06891a8880b0dac8c9812d0d921af41a18319080a068c94ac0bf01a2088c1638e5491cb) (ReplayFast.packedGroup 6 0x4acc03e8195068647ac02980b90eb6206c420875310be1d1c35e8707043a44b4362865301121c2497c8e130c6e2f3c34781530d3a38d4986849300664bac049436d811201f403487070e1238ec124824d049e00b40e984491c2211348788035012a36d210ec58b043a4d142c588ff1c66087413f84051d324acc0ca807d00a60cc438e922b052e392c07080b90eb220fc3e3836d06a148ae202858b1d3223fc719821d04fe0334959819500fa01a4029922b00ce02e2915c58b1c3e1c7419881950eb220fc3e3881906aa0d4417d82ff26061cc42e689018a1a050247fc21d0b164d1a39fc0b90eb6206c420869f0d1d087610e84050b163a64959819500fa01a4029922b1c660a3439f88ff1cc6240405c8759107e1f1c8ef92869203038497b48ff9c661c24198871d120223fc9a0c0f701ad1cfe202858b1d3248ac719828d2566065403e805301861cfc05c80e121e6392a39fc4050b1648ac719821d00d21c2439f93411cc51cfe3ac883f0f8e125474280c3019e3a6414681950d7a1b1c198871d06aa0d4439f82fb06d605040e285fb0a654d2606182c6a457162c8c1421d880a162c959819500fa01a40298e9301c6087413f80b90eb220fc3e393471c6648ac9a2ce6305460a648d4522b818203342c58e931d321c24198871d24560a5c9a2522b8b163a6438e83310d8a1af4384922b0ca648cc5e75347818e2b7414a91a8843b162c74980e3080a3a64959819500fa01a4029821d230638cc14680b90eb220fc3e3928700be4d1c8ef8e62a68f3a4c74c870906621c7448080d701ea4d1672593438d422f62943c0690e12387c9438e6326460d92943c28d032a1c24198871d120223fc1a880d701ea0db472551838e12460a10ec58b1d26038c2028e992566065403e806900a61c2406780c3094e0f2410e8e33051a02e43ac883f0f8e4a1c97d934186d20d94991830f1c3d4c8e111836f1c954a1e2c58e99051a0654198871d06aa0bec943922b86620654146871d06aa0bec1a8836b0b161c3470f82ff2606050491581c4843b03242c5870904391016202932326824c72991c4052682494c202932326830a6c152933f9caa4cf61118e24a6474c8c34b533188fe014c1be9330a677014c998c3f707a14c8e2028e971d3a03242518e8d267639ac98d8e392646468c8ea532387ee101474b837d08fe014c9988e9708fe038c03e80530fb6214c3ab80b905024c8a99dc40509463a341fb837d019211fc071807d00a6064c98d8e39051602e43ab88530fb64cc61e8931f8c621a5298dc70915ba4c7a202d31b080a0a9414d827f01aa031c2c5819500fa1c1c998912d088e466c22f844b06ee4ce43498631262e4cde029848d24124cda99cc0e101b6368299bc0530fb60f441f98e1b0446390a99ace2b2667088c7095331854a0a6c8d4532f888e112c22683771d454c6e20282a5053609fc06a80c70b161c1c8d4912d088e112c226837726354cb63f884b6a6374c6c995ce21264f088c727531b9d464c5e70e92218446391a8d4ce4b0446387a202d2530d2e10148d4858b032a01f4034870908fa128c24f8e851cc64c6c74983692606038c17d80fd0a32477414092f6a353162c34b87090192127c10e8e32880b494c202440d8e12021c126801f262d101698e840505164c9c2c58195081a01f402993031d2603f4071848301721d4c3aa875710be218442987f10eda1e443ed81570d2e3a4c24180e30192033c06184a31d0a0fdc95e9221046910162c5870723521014044849f0042112a993d253264d4c5e3858709010e092412680d703a64c5a993c05d081a1014145931d264e1a5a994c48301c6014c1fb84bb0b7a0f4a993c07d0b163a4c071819500a6120c05c875710a61f6c3aa88610f221db43a9885f0fe2017403480c90186128c74283f7257a08d4910815701f6002c992c3cf2643143409e52bd80a6072400681cf07a24af470f522182ea1c34385824f24420294055804b08e1488674984830e1a1c2c38484771b56023c5cf85c1096910162c591a92626101405a51a98e1238cc8c1c087043b2b7410e440d881a460c15393211cd5460e99091a91cd510360a9815500fa014c8c1840d09524c9413f829b054e0a849578e2d244238fc06d803304a648540484a5d8042035a206d18300fa1c34383870b14ba022424f8447089611341bb838108f6022c992827f054e4abc20692faa64b4c7452e52e184a202ca52ed1830b16297473151838b161c1c384833125c2007c00d8021019a033c1269182a64746bc72a53218e120cc471c808715ba0a8498fc24d1c4a074c1108e0ca63b127c34b531b9cc60a9c8d1531981d2035a97bd1af1c954b862c5870906624b8497c808715ba0a8412681d326264bda98bc0ed04f94c4e3848087054209340168707093e112a97bc0b11c3d4b86198858b02a6055403e806900a61c1c2468405095203dc24c929f1c664c34044844701b600cc06b844d012609fc90a44058b1601a438687070e164b54044849f088e112c226802d06ee0e0423d840501d23a8c06b82a11c694b563848e33010e2b74150821ca53f126491bc2a10d2d3a8e03e840d81c60fdc8d944058e1209fc14280d7049a03ac715421d849a387c0e980b184423812034c0d101a6067410e80db01c601a46cb8de723361a5c9704069843a)))) (q (q (ReplayFast.packedGroup 6 0x284e20292b3012e087439f82b5142616221a8c08900a61c1c1fb91870cfe0d428c3c3f70112014c383920e942701a414b8a5d00fa06541468a131d4746bc7334a138e0e44b48e4805301721d4c42f87f10eae214c3ed80890e0e0fdc34e8351897612dc2de844d079e0ddc22442b5832a01f41988a13052e461c044870714260354225838106ee00b414b828b045e44b495980530e161c2405c8ea30ea61d5c3ac875b0e3a217c429883f10361fc43ed87c7108248bc1aa83512346466c13c8a1125d21a3c95c82b51c8d4ba617d805f0c62086295cc0530d1e0f4415a83f31c85284e033828b00be08bc383912d01124acc03480530e161c2405c87530eae1d6442f8853107e1fc43ed87c714263a8c38e8351245e468c8cd85e3092609e422380d717b2284426282b51c862e4c1f98e46a3471c248d18e4ea45f1c245ea8707225a0224959805317b219fc3508e4707ee483e99d83d306ee16f4904d2e908913a8e959828b00a602e43ac883f0f8e1d5c42987db0ea6217c3f887470e0e44b43848e911cb23a8c1b6835123470ae45ec4ea381121c1c9498ea11cdb094c2498a91a5d64a1a509d2b300a602e43ac883f0f8e2a4438e835506a20bec1b5805f0e160b1c0758a1304f60b0a548c06914ba4acc02980b90eb220fc3e3875710a61f6c3a9885f0fe2017c383912d1d223a841b6835506a20bec1b58a910c62086a548c05301721d5c42987db01121c1c99d83772692112a39fc097043a10147518e6d1522038406d80e3255e0a6439f4a91880a087404b8ea31cda1624044870701aa112c1c0837704fe44b4959819500fa014c05c875710a61f6c5488299262e4cdc31b8078952310142c4805325f638645488e5c9cdb022438380d508960e041bb827f0d7a44b436286532566065403e80530e120cc473680b901b6038c92092930e3a2f3c31b922e9cdb09fc35e86c50ca6065438491a30eb220fc3e3875710a61f6c35e86c50ca64acc0298e271d223a0c73683f30b8e0f3a751c21d1d46482407080db01c64abc8d7873ea413025c2028ea30b120a34383821d225a0224959819500fa01a402980b90eae214c3c1920f262e4ae49048493089600849a052b9a56601f40ca8589051a014c05c875710a61f6c3a9885f0fe24ae431b869d26514ae603c8e18a41f1014959807d032a025c7518589051a014c05c875710a61e0c3ed875310be1fc4383821d225a01a452e92b925ee483a986c6372455483e03e8195051a014c05c920f24554bde383912d06da472295cd2091d11483e90791c8a45746bc70c520f8eb6206c420828d0c6e4d1a52ec0890e0e2972904c28d00d2014c3848e211cce073c31b836905f6082a8e4d1af1cc13a8e20286bd0e0e087489686c50ca6025c0ca807d0e120cc475191a38e3a4bda878c38101d611ea751cea301b6038c9494ea39c4e0a2c35e8707225a1b1432992b300a602e43a987570eb2217c429883f0fe21f6c3e388ff0e0e44b47488089256601a4736836d1d42297624980f914ba112a1b6c05307ee0db2736c709179e08241aa436d81121c1c2e385c1079e12d41bb844d0891025e04b836d13934a6c8ef8e2c86db025c1b689c9053e0a544e7ce19044638fa4e4c36d080a025c2c4821d245627248f58287052246bc70b49c98e0e0224384824d005a1124226844b0926074c124824f0d7a44b436286532566065403e805301721d4c42f87470fe24a1c87884690146273c2e089c9241e12e471086371d11272634086832422054c4e4458990fa39b21b6c0970e0e087489684052566065403e80531c76384c71682910b1248ac904836c8b13025c716829926690db63b080690e120da417d91c9234636fa04bc21d01121014959819500fa014c383870b06da035413f844708961134016801906ee0e0404b929b052e4be47178e2b1d4600dc1f980e1261a02e4045875304f2217c3a387cf012a0e7c39a861303fd025e10e80890e0e0db406a844b005a09fc3848589052a092c04b918781c2038c39fd3392336393a04bc24f080a1af4383821d225a1b14329808908960e0422392b3032a1c2447f871d139e12a48cd92f700fa014c05c875310be1d1c0448707088e11340a980970e76366c6d086370e7d273e386870b0e1211ec0519345139d23fe713884f844639622c4c21d01121c1c1b680d508960ddc223844d04fe101497c8e3b1d4623fc06d930c86db087404484052566065403e80530e0e48ac1b6805f25364be48e180b90b12178c2498e2f230e112a2c4d29b238602242c4858b0e0e38d431980c3265d18ce94d8e35256601f40ca8053238602e43ac883f0f8e38ec38e87090c6618d49a18e2a8c6b4a6c8e192b906a118ce94d8e35256601f40ca8053238602e43ad881b10821d6441f87c71c761c7419793470c6218cc31a86b3109e211c41c934b1c561a843398d56a697017c10d82fb25754d1e34e868ea4570224034870901b2038406d80e3261a093400f80d70926393c9558dac86db10141a191eb0d7a1c1c10e912d0d8a194c04492b3032a01f4029870901721d4c42f874706da1c7447f8249049a00b40e9844924564d160a992f797aa2f3c33f8bd8a50f00cc04a522b889a093c02980b90ea6217c3a386bd0d8a194c04b90f10146273e4eb89d30cfe273a878cd9b0442366247fc71d080a) (ReplayFast.packedGroup 6 0x499e9a591a90c6a0a2c03e819300a602e43ab88530fb61d5443087910eda1d4c42f87f1066208bc1a1809700d21c1c6f9933723861a6c2f482a90a1a499c1ea534b812e4d2c14b92e71d32129434b52e780be18d4145807d0326014c05c875710a61f6c3aa88610f221db43a9885f0fe20cc404b80690e0e1c246f9869b07ee4cc442783cf0c62113421784510a1a4b9c47a82390bd2093c06184a5015236d29a5c097269610b474c534b8c6a0a2c03e819300a602e43ab88530fb61d5443087910eda1d4c42f87f10662025c03487071be64cdc8e1869b0bd2179414d850d1d420f3c2f9934787f23a9299bc06900a61c1c1fb884f079e10bc286823b0bd2073c2528e268d3701a40298707238617a42f2850d079e0f541fc86310d364b2675085f31d49470e24b84a51d41213e029870707ee0f3c96484b48c6b064c04b807d0e0e1c244278089225a1274225802d0c6a386c56e9313049a0a5498b848f11fd386e383842b016a12048728e348c6b1c1c034849d0bd21434044844b07020ddc016912d0686014c384863515ba4c4c12691eb052a02e43ab88530fb623fc98b8053079e0f541f986371c3518d6383849d0112112c1bb842b00a602d431a87db10a61d5c05c827f263a470a427c0970e0e213c99b848509164ce68728e92a66f213c1498193012e01f403480530e0e02e43a987570eb2217c429883f0fe21f6c3e39337253638cc95d8e3123f612846df85e90a46051471b52bba536014c383837d0c6a125c95d8e351c561a841fb84bb25920f3a31ac06900a61c1c2f485e50a1a0f3c1fc83f70c694aee14b837d2536017c14980530e0e030c24b8e3507ee4cc41e786310a1a177c2f5821b09760bec34192baa66f213c1498193012e4ba401a9337012e4ce49a2c0690e0e38748fd84a11b7a17a429181451c454ce60348707267203542f4922123f6148c11193439ca605146e15341a1ca3a2299cc08700d21c2c3848249049a007c0e9827d2442128498c53378526064c10ed1a900fa014c05c875710a61f6c034870706fa087470b932901aa17a42f2850d079e0fe41fb932f9c4617cc7105329810e1c2412681d3264f08946f8421d86fa014c05c875710a61f6c03487070c6e4cc41ea850d0bd2125c9934035810e01f402980b9012e01a438482951716284c124824d049e007c0e4821d1b3200d47424d9989420ad607a80d6806b1d5443087370ea6217c3a3807d00a638046d480350569087603e805301721d5443087370ea6217c3a38d99006a088470f8d9b06fa08726ccc75510c21cdc3a9885f0e8e01f40298e051b320df4019821d843a0242974c29300fa064c02980b90eae214c3ed80690e0e38cc70993291c6247ec25092e91b7d4ca603480530e0e0df431b83d52662143471a92fb892e17a2427c0970d1a213a97bd0e51d41213e71d808715ba389c95c884ea5d317a407e82ff25cb14348ee52c5892e17cc2f252b99c76021c56e8e2704424b12346c4a50d1a4abe15292b48d1b1c1c03484a50bd210b4548868d1cfe47ec291873f255738dc0a28dbe9cff38347428e3108fe4a7c7444e0d890e1204719929f1d252a46142828f1c2d1a36034842d032601f402980b90eae214c3ed868d262e23ce38384a50bd214340c9807d23f61cfc70984051b7d1cfe15086470d351a363838069094a17a428685e500a64b541be83d5079e18c41fc83f70d360a8431ace350be638da216c4a5254d101607e82ff23b9025e2028097085a1a341aa8e6b0e7e2a421aac63500fa064c19883548c6b036c07192e486ab3a9c14692ab0e0e44b4746848f0112014c05c87530eae217c42987470fb61e0c47983551caa18d45c78e9d2336124c1b68db0971f1c243508bd90d0e2f4231ac05301721d5c42987db0eaa21843c883d1044a00341bc8e0d046a39fc0e8862b00a2093c0ff43558e0e44b49558ea71d1a123c146805301721d4c42f875710a61f6c3c188f300be1d6441f87c70eaa21843c887f100d20a5c52e8e9d0c6a4cec31882170436072417d823b0d0e0d5231ac297051a02243838377001a112c224823b0186113431a8681096d23ce753828d1d1a123c03480530d8a1af43848e250ca6073c31b820b11e60f4c17d82ff0a1a05046e9468d812e10b471c808915ba38945c7868ca5571c1c8968e8d07e60fdc73f85e31d392e3e0448295263510b620280971d4e3a5c21680e101b639546d891af1cd6284c71c866906622e3c917c29721e92e3e0718e9d171e468a907c68317a12e3e384806b081e2e3a8d1ce251d4e1b1435e87091d1a461e3298e6d8c6e2f22509c295255510b604b8e97085a39ac5098a91a3be3892509c0970e7f46bc346442d880a025c753842d253645f471c442d880a025c753848b00fa064c029829301721d5443087911c4a10b471c86690662073c11d442d812e38942028ea7091601f40c98053052602e4216868d84463952216c0870eaa218439b875310be1d1c04b807d00a61c2414a92ab049209346d8824f039200cc15ad287012210b410ec151001d025e202821d012e1cfc15a868d01b6038c8ef92ae8d1b025c202821d0e7e0ad42c4828d01124acc0ca807d00a61c1c05c87530eae1d6c42f885310361d1c3f887db1082284c8ef8e3f25f60d447338e6d255d0db61298a9086a30db435083510d19)) (q (ReplayFast.packedGroup 6 0x1f5c3ed885f10a61fc43ab84bb096a114421789950172055447a80f52655265694d828d0d0a36744ca80eb265543be31890ee97ab054404b8bd51d471c1c8728ea2a457123c1e4870700d217a428685e500a648ac1bb837d25ee48cc9a583d2a5ef1c1c964c089089548ae247870700d217a428685e500a60f3c1ea83f90c6e4cba5eac151006a4a9c2c4930d00a600d404b870700d217a428685e50bd605441e492a70b120fdc9158441091e1af4362865300fa2f54908c48f242243be1e990ef0975110624783c90e0e1d4c3ab885f10a61fc43ed84b5079e0f4c2268377088248ca915c3f702a20f2401a92a70b12123c35e86c50ca61c1c04b80690bca17ac2f4850d00fa014c1be83cf0fae1f6c42f88530fe21d5c25d84b5085e08e45eac15501720a4491542398e122f543418b8c806b054404b84a1006a398411c8e4723be47261118e1c8473054404b84a1239200d60a88097092e00d473382391c9e477c8c3c2231c4108e60a88097092e3a8c01ac151012e12942c4849d08fa01f4029870907ee00d41468239230e477c7318e3f0cd21a845e88d5702aa02e43a9885f0fe2483e39184baa30f025c252823902a2162401a828d093a128423e807d00a61b1435e87090ca646a433489c9017205545c6920f17a927263ab88530fb61d4c42f87f107ee014c383837d26620f3c31b850d1c2e177c350934c8473054404b849d2532461c0a88097094a162401a828d0186035403e87090cd22f544e4863126621f641628861049e1e4411c5187812e12740a89187253346bc731518788fa01f40a88097094a162401a828d00a6055405c875710a61f6c3a9885f0fe20fdc383837d079e14342ef85eb0d3a12ea4e4d20f179100d60a889c9012e129401a81510b121274250847d0d8a1af43299335043a05545c68b998c6e2e3c70b4b8d8e124b2210ec21d0e930a1c1488e16806b054401a929b253100d60a88097094a162424e84a1092e1b1435e8653006a2e5c3a48b8d02a246bc6d247498e1a1c2c045845108ee1d225cbc709266d1d263848b99173e1a1c5cb403582a2025c23e807d02aa054c3a4823b006a2e365099298806b054404b84a50b12127423e8d9d006a366a3a4c151012e12942c4849d08fa38cc70f8035852200d211dc03306fa1144049874b0e92214c43087db0fe6213a0a8c09700d21c1c0a880d901c2036c07192bd230e0cc497b8083047618d4995924121ca2e32949c2ff0cd22bda5c6c635068616ec36486bd0e123a4c91393531c420c6417f92a715ee19a47504635892e1284744423b812e054406d80e325ee020c07092bd230e0cc406c806900c61c1c36286bd0e120f2431a85e526564a9c11d92930ca6466c2238e2108d217d431b8e7908522e32995c05f052e035a31ac097093a18d297bc70721ca36b211dc707254e43947498ea10cd208ea95ec70721ca393a8c3c70721ca3a6e6d68a131c6918d60a880e301b6038404b849723863a4c7278dad142645f471a423b87921b1435e8709230e38820a8c0970e0e08ec215912d093a054431a8e9b2672488624292af23093a6e3838097093a44b470e8e9b254e488274dc707225a10ac8c28485268118d60a880970476127424784810c6a4abc74ac707093a4a9c73dd0e5265539e61fc83f31cf518d638392f7012d0546383809700d208ec24e85e50bd617a4286808908960e041bb8447089a44b431a828b032601f402980b90ea61d5c42f88530e8e1fc43ed8e791ce200dc0a893450e76391c74a924104a6025274ac3fd09691cee044870708960e0401084470e160a5c52e80d701d6071a0a8c23b01121c1c04b849d08960e0489680690bca111c22683770bd2143431a828b00fa064c02980b90ea6217c3f8875710a61f6c73c8e71006e1d5443087370e8e17ac0e78405001e372c0a885250e763a2c20084b49cf3014c42783cf07f20fcc73d85f31cf108ee04b80690e0e08ec23e85e9257a3a6c74291fb0a463a546e64651854a194274dc09704764af423f870700d211f42f485bb00d21c1c99c852321ca4d4c0a28e9aa6731c1c9a052bd8e0e121c2409338847718d404b80690e0e08ec95e917d1d0a47ec2508dcd0bd2148c74ac1451d294af611d809724ce4d4495792bca6a31c1c03492670bd23a449a88523028a3a929abc2970d2d4af6383809700d2499c2f4850d0c6a0a2c1989345080a4d4495e9355a51a1a4a9a9d2271ba14a36111928ca57b0a6c95e53519d2247ec6ea4405832601f420252bda4ce0d0c03486c90d7a1c2434b8e9100c247ec6cc83191baa0bfc461526789421294748423b8c6a0a2c03e819300a602e43ab88530fb61d5443087910ea6217c3f88331012e01a4383870924ce45f495e85e90bca14342f5934b079e0f4c0068379047639d438c867f172612ec20c8e92a6970fe41fb8e950be63a4a95ec635051601f40c9805301721d54430879124ce45f49a5805f0eae214c3ed8331012e1c2406a84971d260fdc95e8235049e4d3c72586a10e322f629a7c0c301aa0b129a6c5eb09754d2e933867d079218d419886c50d7a1c24329917d266f48cc964d2111795499e04b926725923a64973c4a5255d4b2631a828b00fa064c02980b90eae214c3ed875510c21e443b6809700d21c1c6f992e701aa0a942f485e50a1a0f3c1fc83f72591) (q (ReplayFast.packedGroup 6 0x1e443a9885f0e8e127425080d5019200d438480b107ee499c74288e5087210d433480051c0102c603e819300a602e43aa88610fca1e443b686bd094a1b142508653093a033c01a80b11d0a23946de8434816301f40c9805301721d5c42987db0eaa21843b6803500d21c1c38480b1066205745d980fb001603f431b83cf26423752058c07d0326014c05c875710a61f6c95c92e90c6e2e2c99880b082a312a401a807d00a61c1c0a883cd1c5e17b47358e191cc206548968e63254e47ac2c480b90eaa21843b687e51cba3a92717c707090611fc8c945ed879a054401a92a723d64af403e819300a602e4036875510c21db40c9803500fa4b542f6833102b605d40348e7a8bdb1c1c8968759107e20643aa88610fca064c01a807d257239c438e85cb188217b47178295230610d42588d1e9c5f02d471b8435080e113c71752d58eaa21843b68193006a01f4034800b02b205d473dc0f51cf54af638386c50d7a3a3474886530e3a345494bcd1b0cfe347a908c0f503810f360a8803500fa014c38380c901aa11f41e68e6b1cc2065489684a31cc647ac2c480b90ea61d5442f88610e8e1f947528005242223164628e2ca4231c2450982491b4a093c22880949d4b10ec21a8e2d08a2284c6d24e5d8e0e44b4731803500fa1c34385837700160dec0ac8e5d044205d46fd84090c56014490e8477078139c674b8e39086a284c2288db0879b054402980351ce211f403e819323d602e475283cca4131d5443087910eda064c03e9185257237cc9084ea58e0e44b43ac883f10321d5443087e5032611f401a8ea524224824943c71d0bde172a904c47d01aa032401a807d241148463aa88610fca1db40c9847d0186032401a807d230a4ae421a8331089a113c228815b1d0636d40ba804b014d482698d8e97087638e28fac71d0b9d3a963aa88610eda064c061803500fa01a4005815902ea39ee1ba81be879b00d438387091d1a3874748871d17760cc41e64e71832611f406a80c900fa1c2424f84a31d0a387414780b90ea61d5442f88610e8e1db43c887e511ca10d40028df31c0338c450982491b52093c04a48e5851e030c064807d089a113c2288e711b52284c0258e3111ca02a26dec19300fa37cc1e6ce3104422e2c7004151806a01f402987070d8a1af41e4848107ee054495391eb0ca60f347358e190b12065431b80b91a2a343c3a987570d02217c42987f10fb612ec2e187e0879b054495391eb07ee120401a807d029a01a40298707032602e43aa87570eb22184429883f0eda1f6c40c87e10a1a03d41e680890896008401580d7052a04f493f43cd8eae214c3ed875510c21f9435e83c90d8a194c240803500fa0f3499d8dbd246618dc21a8e69887611447098a131b3536f624080350d7a0f243628653079a1d5443087e507ee01f438387091d4e3a6495c850f086a0cc4752844f1712107474143cd8e0e0df41e68e971d321c7468a47e187920f3c1e9837706fa4bdc9198e9882a30fdc24083c9006a01f402987070d8a1af40a88e6b1c3206543f0858923d6194c31b80b91a2a343c3a987570d02217c42987f10fb612ec2e183d28fc30354240803500fa014c24f8e6306fa1f846ddd31f26611f863ec87db10c2214c3f28757086a02e42288289088336945098e2c82a30fdc24083c9095201f40348053032605448f584a701721d4c42f87f1088214346dd80cf01921c1c09e87e1005617ac9044dbb80fa064c02980b90eb220fc40c875510c21db406a80c9006a053493f931b171614646dd82211b7911063ab88530fb61d54430876d0ea6217c3f88193018603241fb8481006a01f403480530e0e0f3c1bb800b089205642268175096a17ac0e041518326035406780c9090201f403480530e121104286815101720a2c1478e251c2614641268dbd005204f23f0c0c306ea0712220c49f0326035406483f7090201f40298709088202e4145828f25aa384c1be8a1304920f3c6cd824f0fc2114494b92868883014c3aa875710c2214c3b687db012e0f3a0a8c49f01aa12043aa875710c2214c3b687db012e4c7c99d4097832600d403e800b06fa057419892d4806b025c0a8803501c2038c5cc91af257900d673480350e0e025c2208e7a806b00d4734d1df1cd111068d78e68806b1104383809700d200d42f4850d02a248442c484851cd246bc3a4931723f647d41119344a3eb01f40a691cf1b8603f48fa91dca42300d48c78e698882025c3838069006a17a40a889959cc247ec2918dc5028a39a2220c09702a211044ca91df173126562208995006a054404b807d00a61c1c9088589091e48ac3a487db10a61d5c05c815521ca1af41e486c50ca6388431b8b8c97331c1c5cc5211888200d40a880970e0e1a5c1538b99a1ca399a220c9950e0e025c03480350bca17ac2f4850d02a201f4029848107ee110494d92af0b12477c7168e3f051a1a8425d87f50fee214c3e587db0eba0f4c05c8155171d11061fb8481132a1c1c04b8069006a17942f585e90a1a054403e8053253216243a48b9902aa02e44e4844097331af41e486c50ca62e6490852998d2e0a9c4e74995812e05444ca8ea297ab0c5c1b4499597aa01a43838097006a179439d8151253205440298035012e1c1c03485e90a1a17942f58bd5052e0fdc34b8589090201f4384837d079e) (ReplayFast.packedGroup 6 0x162452e87e11cc5270e03e8053017200d43838709132a0b063ac883f103200d438392b90e3a172c3968d1e84771c1c38484991cce265471a414f800a0a5c02f803500fa01a438387090582270c0c98191235e03d44628dc501ae17a42988083011223bc7308da51cc6053c11d49c3a35e0b04002829700be00d403487071762270c9578ccf0b1239ac730912d1b3237ce6d48e62999f0a5c94d805f006a01a438387090f8a17a42f293510e762e9c1988bb511de19a46cc8e84974f38c4298852325551f1638387091d1a38e4753912d06621f1474b49c3800a2ec494d80350e0e270c5d38e2d0b123984896930897630b04002929b006a01f403480530e0e0fdc5d88ccf25e602e43aa88610fca335471685891cd61f842f2873b1cc533563ab88530fb61d5443087e50eda001494d803500fa01a4029870706aa17a42f2850d0e760f3c319800b260d0d5601a807d1d4e38e41aa87e11d2d333e9ab800497630b0400282972536017c01a807d00a61c1c4e192f301721d5443087e5174e38b42c487e11cc602249784ba78582001414b929b00be00d40a680690e0e1c2407a80d711de259438e86b69387001414b8697058346bc16047e186fa10ea1e9c7070e122eec5d885c3174d0b0616083d3032623142508e6087a70b04002929b0fc200d438383d31c5a39842c4912d09424c2a1e9c00525361f84979807d00a602e43ac883f10320b0401a87070e12482494383d306622ed45dd86690d0e2ecc3278e8d093a3a121e9ce39094238c2160c7e1000a4a6c01a807d0e0e1c241608193118a38b42c4849d1cc619a45da814f0476270c0c48da48583001494d87e125e600d403e805301720f4c3aa88610fca0b047358589093a398c1be8ea48583001494d87e125e601f402980b90eb220fc3e3875710a61f6c3aa88610f221db41e980c3052e017c01a8b89066205740058009267608d4318824f05812e2694d8e39093a18ce3ac883f0f8e1d5c42987db0ea6217c3f8929b25724aec71943d387ee1f84002803500fa01a402980b90eae214c3ed86330b1237cc2dd83c90e0e1af4363853d1b8a146466783d30d0e3352319c07d00a602e43aa88610eda12a41e485bb094e0fdc06180c9000a0a5c02f80350e0e1c24319833117764a945c4815b02ba1c74741817501f60e04224804f075a048a319c759107e206421584a9000a0a5c01a92b923ea14543194df3852e017c1899279043600a431881430a1a0f4a5a2ce611c62265474648c58326065473547e1800a17ce14b9242812f1d5c42987db0eaa21843b693312676025c7314005a35e00142f987e1173239aa3f0c0050be6399c07c803500d21c1c3f092a70b122d147308061225a398c6d480d7052a23126d4c707010e4b744ac4b458b12386438386c50d7a0f246f947e1800a17cc7338e19006a1c1c36286bd092a126473086531c0216222f9c005006a01a438386c90d7a1f8423e8da9254e17cc99c912d23f60c6497f9351249e0bfc5a58689168917ce383847d00d2179401a814d0e120f24247920b1d4202242238a5d0bc617cc26182951cf21adc5c44da98e0e36a49598ea7091e122c96f92bc9b5311f495347e18326001403e80531b52388c95391eb01721d5c42987db0fc248ac9a28da9000a388c0c9807d00a601a495391eb01721d5c42987db0fc248ac38385e90a1a16ec20290e526a51f8638380690bd214342f280531d424d442f993470fc1388e01a87070d8a1af424b84a1094a470c31a8e211be7194c7004da9800a00d403487070e1205449538da91c4a3884713871d01f22eec4b1896501ae0cc49584da9832601f4029800502a24a9c8f580b90eb220fc40c875510c21f9401a87070e1236a41e4912d1be6388c1988bb525822eea711c707225a0f2403080691cba388c05a82952305397674e8e3901f2213a711c061032600d403487070e3a47d44b285cb0bd603d406b82951c6a388c1f684d09c4717ac286803500fa019421a844d099d01963838c4100c20ddc1f5865900ca34826f9c19300fa014c05c875510c21f943c8876d006a1c1c3848ea12572461407c8331039e37cc21a88ef02b608d4226808f02ea093c0558db49b5300d438386c50d7a194c95e8da91c0318dc6878d150d0234426dec71d23ea345428783cb1c4610846204da9806a1c1c3848ea72572265619883cd8e362eea0a8c0d521e900161e680051c32054401a80690e0e36a42f485e5254e14342f58589132a1c1c36286bd07920fdc05886370ca61f5c68a8d0f10be1a043f884ba9b5300d403e84a1094a127473085891cc618dc1be93311d4a23963ec88610fc9001600283cd88fa1204242847f254e4612002c19302a200d403e806900a61c1c00285e90a1a4a9c8f580b90eaa1d5c43088530eda1e443f287db01620f349a8934500c244b48fd8405260a4ba407a884f810e0a5406b43cd8e0e01a42f4850d254e01f40c9805301721d5c42987db01621d5443087e50f221db43a9885f0fe217942f58e1d1d2210146e585251d16100425a844d079a3a142f6c089088d0f3601a807d1b7a114421d8da9142638c2058c05307ee1f82002c19302a200d403e80530942129424e91eb01721d4c3aa875710be218442987f10fca1f6c0028e1d1c3e389c1be8e69109d001603e819300a602e43aa88610fca))))) (q (q (q (ReplayFast.packedGroup 6 0x53c71245239c761adc4b2414f8e0e1a8438e8d1e81ff1b1435e8e910ca62e5a032c0050162025c01a87071c7e391c72c869b225a021c56e8e4b01fe040472a871d252e0192080c0690e0e17a42988523268501960c9807d00a60a4c05c875b103621043ac883f10321d5443087e5006a47d438e850d0b961a3c25984b100ca10d207fc005010e2b7470b822f01aa1cea058c09700d21c2405882a706d20c3c00280ff029e463a07fce470946463a058c097006a1c1c38480b125364abc25284a3168902c604b80b100d21c1c0a780ff032606444628e6123e2371207fc0970162053c00280ff26aa386207fc097016219f4002803500fa014c3838709050a02e43aa88610eda19441988bb51776057408080ff0cd62ecc30286e50c724b64416466b8c8e4a3470e4651800a025c058814f26661cfc98b414f89464722058c67d000a00d403e80530e0e1c2471f8e47032644b4251873f1c961944715929d1c2e2a445da8bbb251a02e43358bb30eaa1b9443086390eda20b40ae8863020203fc96b4097800a00d438386c50d7a0f2404b80b123be21f43298b970f06385c31b92191a1d02c60028097029e0fdc01a806900a61c1c058929b0d3625740c988c50b1217a42f286a1172e14342f590ee92bb025c058929b25e600d4002869b029e0fdc03e80530e0e02e43a9875510be21843f887e517aa162471686a10fc2257425b92eb1cc52f5604b80b125364bcc03e805301721d5443087910eda1d4c42f87f1006a001434d814f07ee01a45ea833112c92f563838e3b0d42347c25d871d0bd6179471c40b1800a025c0a783c9006a01f402986c50d7a47ac32980b10172064c2c48b971c7d02c61e486bd0d8a194c03487070eae214c3ed80b10a1a17a44e78b89172f1a843c149cf87921af436286530e0e38fc70b8e591caa23ae38e86371a29025e0a7918f000a053c957809703264a6204bc3f7000a01f40298097258602e43aa88610eda1e4410e89650c6b0cc411dc2231c31087603e8053000a4b0c05c875710a61f6c3aa88610eda08bc01a80690e0e1c2494e88eb02ba03ec00580fd079e4c846e14097800a087404b8a910506386204bc21d029e01f402980b926664c4c15092c7012d08760028e3f1c564c4c1508634829f001401a8707043a4a6c0a791df0d3608ec0c988c50b1238b424e86a11393398c3348d16847700d4002821d2536053c8ef869b25e60fdc03e80530e0e02e43a987550eae217c43088530fe21db43c887db0476259419885890d42483c68f4965806a01f4383870902ba2edc00482b304691a6e3838709253a39645da92f5177508ee3838e2d1c5638ec3508d1f1a2e1c743438e3926621274719414f843a03540348709094a053c4628bd523a9053e10e80d500d21c248d3849f01aa001403e80530476127c10e929b01aa001403e80531c5a38ac142814e843b0f2400280350e0e1b1435e869b0ca608740c981950b121e0c3508e171caa259431b849d1a1e19a48d447838e0e347c68b86871a210876002869b0e92035403e806900a61c2405c821d0eae214c3c189c906d221f417d923d00f12726002869b0e920874117807d00a602e41e486bd0d8a194c01a89cf199e088c7128e191c4e127419889c9172d333e1e486bd0d8a194c38387091c2e4a7472c86371765273e002803512b2088c70c8bb11c4d256671f8bb11cb11d268f5874910f9087600280d501921c24254869b266a093401683c900fa014c05c875310be1fc44ac89cf094e08745c4c2231c4d273e1fb87070892113425b86a111fd1a6e00284a50d36065499f469b800a273c117869b23ca0a2470b469b80d20354384869b06ca127c5c493231c3d2e2603e805301721d5c42987db1b75273e38480d50192001403e9335049a074c4e78b8905064c9a5c4c0d5000a25624e7c0d5093e014c05c875710a61f6c4b286950c62088c9988e1e92cb03544acce170e77088489e469b893e035400289cf0c6b001403e80531522053a11dd2c3029f02e498f8096800b00d40348707000a017c94d8297029e11f411d869b25fa1a5c959873b0b12122c31a80f901ae259434489588e774acc01a80690e0e1c243e28331267223bc6cc469b847611f414b83c9090e123431a8a5d254e482a31ac7071d3a3a4c39d85e4847711f43838481090a11fc71791850bca194439d8e84829f053c11d8193235e3a8c462423ba35e08ec0a78005052e4a6c02f803500d218cc34b8b89199e1a6c31a4b899cce162407c8a5d1be6035a34dc7070e122e2231ac7071c7638b471a871d01f2259406b46338c6a0b04319869b19aa2ec43e24cd59cce12547304bb18e0e1c24198871d17751a6e1608ea1092a3a42319ce35092a38c2160c49909463a2211dd1af029e001414b929b006a01f403480530e0e08ec34b92f301721d543ab886110a61f943ed8bb1058233541aa85e50e7618cc9a5837d0fc21a6a160c07d00a6001494d8297029e08ec34b92f30172017c01a80690e0e1c241608b8986622eec477871d01ae03e4750423b829e001494d807d00a608ec4e192f301722e2473384971cd52e263aa88610fca053c4e18005253600d403e8b8906aa125c24e91c30fc23a4a4e1c4a509323a7211dc14f000a0a5c94d803500fa01a4029823b25e602e43aa88610fca270c5d8ce2d1cce) (ReplayFast.packedGroup 6 0x2c3838159012e12248728e5484774b445834159801601940028487091a392c74a8e54801b002c383800d256603fc0ac848f091643940adc70723250566383916a81ff002c95980650e0e3a8474e848f09164ce48968e9280f347bc72c400d801600347168079016a10ac244868d1c7101e62468e0d1c3638e2006c47d26261cfc73f400b800a03fc005800d23be01e2080d12d0ca5003600580ff00ca01a438482a706d20034140865124ae0bec03e8e21062e4abc6e882c1138603f40c892d2801b002c07f806524ae38d40438add230d002e07f8065000a00d403e806900a61c1c10e810125364a5405c875510c21db43c887e504760cbc1aa815b1cce1624730912d1cc636a4334843b0872002c006844d02b208dc0ba824f04a6369407680aa82b718cc94a821d00fa1c1c3848331176a23bc0ae815b079a002407e8175046a093c1298251248214549828bb10cd21f148fd8e8486ab0cbc11d8065043a01f402980ff000a040494d929501721d5443087e50ea6217c3a380350e0e0d5473385890fc2398c044919b09260db46d24355865e08ec032821d00fa014c07f800502024a6c94a80b90eae214c3ed875510c21f943c8876d006a01a4383870906622ed45dd88ef02ba056c005800902ea08d4127825304a20f34206851517621a1c1aa83d50a1a17a228acdb5243e3842206c7090e0e00d419888ef177601f4061849709260d5495b871d014a013470843cd8e121c1c5dd8bb525ea3a82197c23b00ca087403e805301fe0014080929b252a02e43ac883f103200d47168e35065e18cc71883cd00be103c98743cd9c7600d42868ba723ea1f12197c32f02024a6c0328e351c5a08ec71d821d00fa014c07f8005252a02e43ac883f10321d5443087e50eda017c01a814d00d21c1c1e690e524fe0d5448091f4879b4a6c03e870705f60c4c9888dbf0bd203f4972432f82024a6c0328e351c5a08ec71d821d00fa014c07f8005252a02e43ac883f10321f1c3aa88610fca1db41038035029a1c1c3848497092649fc1aa8e33025a47d438e85170a2a2eec68d85cb065e199c359884b0e62218c1a987b5060d08ee032821d00fa014c07f800502024a6c94a80b90eaa21843c8876d054a0f34206823b1ccd10361528065006a01f43838709066223bc0ae815b001205d411a824f04a609449298dad1c124abc02680c301490f36152929b1c6a08ee24c92b48203019410e80ff00fa014c08091eb01721d54430876d0f22148c1e6823b006a0194117863323d6087403e87070e120cc45da815d001208d412992410446495471343cd81fe08ec2918065043a01f4029810123d602e43ac883f1032001401a80690ca2389c70e8e13268a388424a8e25081a1c741e685ca8a47040407f83c90a4618d435e86c50ca6001401a87070e122ed45dd8bb30d0e23fa291c0ff047600d403281010a461af436283c90ca6087403e805323d602e43ac883f10321d5c42987db01fe1c1c3288e271c2619ac9158dbd1c4919ae06a93288ca3088c07f45238d7a1b141e486530e0e38847008ea082030194080821d83262e644624101843a040400292c301fe00d403e80530e0e1c2405c875510c21db43c882231c320cc4477815d02b600240ba8235049e094c1288d9b243e37c210ec0ff02024a7c999410181fe01948c340ff80ca001401a80690e0e393c07f81011cb208747238097092a148c7158669081e01b461f4523853e103210ed1df1c2e396438386c50d7a1c2c38483c90c6e194c6878bb30442087411786690466392c52d919b04f10876715829f2279040607f8065000a495c72740ff80ca0014727807d00a638fc0c980ff1cb20a4c05c8759107e206410e8e47092a38fc72c8193006a01a40808e5512b21c7471585cb081a0f362f580c1092a103c268421d800a38fc0c9807d00a603fc72c829301721d5c42987db0eaa21843f280651c9e00d40348707079a4a6c715821d12b20fe41aa92c51ca50f3672c8e4f139e125c91540ff800a01947278499255e01940028e4f093238fc0c9803500fa014c3838709152202e43aa88610eda03fc723873f02024a741e68e5481ff001471f819300ca393c01a807d253e38ac94e821d02ba056c1fc83f301f605d47298e43009e141c0914065800a00d403487070d921af4384806508fa1204242847f1c5e4614910918f012e148c89691fb1cc6387c07f868c8a4712048e440ff86323734058c33105fe2bba04bc70723d9019600280b100ca477c04b8079844601e204bc097000a02c403291df10fa4c5c3a4807d029a01a40298e1701fe02e40ca91cf23f6395207fc75510c21f9407f8e2b053e1cea07fc707225a392c01a807d0cd210ec21c8d1706f612bc7218409187d01960588097006a01a4383870900ca03fc328929b0cd6148c350814f176e1f141988ba70bd1148e058865125364bcc03e8053006a025c032866b032602e43aa88610f221db40a685228ca3019411d8065012e00d4328814f04464d14712465181622e2403240ff80ca02c404b803501fe4a6c979866b03261942335c7070b12398471686a1225a2722328c07d00a602e43ac883f10321d5443087910eda4a6c0588097006a053432884a10f8a4a1c29146518e0e1c247488e310d420cc45db40ff80ca08ec01a8097016203fc25082231c4e)) (q (ReplayFast.packedGroup 6 0xa2e0ad92db0d921af405b831900d21c1c7168e331c2636fc71d82ff09160a2c1e482c1094217a4286840521ca00146b880f100b61c343858e3501be367401f82fd08e2102c03942fd807e020c0788189014d0b063838e3925f20ad638e8b4a851738ec36286bd1c62194c21c871916c9053e1ba823a81631b2435e8319000a1c1c3848d6f1ac635e487080b0816f053c0ad92db016e05720b9c6692345057600287070d8a1af43848d6f1af2360c6c983310cd22ed487091fb0ca639b46c0415b81ea0a6c87941598b1600143838709132a35e20a7c0051ae202de02e91e6815f38cc71d848b1c26015c38387570eb2214c41f87db103202dc0578e38816f00146b88e331c76122c6ed8e2d0e3a162c05a85cb0b9e152c71b8415241902d671d86c50d7a38c432984391b8d02be8fd85e91c6214341be843907a901de0228076812f00fc8d2406980d20a2c1448e1880d30db4716403785360b1a01ac2350012073c0ae8e1f0b163892002c005006a01a438482a3234d00d616082b5235e00160028369006e001403480530e0e00d4044912d02b2017c94d80790602025c05780b700ca12742f485e525ee111c17e850d06ee0e04226918b0a4a37746f18ded1cf217dc1e78de70fae43b421d40978e0e44b4044842b000a01a402986bd0e121b1c1a89185012e378c05a80e1231605cc03f802b0896112423e8493093a113405c8e8902b614f43a986a1029e1c7442f8cfd0fe216f425c43518e0e02240348709081a45cc1a8443b87ee1a8425b4351800a01a402987071bba36dc8e98ded01c2123c05c87530eae1d6c42f885310361fc43ed884106a24bdc1bb83811bc20fcc1e7850d0a3217a46f5440d800a01a4029918b1bba474c6f680e1091e02e43a987570eb6217c429881b0fe21f6c420835125ee00ac1bb83811bc20fcc9924351800a37b42478ddd01c2124c24e8de71bd60d440a74301893e4aba0acc037006a1c1c04480690e120ad40b9802b02b2112a01ac03506024a6c1608632879b14546ea43559c9638ac3348e58860300dc16082b4806b0b0401a42fd800a01a438386bd0d8e01942f4843b0bc900d601a92af006e0ad60029288806b00dc03487070e1203248b9803484db192410b4079a5864a547154035800a1294032849906aa128c23e80d51bba37946f38de3050a00d201bc00500d21c1c3848037231a377a01bc07900d21c34383870b02a200dc94d8297056a148c31984a90112111c22590f1265500de0a8800500d21c1c384803704da0224896844b1bc600ac0b9426d80f20b041e6403780f247ac0a8800500d2014c3838709081a17a4286851708560224223844b089a00b401583770702459c6f08ded1bb248b401b83f3091e0f543eb87d90fbe217c430881b0f9e1cdc3c3839f073a33e4002826d0c06014c8e98ddb039e48f4007822106020bf426d92228a2f05443838069081a17a42f283c900f21af436383cd231610ee2fa8538881b1af403c86c50792194c8f58151000a01a4029870700ca10342158089089600ac1bb838122ce37846f68deb245a0fcc247871d07a226343ed88530eae02e406d83552336365a206c6bd00f21b141e4865323d60544002826d00d21b24363920b0c6a19448c582b5063214f414a840d00fe10ec33492331d2e373438e851688771c1c384808500d205cc07d918b000a01946ea93151c4e0bfc8ee80db0875194635e86c50792194c00280691bce37b46ec8deb0c6603e438e8637010e0a544c580d68c6b01e4002806523d601a43838709231a038c1e4920b000a37b46ec8de50c6e003215ac7070e120ad2319c00525b5148e002826d00d2379c6f68a5d24a1145e28c8cf2881b1af436283c90ca638e421c840c879b00141368ded1bb20f3492841598e12032438381588a2b19a46df443ba35a36d221cce3b0c6e384a206ce3b1c2636fc38e82ff16c90f365c582211bad0db61478e1280f301e400283698582377a15ac08502e6007415a407981fe0d5403c92a686ab001403480db01c636b48d68de680f3001425280650946127c23e80c900f20a2c07f829b00d21c1c384836906aa45cc6f34369800a01a4383870922e6378a1aac00500d21c1c384803522e6379203cc0ff00f24a6c0028ddb05831c1c384808502b301a48b940ff89324a9a03cd2a706aa0a6c00280c9093e1294251815900f203fc032828f05810d5606d80e31d350b06040847d0536001402980b90eae214c3ed80351bce270c98f918b23fa374203cc00500d21c1c3848de300f238c20acc00500d21c1c3848dd900f2384a07fc00500d21c1c3848de51c6601e68fb817280cb065c0cd8dd3231637aa01ad31f001b014c04087432661002e70c85890e0e1b1435e86531cc218dc687400580ce0014005800d006a21f48ef80790446493a01ac00d24ae0014032800b08fa393c9579186801b002c01a87070e1200340ac92b301fe0b041988bb517761a248b542c18016056495980650e0e49842c48e6b225a123c99c415985820564152925282b30b0438390e506aa4cf40ac43558016056411191b0865f094c50342c1801a002c23e8065006a01a438386c90d7a1c2473392af066238841608e89225a3a4c2449353244e0bfc18c8aee8583002c23e92af00ca121c2468e931d2a3a720acc00b08fa4abc00280651c9e) (q (ReplayFast.packedGroup 6 0x1b2435e8319000a1c1c6b88e2b1c2638e46df858b05fe02dc4fb406980162a440c9807d000a01a46c18e1f1c66015c0e7833102e638cc72580051b061c34383870b0e1209e46d5825301ba281c11a8a110f2221843aa80b90b923a5c8728e9308ee12045028e8509561154501840b1ce901a6005870700d243941a8841b031e05cc0ac4035807e106c198870721ca2a440c9807d0b16389402b803510c21d543e182b501720db415b805b066203dc3848b81085e2dcc91d807086db108c02d80f70e0e439454881930d7a1b1c1b592cd05f646841b642b58e0e43942438e8d0822478201ac07d0eda1e4415a803482b31c1c872800502b2363a0c7c33100162a440c9807d0e0e1c2c3848279065e063c12980dd140e2204505858b0862389405c81cf0f290cbe00287070e1243841978d5e88370cc438390e5000a1c2c3848d751caa162c94782771bee281c12a91891b410d4600291f91ae101a6005806906a2384c19881731c2e384c710870d0e161c2413c84771b3611441298a0486a3002c03482c102e60d421b4c47f24910d4625287070bd214342f285f50bd616ec02b8a910e1a1c2c384827908ee0da419883511c9e36b41298a0b140e10562178a0486a3015c0c9807d08fe10546d08daf01ca02e420287571b2a214c1a89224882b11fc19880ef00ae016c0c9807d0e12037c22880b9140a1d4c129825510be37dc3f88043096a0fb40384369894a1c1c2f4850d1522064c03e8e2b1b3a38d471b80dd08fe02e447987571c62214c1a8c37d07ea29ea160c173029d0ad6127918882e700fc02d91a4829f1c34383870b0e1209e423b814f0662063c0b98e4f1d3a094c2c58a06831f1c2c13c87070e1236846d8858b016e281a0b9c7070e1211445028b9504a6162c72a414f8e1609e43838e2b1b3a38e471a858b08a228cc05bd28f0e6901a6548819300fa00146b78d871ae235d402b80e508fe0cc40e780b90eaa21843c88235049e094c8c48d5e8017001436486bd0e121b1c03480c501a2063c0058ddf1bca359c6ec808100ae0a3c96592db1bda2e2c5098249049a122c6eb8d97049e005c01c80b702aa037c6f385bf0b761c740cf8423063236dc6f4853705fe14445a040b7800a359c22984511bc2106c6f3400b801601a4002926d1af1023602191308017002c03480d1018a001436486bd0e1205cc0a78d831c3e02dc18c8dcd05fe0ad4719808d04990ad674c870906622bf457b868115f1053e03481a30d921af405b831902e6002c1e4806901a20314384814f049a0234145c0050e0e35bc6b18d9321c2363c17f82b4829f0b04198814f05150b0671d8e131b7e0bfc160428b8e0e1c2457b8aef0cd24c020b9d2cb00d1002e03e806901a647fc953920b02e6398c70c85891cc249bc1be8637033e371407e800b0cd238b42208b8b1bf600e4007873710c21f648fe89ae8017034c953800b0b16068c73541738d7a01a406992a70d8a194c364828b00d2068c05b806901a64a9c05f80d1019603143848173079a02d417e824c8517387c74c9233033e0c646e682ff259e2d7a05bc19f00d102d605a8e3880d301a400283511acd01a6034800506a235e2034c07d016e1c240348087052a093400f8249049e284c5c5819306d210541a8828a811b03c400f801701190a2e002828b1b05105607c849501ad0d4603480870e120a541a8824c851700146c9848b1ade015c145436980fa064c1b4440d8e4e347a1b4c0b7241647fc3848069010e0a54126801f0492093c5098b8b081a10541a88368882b03e424b80d6881b02dc3848069010e0a5412683cd06a303c41a843cd8d7a1b1432980050e0e35bc6c98d8121c223ac6c740b78e1201a40438295049a001454980c3016e0d446b340b780d22a4c25180c30e12021c14a824d000a02dc1a88d78816f01f405b80ff00d2021c14a87090492093c5098b8b045e47fc73f8369254e030c3848087052a0d441264369800a0a2c6c14351803e0bf600b806e851700146b78d871ad6357c147803908a2037c0aad215012901a636286bd0e1201a405b92db032606444628e631c3238b42c48dc523f619a43298e61001618dc0aa8bc8816f02dc6ef842d00c902de21688c480d3474c00280b702b64b6c145835100d235e407880051af20184020808d882e01ca034c6c90d7a0c6403487070e120cc40468e1f1b9a3a6402b81cf01fa0bfc57e8af70e3a1a1c74b820b094217a43c3850d10361d9409a408d8d921af418c806907920cc417e80f1011a0da417f917d1ba9053e0a7836d8b164c0c17f8e24811b0cc43838709117e230c5778af70862162c1e68669086603f47138ea724ce073c2f4850d080a04d43b18761107e214c39e87930ede003c11a8157006202341278175014a36d21a8c00506a249c46bc43518d7a056c362865305164b6c36480b706321c2419883511c3e373474c923305fe2bd21a8c28b02b64b6c19886c90d7a02dc18c817305fa0db424b835086db03c402d87070d7a1b1c2f285e90a7215b403a435186620bf4383870906da0d44577436d8d7a1b14329870906da389c334926906ea2e021b6c70905fe372c6ea83cd1cd90da68be8e2686a3030c067870d0e161c2457b842f15d211dc238803f21ed0bf600287091ade358c9498d9282e70cc436486bd0632053c2c581731d4d) (ReplayFast.packedGroup 6 0x168228bc7070b45145638385a48a171c1c2cf43e580c20f9209dc05d0275050602e8140828701740a1407580b601d2053c083014d029604180a48157020c055413f80ba04fa09ec05d0279136e36a862e89731b5c285407380b601ca19fc709067d0cee384833a89570214865416d810a05b20b5c08502d505c6042817087cf01841f343e980c20fa21f1c06107c5128e21580b68163021c058406583260192225c0050e81111e1c39116888303cc87f443b80be431221cc0051b2510ce0028d8e886300146c5442d800a361a211c0051b05106e0028d80882b00146be4411800a35d2205c0051ae10fae0028d6e879b00146b5436d800a358a1b4c0051abd0d560028d6686a700146bc435184ba0cbe3d682fd908e1e7a160c46f21cd0ade02e9180856b19d438a428b80ba2c3a136c67904ed08ee33c8470847317dc2f0420580c20faa0c7c1a30bd105762f285e709ce169205cc0f7099902de8d7800a816b00ac1e240b18e1233e2005d25f001501be082802e8017002c94d806f18b24b6a037c06f001600146bc80ef016101be03780ef001602c602f91e2812f017c0cf8313027501be04b833100de002c94d80050e0e1c2c3848d75016e02c405c8b79055e281c13b81d1016902e600292e721c102c600580b5002e02c205bc0051aea360c3838d9306da43940ae40b1a53602c40748083000a35d402f87070e161c2415280b503a235ac13b8251014a281c0d8910d21c102d6152805f04d902c60028d751b061c34383870b0e1209e46af832f04a643945058a0708ee105204bc00b00be4a6c00291e880df002c94d805f0e1603d405a8097016e02c403780f5052e0b1205bc0051b0645f46c9409780164a6c0028d710082025a05ac5f3001502c602f8204812f03d48e5407187ba14e2037d19904f5002e0058005250500d604390d68017002c01a8e191c7e00146bc928f043e37ea034c05b008601ca01ac00b006a387c725800506a6360a01ac00b00d200d40d1870721ca025c05880b7016a122c548819300fa0014384806f017235bc9148e2100b603bc35081c5008217ac03883ed09761fdc3e5875d06d223dc1a3899c817301f40c9800b152201a4383803521ca025c05880b7016a01bc8fc805709161c1c87280050d921af438491d11b0e02e4350875710a61f6c0c780e904720c646b182ff15f20d1c5b64239800a1c1c8728d8700ae122c0d191fb1b0207141be863707a217d41fa8d8a831f00146c3870d0e161c246af847708a22e6c1a38c8c80df01bc0c740b7801601a401a80b70e0e439405891f902b908d602d91e281632a440c9807d1cb2389c750805708fe039405c875510c21e44058800500de364a058c07d1c761adc0e78235049e094c8c48db4812f1c1c872819300fa0dac15a80b1016a063c02d8097251e03bc02d80870e161c2417e418f810e00143848d6f00ae476c127824b03a6492a058ca91056a1c2c38390e50e1202c40ae928f04ee063c7098df11c420cc412886a11419063e38390e502ba4a3c02d836b032601f404b80570e6a476410f8e0882bb00143848d711b0e0cc4334927481630aa40d180050d8a1af43848d7506aa4a7402d80ef11ea2f4406b8239015f1284329403580d2002c00280351b063a6474b871d00de00146c1928f051500d605880690016001415a8351006a02bc6c7806f81de016c0438709251e057403740af89162a440c987070d921af42c5871d0476258c18c819f23ce01f405780e9237d02be383896102b2493406080b9038a1d642f5883f1032172a01ac00b00d20d4405882b50e0e1b2435e870906da02bc71c82c1066219a40c782b7176a49a41e68034815f002c03480b1056a1b2435e858b176208ec70980af079b067c18c436d800a35c48708bb11b1d0d4605a8350856b00146c982b51cb102c600580050162360c70f8e4b06a74a3c10f8e0485173814725870b0e1238cc13b833125c502c6005836b00d2001438380b106da0a2c6b78e2500b6162c38e8961012e0d4a145c36d016a0dac02b835302e60f34205828b033e01848c0440b86364a8c9254353891602d40438a91032601f4385870902b2033406080d106a64a3c17ec27d05fa092a1a9c00521c2363c926871d01721d6441f87c710320d4c8fa82fb0a1a0504145436d816a00146c982b5a51e0ad205ac087000a1c246ba80ef251e02d40aec017007e346412540b5800a440c6ba40b1801601a4002835106da02c40578d6f1c263894160818f006a2ec2058c00b00d21b2435e870b017e067c0d8831901620a2c9478277242502be005806906a20db424586c90d7a02bc05a831902e60a2a05ac48b015e03a4041806900160aa4383870900ba035c05a815d066219a41608035176902d60028d71016a125416040af80ae002c1a880691522064c03e80050162063c6ce8d71016a037407782c1092a02bc05c436d800a1c1c38587091b2638ec35b8ea7251e162c13b8e1104a2281a1a8c0051aea38ac20d82c0856b0ad471342b78e0e1c245bc8b810b1619a475342b5843e38420acc0870e161c248db8248816f38ac8be8e5880d31c2c0058069010e0a843848249049a074c13e801f002e02dc8d287090542021c12681d3029f00149258d6e816f00148d28d7480d34b2c03440b1801602dc0c780b10836053a05bc70b04f2)))) (q (q (ReplayFast.packedGroup 6 0x23c604388f11b77079c6cecd9d1b760cc47fc8ee30446402a6ddd0011f4a0bfc7fb4db7846619ba6dac0230026049a470c42f0b19236646c872d11c1366e04480850b52366a4a8c0230026048249dc02300260c8409048e38dde4532412c4d70a8e13da19ac0c5017623f419a882510f2054c4af88e30b4e0702471c8fd066a209443c815312be238c04480851b16145c28a89510b761354270893b1b631bbc09985470a3a201427b4daf8046004c0914825837620926d6c42f0ce536ae26c85571b5313dc6d2c2eb1b431ccc4014d9d8106021c0428f511fd2094c7f54d9b89c214524c0c083010e0dd413a4335810e021419a8981132208cc1b88fee93032604471433591c60b44448833513030d2c4d443358106021c19a87bb0e7e0dd413c82750cee07944c08d95132120ae062882a8c7f18fc36849738c6a1ef2412c82512e536662fa86149b2f07a45ca4d958c06185a162c0c701760b126c9c6d90e29363e26884769b1702240428d8789ce14526c1c7830609360614e81d9042d35f60ef81e10da135e636881e1068135d603f8281250135c60e882169adf179c05f84ce9ad703e42674d67888a4b242d58b789ac714b41c482049abf03d48e24d198b62119c38a4d1786ea0b0a688d065052a41ca687c71f0e4e354267cc7270e3e317a66acccf19aa1c843928c1899ab356c3978c1c999f1c9c38f872b18350e2e274852f07161b425eac05d17a931662738a12987f180c30d4bd186c22f4461f8361034206fc0c08340987f06845874bd580c214ea5e8c2d506452f262c584348e9f094c3a74bbb809a049a3a7c0910e9e49da5dbc087053e035a5dac051005d2ece30686f90da12ec626d86750cee02b20a1c1a50216050a1e3c4a107d10b2624d83c685870b2406082c2974f09dc13c928f031a060c139835508160cc41a94b9986ae0b6c19d4b958c02185a5c5c4d70a8213da5c4c5e1103d2e062d784b896f3139c291412b820a05aa092c12b002a04925a2c4e122b92c3e14f8366960f138425c43c7870e0f921dec3bd00320f1a57bc0ed0151263639982e893132634390898895df0b541a04add8ff6208430a86ad09e92a4e37d853c95230edc26d4a7ba2a249f252ec6810ce1296e2d68a1382ca148a506c5c10b21282e03e8081132a1364408876909ed1fce2d287f2940f0e4c30a4a038c16182401749f789c2142a4e7c1b90366035a4e4c2cf066d270e0e98246935f020403f899d8c0619ca4cac4d90b25262e041931892cb00540fd49638b5614524b0c04b014d25762f692c90702071a4acc2f9009a08020ccc199032225620ccc95d1f3e06647f9495d832e064c0cd8fa092b306540c98fd49203240483c83ff20dd24061f983f920e523fe7cc86371f1923de01f80a691e7042c14548ef8bb6139c28548eb834a042c0b548c38cf211e245fc59909551a5e06180c10d2d2206078804521f1219627385a70ba2142a431c105033a06040b5409581be00ec22a809490c30b1406a84cc90bf03d41ba91be90b3439c0e14853834207123bbc4210eed214621084d0909b2134241848d215d213685e84812161212e2c385e89093184436848478b6a1b5c38a48438b6e1c52420c38b07121b4241fc787077d20e626f84b8906720442c6483181f20b1a417c4a1040920ae011813a904b1cb44cd48238532207607582c6903717dc0e248198052048240ac1ad027520260099102900f0d943f78366900303440df47f781ea13323f8c1a1037d1fbe16d83408fdb0d6c06b47e58ad2137c8ae47e186f20f3a3edc78707851f5e2c382388fab12841f1478f84aa1e3a3e8c3c30cea44223e6c02d04011f2e24a83e28f8f0bcc10047c581d206fa3b7c0e90edd1f0e01683c08f831b4c38a47b78e6e4cb23d8c2a70d311e8e1bf82048f3f16843d3479b86f20f423cac37f08120f0a3c9c7f109691a2634485a28f230dfc1e1478f80720734048874f046d1e1e1c283830da11e0e3d987a684e709cc38a477f8086440a3bec103221d1dde38286628edf134416084cc8edb48041e8476b80fa46ca0aac07b02a91d96030911e801b121c00645358a6a14da3b1c3872241101603f928a851f0a3c202476180b248f23aec06122c11d6e02691268eb31c248994757800a43823aac7072229055e03e8156812b01ec04a423780fe08da1e8c05907a1024603d8090886f020421b43cf80b20f3a1eac05907a9082e02b820a826b015409a4435810210d2049c07b01251d4e42c884c8e932164417474390b2201a3a0c8590f6d1cfe42c88228e7b218c3cd473b90c61dda39bc85f257d003e42f800e8e6b1f343e047338f9a1ec238cc7cd0f451ade3e6878e8d671f343bf469b8f9a1daa346c81d10291a2640e88088cd720744004667903a1fba328c81d0ef918d642388388c67211c418462f908e1fb22fac8471049168643285a08be7219441945e190ca20aa2e7c7cb1085172e3e587d48b93206c42045bf907e20622d2c8610fa1168e42886b28b432124359400f8e66003a2cfc05f24f1134e04384d28b130134897452581ee43f2221c089088502b604180ac8153020c054421580be0852222c0890889112604484488433017c10c421780be085a10dc05f04350936043824c848b021c1224247810e091a124c0870491092e043824a867b1c2419e45238e0e) (q (ReplayFast.packedGroup 6 0x26bc52e88829113074410a4883912619dc4c146a38f3219c441b873f0e42224c33b89830d3f180c72c4671810201ec03f869f0ce220f441d87190cce1a8c12d469f80f601fc441869f04b5220e040807b0f42199c34e845a8f33020403f87990cee19d449389291106222452e892c911301ec03f883d0e32374a3ccc88b00f601fc4928679111225f44bd87991ba70acc12d4799810201fc3cc85f314ba260a445cdd3111619e472e89269117222c72ec9af0c0620dc39f8e5983d6185a6e9c07b00fe1e760f6825d0f3a1eac39f88bb9ba6185a45ac8bb1169395639f86168d471a8c22d4e539b8e4972727c72d1169392e2b484b891771c8445d4e47852e086a721c1e91c7f08a45ca8e3b90421e2a71cc029002a080271bc30b043138d60e8821897a30dc45e84e3385aa0cf2718c0ed015537de0e78df6825301340944c55873630fa628c8f718aa19fc62d48f78d061a0462840e781ce23da717c4e10a4538b60d4812a9c47037c2428154928b1b443c388db8c1e00ba269c1d909a51676088859d22c91fce4a282231c451a5624e88da8d27040c186813a8b4b1a4c06a8694896b0fec22a803b01be12041bc87f30e9e1f6490185a50fea0e742ab84b48fe70fec22a803b01be151c2a5839d0fe612d2715c5470a961544655413186f2120422a803b012a05543a5813124060f3a713c0752246030c00c83e29aeb49dc1568d749c4b1b0436783189c4708848074e2187da199270fc4310e2938760f68e1b85e2386645b861c9c2f00ec12981549c274b842054e118946108a706cf3108a63aea704c6d5130f19d486c49698dee194c365853892a71c042d0885492931eb43c6822892371b2c35f853892271b6486c490f8abe3cd246ec6650cc6181c26d48db8b36179246ac22120a1233e315895891971ea417848c78c4e1c52451c679014611ea21ac37d086922563008614819716ac6c9405f8e5a267a02dc70500b5017633b871480b7384c18f88cb1146252402f805d003a004406588c700b60c8438188dd1f7204cc46a89128197196c02dce1300b6228c02f8011003e0c8410080cb1ffe0dd4112903a819708841118375202502f633584fa80b7232c45180cb017a0714190831f00be016c77c805d1da2004400f891b04023bb410f8f0d06de3c6417f889503d6236a465c8a31292254c030805b1e760fdc85b48a391460c8470948a39c261c0c18f890f1146232c32c8e111266233a46ec655123625a425988dd0412261a4b3c5131f4525167fd8225206924ce37989328f3f1e7c174491b8caa196c48d4941843e088478649179b6a2e52487c9171266243a451c01d0022228c46ac933024d22b616681eb0c022e54376919e9147245c32d88a30022007c100805f00ba152c46a88ad12ce04cc0f58fa29147004400f820100be017402d88a3128a07ac76e8937828a3e8a48bc9171282157c48949178a96153c48b493380c2017426f85389197232c32c890f921e156c2ab8916921f24cc2af890e919725a42ab89370412232a4a4c9490e0a254e06780cb0bce017406780cb00c21bcc29c84e70bc92526382805f0022007c4a98e091c1a41547098321044240b4100865b129138367068e13819602f40e24e0d80be01747068fbb0e0a254c704831f1c2219644a44e118a9625a646a820912d138363828953028a3826030805d00b63cec76985131e5d254e02e870500c214ec4a9494980ba018429d80cf017a134485f8fe5216a0fe42898912919f252410488ce92a7254c39189409c0b16b438a4df3a4fa1ebc33588249237231c104891a900b1bac344851a8ee7135c5c5880522711dc636586cf03c51d3e1bc83f1079d1d360938121080b16dc25c403f807e37ca0c8d11b07c9055e06980c3038900261c0844280070a1c06e920680030cc4129800302ae0004004813480071dcc3b882ad0e9a10140018090826b0a043a740fd832203f409a4e0186e20cea1c7c38f0da137ee05e80bb0702013c0174df78512082a477c5ab087a23ba6f9c0e700e537c62b685fd17aa43326f5c635102537a609e83189bc31c2438a4ddf89be377637d86d09baf15dc8ae4dd5873213ec3ff88030bea1ccc30d8dd38d5e0bb26e8c6030c29373635486ab1b512ede0d08bb69b97199c4134dc78df614ca6e2c67f0c0a19b26e1c679014609e21dac3a5076a00ba05ac015016936fe02580ac9b77180c30b8db5931a20a26cec083010e19dc0fa827a8fa30224041802700261f442394ba7826624ea4c0c1e90c3924ee49d8f49089e3d1249dc45108a63f62443c5b908ed0cd6443833511f71c9c38f89a291e315cc25c48d98c2e22de2fa87ac91670b3417540718dee01c2458c68f0b924a02404c0bb101122be12a82511ef922ae7af82532015227e0f48d94911f13dc335885b0e01221e41580c7017602240418013010e009436983212206085449d837506e206ec00588d9110e225c44781fb10fe23c40f488b1116608cc45787150b7216b444f88ab085e3ddc12b9058915f22bc06480bb010e19d444f84cf116e12c4159905a91e3021c6ce488f86e20dd404388fb174d221e044832106e2002c0dd83750176004c88186d31b6a16dc38a88f111f6221c396888e91f7004c01289810cee0802478c013004a093c0fd88f10e5a36ec47d4dbd885e19b26ddc0871b75) (ReplayFast.packedGroup 6 0x43e646c82f0a1ef0b6c1ae833aa1e71be44a250f1906e1d2431d50ef9c76089a876c6d30e120b6c37a86d095872b0c12350e181ae091c1ad833aa1af136426b8cd2813316e404c50cb8e5234a2561c60b1585431638490d895bb0e6c56e4ff39fe61ffc27a50bf81aa00b412350b981d20292858c6f30da142be2ad8dd49b4b369427d40bd817a209a30ac39b0c2941963d685f51729416e16686ed0b41416616682e8a06b22dc1784f858b563e140b285230d961b3c3ac84db0772049a805c4e71b8d400e6d288249ff7200c34d814a9ff31b4c6f04ff78266372e401869b028d186e37b83dd0a65117622e8dcb0c353fce2fa8dd09fdf012405647178e2e19b22f7c5ad0bdd0e3e1c6838e9fd32a0c3918a669fcb15142aa8cd69fb31814343866c907720ec4b681269f7735243918d269f730b6c1ab833c9f43127c329483b805200ac41d4f998092029a7cbc4930bf93e3607680a69f0b13bc0b485229efb07ac5ca4f79892611127bac387093611127b9c5b508be124c25c84e309c24b22729ce530a753d8637886529ebf030c9644f5b8dee194a7abc089218e12e41c08f51822a00ba7a4c5c70b193d16964849308f53b4e069836680df022425c838100dd3a9e2e18cca9d4b04140904bfd9d4a1c9438f8bfc9d4b2ffc3958d209d47452419b4ca999521cb43938caa995332a43948cc29d43331c390871f1985331e6628727198d3a7674e87210e4632a274eccc50e5a32b274dce951d3334e43908e978e3e34d269cce951a6e1c9c69c4e958e461cb43948d5a92673a444994e938e4234ca748c7230e5a355a571cae3159b2b343908ad095c71c8c3968ae2980b3014394872b0e3e301a602cc050e4a1cc469c4c05983a1c8c6024e8d852a0932745c0290056093406a92c89d1300ac742c019024d3a0e00c8200898b1cac60a40cf898a035a010c021019d39fe274802e819f033c9644e7b8b621f0273cc6f70a6539d637985329ce313e4736c66b104d39ae24f82a1049a00b49644e698d961afc2994e67834a042c0b64e6390ae39863d487fb1cbb0bac35884f69c6f03dc2684ded8b8e37b265accb5197937b61e590b8996b1a0c65a4de58d021a1c6294de38b8e22326efc6810d0e34b26edc133229537663408687196d374e01782e31b6313ac3684d6f8b8e33623dbc0e50f6d357e06881c4939327248a8926297df357c5f8872117dd357e392872f1989316633f8cba97570d1c5d54c178ea620dc3394939982e1cbc3988938982f305c39187211805305e60d872d180d2b0e0e984da952b2a54397873115992a5654a872d15352a76329865907c5297652e872524d523de47b8c5694bb305c60a40cd819a00ba509c4c30af217f24d7c3b9134b07dc26d49978f560baa4c9d2650e421c7c6aa498f931e1c8439389a4931f267c38f89969307260c390872f1539260e5718725153525f638f872715c525ee48e87210e4e2b924adcd290e42349249ccd370e4a300a499cd330e4234c2496c1d9053a093248ecae30e3e2b8247cc5530aaa150461c48f18c6a3712457c5550a822b0a000c285000104d606e8134915722bc455400380f6000a45fc4971add0036071800c8fa316c43e848a38dae377a449c2991abd223626b8db08ec30a343b048778b5e23c23f4c5ad12591a8e2d486a283b7076c71b469583521a523dec5b911451e660cf813c8ef716b462c4755800a1d52346c07d0e0e02046f2912d1bc601fc6ed929b1bb24c4c6f686c50d7a224a338c7070e1205c401591ab01a64b240d3800a8ccf0b5419d45918ad624ca19cc1a9117d02a633888b500fa020403d807f0d1a02a42c88f971eee3d64333888d0fd21ef449388f906723e1438d89a08ccf01ec03f80811eee19dc134897d03d63d822c8c0a9116a19c43468799089a1c4c03e808100f601fc2c8888d0fd21dec3de8813124e23e40bd887712f6199c4ad912d0bda11242c989951eea124c1c0838d09ba24e47bc8f730972253c1f78569123905ee03e807b02f525ee03e807b09a625ec06a849f0936091c124802d03c211240b285231ea63d6c7ab86c1112525ee2f68445005a0e34509824a92db005c00c883b848e035422240a9916a19c441d80e9015124964b68723134102a64928799089a011c054492d82ca145a492c7130e1e1c2c040807f0cee09cc135897d03d6400a41dc8b50ce21a340748799089a01f403f8591015602a400b80190892111406a82470cce223447c87e9059e1ef419b46678e2617be0b285230d9e0d022c8c98f0f32020403d867712fa26bc41d866708ba116c1cd8397095224e448e892512da020403d867712fa26bc41d866708b617bc2c8492780fa01fc4e449258e26220a346c671131e22d4338868c91bf129415080d6912718dc32989888d1b1e642dd8591089a1a3433d47e980f601fc17e81e704b91a36040807f0d1a266444987e90be619cc30286551311224e346899900fa020403d845b112625b44d0872512120c7c0dd88df10ee2436166914302f5224e256865b12391a3638f89a08b231c4c03e808100f619dc4be89af1076199c346845d0b220e4c1cd839712b624e448e84e1097215cc2bb896d0e522662338c8b50ce21c844c9488b8e421cbc48647eb872a116c3f5876909f5220e2b985fc8d47059471746718f3219c4040807f0d46))) (q (ReplayFast.packedGroup 6 0x2b8c7488cfd16da347c30186ef0b7a13741668688a2d742bc270806e9b5724e418f916b06421a8c396872315c633145b68dab1a3d39560db80d6984b0e6c1cc8c248d4724e4190872d0e461c240b285ad215e1dec6c588ef036e17740ae8ae31d22267c540842b0c06035c0f68e5506b220dc351516b92720c7c876916aa0070b34801516b8e5a1c8c5718e9119fa33145b682cd0c061bbc26b85a10ff22e2a860ce6d18a91d4e2e387528a3b14742c746b790521adc86050af8da600842d68ff38cf6378264fcac71686327c0f682cd122e19646814c9f958e30f464f81ed215d20ce1cc855b1fe51d4e3a98832907710bc41d4cad995a20946704ddf9bbe45ac69b4591863e1b4c01085b70b2237848ea867a8ea70b343778752a3ab16e436986f30fca137c2b5880502360e9c32f81152292031492e9164a273050c09f802905c64482344c6892271474e0f589eaa39f16dc40251cb900a0e4c87e51bf8de616e436984df100a164408d91bf14b547262e085c319a135e6301866e94b71c246bc912080df05944b18a5b087a01bc2f351c39c66068458751bf874e37b28dbc2091c8546ce3d48766a3631814376867f227b082431d451da27a147225ec49f071e4b22067c4bd019d26564ca91af9bd619b28a8c02d09e1449e27c8e6d1ba136ae1668daa9b5319ec38a4c4783da41622f7c8410409115e736861c8043115c74c80211d3a17bc0b2814d0cb6115c0b089331a12454426c88110ed213dc27c855b224e1c8462345ef88ae24e418f832115c600840b0865b1d3a17bc68484d9235a448436782cb0d860b8c6d482eb0f5e06c4335813b09ee14fc8b2c5370a7212842f24da985963a146d451519a1245948a8872118ed46b600b8029024d342668487211a0d46ae16683951b494516023812688af008474e914502c217bc74d865b0e5a1c8c6468d1f1d22115c62f51458e5a1ca43918d5b21db0c8449c50bd8abe152c6144e858ab6151c61a45ef82ca16b401085ef00de42f48768b0f0d9e0b8c28a849d1d0942f601085ef1d36059485e85ad0daa1c248a286f309ce176c368851505c63a128a2c16500de179c06480d506e245128d4c55f185d469e25991a580da3cd28d1c0f7038a034c26751a1a27a430a8ccc49d0bd9464e24985eca31f20342c74e859d0a11128c6c2cd1585462e3908a48a30f12c42568c2ca2fb13742de9138a1db059474d8021217a0b6c8be90eca30b134c8c1c30f067546062178dc4961f0d04587833ca2fb13bc8909173802e049a8b5c67f1a5d459663d91511a11458624e84448bdf05942d685ef0a2d115e26c842f0aa60e5425684f508ae18bc3ff515189b2433a8a6c017005a0efa893cc7b072a312a888d12d0a6543862dc86750032027c1dc89a2a17f155c2ad8c48a17b1b34305912080df03140374d8f8106022405d80c91b1d006e042801b1e913f866f6833a803f007c0f1824301ad23e67f088f90ac238ac64d4fe1a17e42f47f047738b861dca85fcc931956153461550bd8a8a156461a50bb810a00948904fe19892150c66f4f858dba1b8c36f8b649eaf181433f866e804304740108ae295933d5c56485bd15893d5e2e185c115713d2619e833f010e37b2463c6d5118d3d160428087067d3a5e05d80c5038939d62a88563186937b617082e3005d34e630581e293473d1423c4979852a091a4b7cb530e5e2c22351c673045e0cfa010c5b7004213846cd86a302ca145424e806f0bce25e44028d39004213842db81650a2a1a8c24e89791b3601bc2f3880512dd25e61db88f187021112010c02111e234e401088f112df1c843918e9691e3177c2db880507760eac2ef84df0b76444402d811511e200bc88d80c50bc923c636a870905c2182c368402180420584499893912de34e46f683b1099625e439689a3133e347c6468c5f11e210bc2568cfd0b7a42f24bcc3b112f225d44788e749bdb34e42db88050cb6132c73a872d1a3e323467e8c5f085e16f46f64e7598f63424670842f1896153c69b8c7b1896132c2578705217525be36a87090b6e1c540b087210e461c7c6838d3518ee10bc313831f16a625bc4b585b7100a33742e381331fc2050409f80d1017e034c01482e321c137b625690bc9bd30d5c16d8de89587079c17448f187760ec41d586d50e12137c73a811510a21bcc01782e10da1214630586070321201626f856b09711a560f282f080430224010849d0d2a1794037c0d1035e4512010c021225a10ac2db89331272058403785ed0892127c01680191eae14fc4288e950e461cb473a86550aee347c5b68cfd1aa2201462f485190a234dc5ab8d39059a19541758d2f11e21eb2428c7210e3e341c69a8e750caa15dc66e8ddf1a5a37b462341618daa19d4862406f973201bc2f690bf089101be1db8675004216dc7dc8b9902c22b0c06080d504864b2400c838d00de2144893483b89ba3d222f7c5ef107619d47c251498e1200bc17089449f6307f47d851438702112273ac4df1ce944f63a18810a23f1c2488f48058b7a137430282cd10093a9e2e08ea69ceb15ac73a51338056006409051318df2183c368512f80da052a88bc6cb0d82445a893c5b50112046c0178381030a11ea890c341067a0a7c123511f85b6228a88bc2110ca544562e38cd6a21b013c1e050ff8dee1b4287ed035187d) (q (ReplayFast.packedGroup 6 0x44468899110a45b06740b5522b8cf20b0a914c2ad0fcd489e8ad8218a44b076c10285ef005a0c5410c474f891a1d3a1bec48706fa0f3a717c5a91c5d1f8e3fd87e292d749f46d08b8a80bf25ac02f872312d525d636b84fd0da125ae4b5872112e947ee1d88798942716c450950bb814642ea682c5ad1a0926be33c89ae952319d45484b078b4e47ea3ccc5a9160d11d6081879882630154098447388ea1c4c2395223809e44d409143bf809e0efa910c0f72469487e8ac914124f9486626c84f70ffa456290ac27d04f60af412652138106022423c520f826e483629c91db0a6d006e0428087018a031c403801a8003037400040cd818e033248cc5610ac62462905c449001548268de800aa15f013c0934c1da15e3072900c181238536de34386051b6d47f61198258a3f717445bc51f1809a07ea059c41101660da26d8c6f71b6147b60d083650389415e0428087068140068f8908c9ee322ac82b8f7104ae400282ec08923d93dfe80b906904ae3e1a7bdcf7b20ba3dfc12a90129ef747ec12882571ef547ee7b28253200d47de1a4834713d947d6208800b1c260f328f8d0ab0e3a42b28f7c295049137762738ddca33b01148914cf7834a04f2059d19d0166094c2054cd39f720dc47198326939308cc4e449658052259264fccd3193e33da8f6c381005d47a622486090702136a14fc29f0499384e8ca8e12a3cf19a411b51e5a5ee002a8f1c38d0885265e05f8996a3bb0b248b08532a3b712841f2518ba3162a0a857cbdb068a2dba83bcf0b20e20fcc83b41638b5a13bc0b190af23b3458428a50af8b5a42bc291844502c6446a0afc15f0a4543f637c90bf0da12c4e87e8b12a3ab0d1c57351bf86fe451a73ac5611ce946a60f38226a33f079c9314365818202fc1b2518b9ab208cc5ed516b822600ba8a3c2d705b200ba85fc2dd05be00ba5c2c2a5042d1aa62ae8561185513d635484f496272e141a58b12995742fc8d48caaa2731bec27582df0da142f6051888695db0d1c1a48aec96eb155c85e4b0396ea0d2c58150fd86920d1c57d4a9382722a4a876c5b30f81435608381090da1296e36e8a5aa19f068c2f350bb8b72230a857c5ad0a153ec65b6834517b1154e2568552987f13bc2914bed8e3e2f622a9c3950aa642923f6c3590fd92f7e2d9871497bb2f742ad8bde97bb2fb42a78bdc97bf151c5ef4a2d803e06ec61f4a29945a1c845144c3f94ba3a6461f8faf130607b481a8d949f5f0c7466a4ddf9bbe156c2a38c38944f330c2a38cfa944b28942ac8545144d2896520854d1449118e23187149d333a64392872114393a66540872f144135d65a28d74987f30fc1914dab8e7e36aa74acbef0ab6151c6f5cc370e4230ea6efcc9b0a9e30ba61fc2d5187d36d670c82e8902b14e440a85329b570e4c6e84da98dba1b8467e4d8b8dba1b8c5b64d75875a130c8ae84e30b6617f40c4911308e534ce37f8664898b1c9c2624673845e19ca682c1650a29338628a85e88ce710ac3394cad818202fc1b34ca786fe0f9a09ac03b0269327e2178c6c992b1bfc4c9451d83d214743804c7b89b2135c6684c7585320d9a56fc8570e011cae395872714392b6e56d8ade98c3317c3928be095c329fc0f68ae098ab31843908c5c988f2a946904c3f803e06cc0c08b0e96a7060419e4acda3162912565c1bb19a92a963908d1c94d306ec00f4a5b8dce1ba459f4a59a0062a92037c5c709ba01ba2c7d1470b1d265e06185e8926724cc4adc7250e5e347a499cbff11df1c845fd48db8db236a2419c4d909ba326a263c4c7097e035a3f4cdeb219d1e7e2a48c948eb307b46da8c3e8ea71bdc36886898c1a236a0ffc02d03fd007e00f8e99003e3a52140c2811ae916460f48fae8a3b43546ca406f8dde01ba010c15d12b5007e00f802112b6007c010815d8e461cb46a3401f9272007c0ae859102ca42bc6cd91be82bb24e400f811d0d120c7c010916b2272177c0ae8a6319b62b2c5a88d051a6607b409985c71f61057600f916b12720c7c08e86890c062b8c684851d03da168c26e815d0d472d5c3908b5282bb0b340ae879e8b471a8c670451d94d21c84532415d8dd21bbc670401f8d1224e418f8321003e42bc0ae8a63194e31d45658b511a0a07b426c839b059a0ba421ecda109f1057649c8321003e42bc344831f02ba3a7457184d9087a1c8463b8a65073607b487e401f803e24ca02dd18f0f4d007e49c801f06421a2418f860300b6057474e8ae309b210f43908a6516a607b437482cd0f3d10f65348b57106607b41668c4b122e1964697415d993e296202dc7090b7224e419086f30da605943bd84e71b1623bc0db8a5b15c616ec2ee815d0596016c21580d706b20cfc1178673132e20da00fc939063e1a2400f90ed215e2b344998e9d1a12180c26c843d0e4231dc66e8b53085e1d4a21ec60319c229a45ab8c7b0dde07b4166919f18a901be099851c803f1a2449c831f12663a74301801f1a1213648768ae3195a200c335873300de1c845328c4716a501be6708b570dde0b342d1401f92661a2449c816500de06dc36086cb0d9e42ec19e8759068244841ad822f09a6007c21e87e9094212943298ddf1af220dc3b48cad9d3a32b441286a38e423372344c9391b561a2435185908d1324e46d5811d063e45ac3444e9183da474a344c72d0e46) (ReplayFast.packedGroup 6 0xdfc2998539035a440409d86930016228a993c4e7244d4b6616892d88b970f2429c44b7890212da049c03b073a172c049532583da30b641087a9117530966128c2d072e318a991c6ff1d354c8621084caa63f44cc308913b002e048298dc2cf1b694be6324923ca37f127497c406180c246fa0b5c16b02e206a428544519e42114478f4fd792763f5a7dec04f1d120f0a7d2c08b25ae3e9412b8fbca63321041f15317802e00a409148018182200298ac11902261a223edc04f0fb543a617c8bba979343a45e48428a6270d141a58be29793124c221448989122f22893c39b224d39fe0848e7e92e7125429d43338cde25cc1995311940607d4970530f820a05b27c6c0471f194c36082819d02d94c2e0749309808e029a0a3c147236622ca983c84107cd43e60f590f8a60b16bc74d4b0595da2c1230cc1eb0c320bc2981cfb917320d5c0858d810631186645b86189b7707ac6dd53018dba103297fc67904f94be61c092c89c57134c95545619c564be42ae85611925119624984650bd94be671592f919bd4bf626181c6a5f338ac2ab8c9aa5eb16f467e52f1999a170c68152eb9a0e472468f50f1a24a179a02ec6d500b93f667ec860521e14ba679d8f3d0e3a3c62973cb0b07fa3cb2972c67909994b8e26f9292a5c319dc26d522184664882076c0ed01494b7e3848842a17b19e485e52dd8906066c39b51c5854e471296dc469228547de13082c2976b0dfc1f145958b2a05b23e3c0510c561f1c5da51e788be133288bc295058d32ae8ad82168f3712041f7879a8f0b03dc24c8784983b103c3e5490585ba445c89847e1851a479a3eec3ef0fc117366be824c8b7f143c3a785cd0b7e1f723c2c421120910de23f837b086d082e105878501f91ede35087b6976b1e1c5da4b7b835a04f2022c0452209165e24e85968c8b166c89643d58c6e0de424783d48c7f191431f4b0d8cae19dc46e4b0b96163c8c1fb90a496170fbc1f98f348d5332ac2b186a895eb2c345e7834516c92bce5ae8c0d068a2f1a500ca0116160d2c5be4a0186920d1c5794527961a0d241a38af48a43149c29086d093df2dec4f78a01069628825bdd1f713fe0d14508452f8a5614bc8ad4b1396263072584cb0906962dea96bd2d704aa09447a152d79e7e094c7d352d5802e029c13a52bd827216b637d853682bf16b40af52bb89ba163295ac6d50db20744100476d80961b5436b838125691d8624787610c6e1db2693c6d30dae1b6469392bb0a82152455a52bb9a4e1b4c36c92d52575349e36a86d3257a4aec2a281eb1a4d4af636a86d30dae15042a492bca5ab151456752d38da61b6419541a78682069c19d4af1868e0d2457852d181e601d28eac34923a92e965988ba5068a2fc25d7cbaf16820d145fa52cf81e201d2966c017005a0f0a6dec6051b794b1e26f90fe9df70d1c77d52c589ae151427b4f558cea4b1247ac0890106021c042808f1eee3d54217815311e94b162da83b7242546be1d88e4aa1b3004c01282008b1b10bc8d7858c9ee319e486c4d838dde04cc6c14eb18106021c13c80830026021c0128677040209d2197d19f065e47f26c7c6751b1e0ebc90947ef810e02143f74eaf9d5e3dc475582511d613dc612982551dc13bee04180871ee13b7e28383c295df021c0428aee9d5f3abc76f82571df53c3e7608f0f04ae3bba94ec94905d9493e303929c92c700ac2768963249e142a7f0d2c504823f82962c02f02d23d224d2c67707762692961c27b01d6029a034c0ef00d14b0636a86d30cc94afe07180e11c994af60f58cb08f9b01443e683c294c307ac0f38a60a5771b5436b86d9194a07ac559526188ca03b493052b98da63a6a95bd1b50f9d4ad623483c4a5671b5436b8790a563175c6f852af87c214ea955c6f906310cde1678233066d44f6376913ca54f496c8d452a58bc21e9a421c6d710854a8e18d8c04a53f07ac1668dbaa53b0a743294597871a165c9644e2d92c638b4285529984820d02811ceeb07f2408a3e1c0170f854a5e02380aca52b0ff483952938b6a0edc25c51e389ce478a946c20905a20c0a02ac05300a94a2e385827723e93b3615c8a4480ab015402c8ecca0fb1204242907ca51307444ac52878dae1c1c2d48714a507169c2d9816ca4671c4c13c4a398b6e48ca504c45304aa28e24eeca0903d62772940c265058549fe8f28381001544ae26f84b9009e44aa93cc5af0ace49de02784b8a4430d2c1688332987f041461f4e4b89be392a150c087054248825bfccf10a8e32e2586cc1316fe0d2c586527585460852937c2a104990fa624a83e8975703dc2fe4ad597e62eac67e4a8d83ce07a456a49f9a4de2a340f389f8a4df07ac0f489daa4db0be43ad43158436085c18a915aa4d7009c1e052698e3e1c9c4eb5267a1aa04828abd11912b115362a686e10e02455c5614009893a0022932c58702d9498624984cca4bf0f040158120a4ab19c41aa5251817e034c2664751802a1d42927c1a902d51d4601583c08b97172c3a850e3835a438a14ec1d9053a0852087d2270436043c068813a99ef042c67b524d8082049a924c49b070e0812921c4df0a6d0a6e14d934921d54906081813ea47b0a9410d4f978ba63e5c285523b9ff613ea7e0c49d08853d3e7e082551e9d48d62da847aa467431c25c511389d614e2065c7070195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d2865c6cb0d9e4d7a055c0eb01551ade0f48d97055e1ada008c0112195237e00888de9e3b004478e535980224d62101c01104054c4600893109cff004473f468980221a223a9c0110ea54c5600893148f8f00443e351c58022471272ac0111ca93f860088fe0a1fb004487e4a038022280a6e9c0111ba528e60088a3885430044150505d802241723f6c0110fd93d460088f50a28f00448a344c78022131a85fc011217d033e00880ce9bdb00446f64f4980223d228a4c011229125160088944876b00441da4bb780222eda427c011109d224e0088892931700444c549cf8022273a86fc01121bd035e00880d6a19b0044866402f802200ba863c011218d4e4641a882c95bf19e46c94a2da5ce28b256ecadd15bd4e3e33c87c0a71b22dc6cb4e6d9cda20928a8d1511b2947f633c80a304f545468fe8828934700a48a8445d885611722eec5dd1345071e33a81c6a71706740c081bea7130c3c14e5387874e3e929c2d0b303120484092810922b945ae008811922d5445e07a9116a65703e4995445188a23ad29c1c3f320890e761bc839ca70307d413e537f8cea4df62d88d92a05b40b479d822120a94dee10f8d6c931f3bdc7758907843e3c2a02fc55d01790076047825e8023263c02f89070642241c00e801126f306ec090537784423ed29baceaf1ef6051472952ff8b0e110a848c67710853f568488fd49f97028c97f499f8a323f2a483c9070e4a241c397899e910716bc4414fd38b5e17f2485c2231e75241e483890a9bd3089477c4b9ba1223f4a483c721120d069627084aa828723ac0858143034a37a25c8cb9b170e12c45c84b9b895a12cc5cd50cb8dae43542818f1c8f071e0c1834ad1925a09d2564c71f21952b1e5648ad1158d47f638c91fca3c7126c8f18446a6e7477c00546c38d8613ea9b8c71f18b94dbe22a803b07de0de43cd92b7073d3d6603d80811eb14db64ec89c50b8e27029b5ca81055e306a347c485050e1a8434744378cd210da9b4c2af057229fa8fac6e123e93dde03f807b01023dda2a0c7270a812e0e1a58b82a12f0de4902507b8a26144483d5091a1221464288908ea12342442899096a6cf35243908d44a40b016424792049fbf1c7c7ebc72719193d1e49d8fd71e8e11547ef44bb890a1a8425d5365821204a29b1d28b0a6d4b1e0d185fca4b715bc2fe50c98a06442a2a0d0c91a6a33ec2a08cc28513141c0924237839e0a2411b48df810e237a7b1d0051ec6094c8084ad195a2171c55d5115a22a34a261dc5c10b7a30ea883d2c7220d474e0f491d2a26f276439089d4911b223467d4c9399f623963908cfe8f6f12143db45dd8a1a39d42a58c48886b324c2ee437d886a23941be4fcfa4b608b205ec39b017a18524d1ce751872157c66f47e38a1e14447e7466d814619e44d1454389ba054c33644038a8644dc3f18402a6c3030c06981bea6bf4c64329535d89ca0482986d2930d962a428c7c3af0cc51dd68c78774a61715ac97151b3a3664c0e2af912e972747545c9526b802649aa95ec605227917662ec92bc851f11fc14752c7a3b6246a945c19f23952ffe26f8b8092b7256c5ff51cb975606fa6ddc2cf1b7536860f591ca98430c3429c4b798ab6155c610415581ba0552579c40909b5280643285d10bfa130c2738b7911d614d2361cda105dd1aee5008af28b9b1b0c35d86c90d9e173293cc7290e4e3372919c16b0a2947d637186dd1681479e52d86ef16dd455616f930292c71b5c963443f887e258a898c7092515206e0d1881a9f2f169c7cb41638052058a6bac5731ae900060c98000886b121c21a4437889e10da3eec4810fb902ce8dd80b28e9f143c3a7401b804e006a4fbc5a913ed42ce0c4930a9d2306049864e1389be49e2098c3ef02612a763788a9c82c700540b14ddf85ce3a426eec70923e9006e009801a98831c1c6ee4c3d8e12384a614cc291bbd2146304885098670b7489845c3986631042e18c3ca13f07f410081d32465427607489609e3b01348aa45958242049402787988407013401781211776080c1d58a3888d3012c1c08469078106a624991e6830f06a408281870b2922c60cd871d11612c2e78e8b0b07f20fd41f88f209e3b427c78e83ff07f63caa78ed09d08023c7284fd0b3213d4d6e2d785750bf94d6608d81150d114d5e151821aa6ab15ac0d65353803e19e4862528d8dda4a329a8c5b71c954d3617e825ea69715dc5a250f1834643c29a3c3390a714d162d585e4a68708440f1534185a2238a99fc103027947ee2b991faa67b181c548533b87ba1bdc26f8532a5cf19e46f052d78c0244f2879c7b30ff142ce97390b29d0b2eac26685fc9a9b075c3118958993b347c0a989d69927324c6a786871aa9324e34086831a9917766a98d5b0cfe356218bc1ab062e0ada0afc5dd02bd2b4e0f381e915a530ae2ae8c9c9853158c2a8855d18512dd65ba8e851856153c6494fa58b6a12e239cc07f0e713b7e0278ede9ca73e9496b8f4097ab13846cd87070dae159c2e88b0710ca49e40828bd5070214d492e88eb1ca60b6c87982c8a673181c87f41c581ea071299bc5390206205299ac209266704cc18341478266051a997c21b05460cea996c1eb20cb419417853298c4e197a3f4c6c70a021f02336c42f0fd219b21c2c6010c2906b626f84b9009e0f0401583850702) (ReplayFast.packedGroup 6 0xd8e1b19318a85b50b4a18c42d082a0fbc20d542d9616181c18d85af0db2364c9bf805d0c52045c09f811f09fa0bd405689750c7e1934a168ea8a85f1c84647542d86ea3c3c257907700da3bac10f8ef69e1f28f4647806d0d023c3a754c9d519f629fc5b58c8b00da023c0998ea8a85716bc3138d930a0e10c28e4ccfb1a3a171c6ad4cdd99ba46962af854f19bd337618d91e10b06337433186650c0e47242658c792349472617c8a90a2970edc2654ffb8cea211a7eec4cb1615337667d8b6b026649048a54b1d8d0219fc67948e5a3923372306c60d0c1e4e6234dc69b064230a234dc32116e22c7419085810d360c6ca1588e51fba04cc7fd542b836a05027fdd1e122953f763908b6e9fb71c848c54f4b993604cc5974e278266452c01f919d1c4e0ac47a58fdb1fba4dbc7f1469b864233ec661882510061a6c18d8b6b026605226e5c72116b930e66e58824985f17843fc4b1d86360c847fd8b75187230bc58e8ff710493fee1908ffb16ea32a4a15832106361cb497a9423104950ae3968cde9ff72dd462e8cfb198601b47fd88249bcb379462f52f582662d52975c4ad1915337666e8d370b8e4baa8e4d1c925ea4baaa14c4d719f9509e52e94258642264a749c6290cbd316e3968e9291ef23dc62d542390061a6c0a4c06d029147662d7857909be1bcc4028409266d2f5630080bc88070e541e58402955f1c1c5574b45940642fc45147c5a58e1f12432c865168a3154583818117a943f627091d9070214527cacbb30d1243f2227c44f08aa3e52a10c6ad09f1507e043808304f53816302868722792ace2d491ae955f19dc36a8e0491031c1c7024549807e220413e45458a8a2abc2a48ab2814b02942395249a49210a2170c2e1048250761a081a7261d506e33a88dca3b313848ec8e2ea83316bc8d753df9eaa4c349ef9292a82f0ec48f34be397c21c845f1540b8726502aa0ac1eb20b1504e17486ab0e01258e3038962a8230abc529540f8566285aa06cfcb222e47f2a05c4d510ed3a3613d8e8d04f9502616893349533082454c54078f7a417485e49df83d607a44ef5405808e454251ac4b31469500e2598c70a80320044c553ff8db22f7a9e4c4d51f494f1e86382410ee14ee65488f55278d479e08b811f1b390e261c484b89f77181c9dc4a2d8b7228b225dc0e509751b8637091e695932b247dd53b58a064f22864c383219110fe2d5843e903703dc40d41638056058a7acc07d1eb102c6385827d016209ea6e9c7091ba54d5637993549fb31a1c7ec47b7850e1eda098c0df026116fe24685bea6230a5c18a4e2d8b5638b25bfd3b516fd36766ce93109fc33d147f04673a3fa19cc85d53fd8d82432a9d7d3ab088a034c09593aea7f71e1c1e2c04f07894fe624c84cca7ef1bdc1ee84df0ad220523a9d3f310ed018636c80610ea5452636c8aef229146fe89691bf0a7922c601583df11614fd61a59340a7e70e8c9cc53f189724fbe2719398a7db213c19d461b8ada186a9f4c8f327d14f7e08b84e321bd4cee0b28b0e9f2f15cc3cc8b4509c23e5c9d583a308892aee2b4933a8c37139c2e8861a8aab15442ae8c988a8b15542a28abaa5e304142ca51158d0234fa7f2c2cd15f13a9e1d6847a95eb3a9c88a45278a4e2bd2203c537080e14f2277cfe509dd35be36f93de8b834bc42e08d6e91c3136447053eb8aba32ca9f4cf750a754f9e26f9336a7cb2c9c5cfcbeb068a2e7a458c4e91029124624888b0a7c70344123835b0ccd029600c80a4a7c30e6c5f54c1785a2305a9efc6e10dc62ce29ddd3bb04ed4f760748278a7b719e442353d9993a2f629ebc3ab05ae4e62706c6d71c19032e33a80caa467169c91953d5816649fa394c72916ad4f4e3928c0aa78b36049e253d1a1aa048a9e7c4eb241d4f061d593c0a79b053419b500b8dfe3a82432c8651eea402a9e5c56d10ca3e5c22253c9821242ba9c0c67727014f1e304860b27314f1610b829704ed29e636f8a78a787030406a84cea783181c1dd879ea77f03dc26745d989be159c2ec522da45a002a9ded24908e5483e37d920ea7773e6413c53b98c12441a9dbc6050b1944ee89d90d4a76b15742a88c96a27344ec89c53b387463d429d8c5a70e29445688a8d00a75f38bc24e93aaa75b4c7c933415f89ce057a9d5c4e10b524ea691981050a294e9e4e38a73011e31fa9d2c0bf01861792715c2db06ae3ee45cc8e671c554e8e36b870709c21b42916ce110165329693b802e8f3f1b5c86390fc89df1e7c652435d86ba0d7c06b44ed89da13bc222922d0a2d4e6608f9398a74309dc024827897ff384c2b383c117fd30ae2a88c2aa73f125498c539d837a035a9cdc11b217d402e2e8900a80b7016c93e5399822e00ba9cbc4e3105d4e563908d3ea6271c9c94851d599ee0c6287fce7f21fd4546082812298ab159c5ff4c3583d2454229ac5c30b82171c61a42c98a7614d41ef82c8972716c456f4b7199f2315257fcb9315fe2e4c9898b7097272e4c1a291d5163d4e4e89991609d470b441198ea28093012410051719afa092a75cce670631305e1198c16922f0b3448b4ea3885e13740a98ea30b25051e2a581469ca7394c0a28eae903f49f426e805b82a6016a2f9c81f0be635e2706c4df0ea52a860f381e9154111462288e0d089e115475c4a2b9ef645c4515535f858e)) (q (ReplayFast.packedGroup 6 0xd2c5768b7691bf331462c8cc08b83170446f4c79a58609da5d2c72127a52c0e5d28aeb96060d1c1a48aea91fb224411988fc896331e42584de9a18e1d4a6f2c72f0e4a317a697cb6b026633ea68ad09320be19a484c4ca38e0e4ec2628c6cd0d9e4f5c4304c4b91e645ec19e4c499e320fcc8474c3b8c3a2e541cd8c80985308142144c27a4f634325bfd3c308512c364dd8ca3174631942a18c9a92eb2dfc4ba488d998622345b54a2b8cfe4452504ccaf229e342a4d5c39b198525d6689914f19710d6e1ad8e328b83170468a85bd19e5237e2e08d2e902b14dc209853c8197478406546db908214e2354c4b31645198638687070e16002c93f8c288b0b476c1f288df0a6d14866f4904c83e707cc29083ff080241c2290cf0b07f63c1a0f9d24f1e19032e06581bb03e6032c1908521023a1612290c11d0d5210c20f9c1f30196382433041f386ea07ca241c497099907ce0f9866101963aa419086db023a453489a86d902320bd4501848283e7032c330811d1d520c8418d86db0db2044c08c82f905ea280c6ce86630a4206ec33185850d52132c0d881b7051606240f9864f128107ce33186f7161614ec0f9829d1455032e1ba80ca8c9744b440a802b222118fe37b9129266d07fe02881fe8a43181c87f40cb85f2032a241d0ff0cc50ee624684831e55032e36d86d90c96198429085b126fe19d49dc80cb1bc21b1c35e86c5262e136c1dc8123020646fc00585c3853e44c2154c3e10551148633083210c9618fc33186070db61bdc2b393170a7e1b6417a922309b62c3438586d127a2148427384e9008e11242e1824b0bf62dc44ba89ab00da11424baceaf12ea0ff41fb901b20dd25d67579077044a3d8a31fc64b0db60c6c330863f0642198c30386f70db20bd491184db0e161c4c36881bd24ba25d42fe852b189518fe36d863f18a925d6292897309990aa615480d68c973aa419086db0c9619849dc85850d524c5c21886d928360ea41dc9147005e040c7dd8db10cc5237e06982b68cc30c84332464b9d520c8436d82f50c9616149768117023e198c46e870b1c19192e18d83210cc21aa498b864b1281198675486db09be045c08f866114062184313912506e21b6c26f8661022e3aa408f8a0310c249fc2848d9290c312e438984da8cc3047c08b86db05ea3aa419086610dee383438681ac90b706dc03a46db8642076434dc1bb1d3512c662e8c27096231220ecd1e103b1192e0e082148b870b5489093e3261d07ce0f188df0ca507661908b710db60c840ec81f30cc9076634d81d90a0e142419086650c4e18fc2ee85c28c7f0c8478745c38db2387a0ecc6db005a005c190831b0d3619943318b0d277202b443085c30f32112431f81d925f2158c0368f231e0237947998ebd14123bb231fc32111ba1c4c34d85c309721b6c01686652772198c30f82d703c618fc3e5942d1d3518fe3608b0b0ca6494415045c38642199434d93b90db6005c3318b0d015a237438586310c3e184c16b86d90b0613f44ba863f0c9a192c1ba85fb0b86216c3f9943704460fdc838485b8b863ad461d821f20ee3c1c9b78f088db71a6c36d8ea90642314433246db86422dc419086d90d363aa433282f911ba1c4c17a870b0c3e047c86386d10db612e429f88610e02216c3a2912ea86f0fcc3f9486190c2509a637cc6d191e171c637523fa47e2a0a8d2c44717f346242394b1f97f22c7a2eed1a50bb950ce7d28f55218d31461d5939891ef314447b51a59cea469281dcef507e23bca6f4cde91dee0ffc8224de988020fec77949419bd225047768223202537a681d8de91ffd50ae02793d0a7073bb481483f720494a5602783c2a49f4a54840504d9df2411c1fe90509e4f18ac0ff4a3394663be275bc637212d170e75b85c283ff07fc1e14c2988f617b234dd1e10d3528be015801902451a6e34d8d330dfe16046148431145e4dfc17c8663262e3c9c16a9223161a44840828123003206f4700824701aa13341f18c4a9e4f1a6c37f8c291a6616042188a2f26fe0be43318607262e3c9c12586ff185216041ba92971ef6458a793d2e10cee427490a4c4b96162dc2519d04707e64132517d3230d35070606080d103812816420911b263126ae5028a33135648645174c3b9dce3bbc7558edd1dd63b9431b936e97f31c8458d45c39e4e3bda153c2a717f114d629a85c31876312a825c7210e5a312a793cef307de3bd275bceb707fa0fdc8214eb7a706412a75aceb51d760fbc75b4de59e023cf43348f3298a331446f24e279dfa3c9c3348f1e99bb3ce479886691dfd218634d832119ba389c787853f05f2047c5c084e30d961b048f0831b0cc61994586941b176250b43e5886124a22404a158eaf0542493a480c53f07fe0fe4480901b844a406aa16cb810d961b1c36091e128662c2aa15c54f14a93d0e2508bb49e1f16bc33283b70c4e364c94391432869389e34d832119ba389ca164ea9863638c657783349c4f478418d86d90cc61994318861328560be408b91e72836237409f92511c621c2c17a8ea910c23c3c36084e309fa389c7bd82a10f96493a713ca551c4e27f2787ce310c7e3c3a430c0f910c13c3e787872113b233fc5b78a8302660acc0478f42a85b1a6c19091e10cc619943038cdd285650b4223864b286650d61b8800aa86716bc36c82f512ea) (q (ReplayFast.packedGroup 6 0x2bc2056c0cb09be0ec408b85691f7e31544308c510d7e1dc2055c0ab0d9e0b2c16b82d9016a0ed405681d90e4615042a1813f0e42296c2c9825f08ba0c144fe8b2505fa07a41cd845688bb15fc2b08cdf0b223fa2182c305138231b452a880f03d2023c22b84f91e1e1ab422e9232860b0c143fc8824860b1ecc697830484bf26ec6328a471e962c4c0f4808f0f6a3ea479f873d24ea465c12f8fa304463b0a2c9ccb119d2289c87988248a871c8438d888c8a832bec5e28ba3175a283c5ce81e9073604fc4db81331b7e3eaa17eca77165d02b605a80ad076a02ac16c82d7027e0ca406586570432509c125872113a2155421382fc815b02ac0568328876b02d405582d704964a5c92089b0816b02d40ec897487231c9c6628add1fbd07660558cd501961b3c16b87531d3502d605582d90d9e333c0658657015a15042c99233085647d438f8ea10e4e458c4c98cfd16da35444e28bd8815b1b3416c82d701960ed4367886116e64e642099125072243c44318e2f0bd902ae0ec854311fe00540568103065202ac05a88548157032c32b80aa936327646478a831072462c0478f40815700ac0148219015630fc74d48ff8a8633544ba80cb0cae26c42c94543822e07662a188ff143e4a5c09f8123009e076442ac8550e42351453f8d2f135607a47d54b1399364fd45974a1f91fe150c66a80cb0cae25d638f91f518563a843938fdf15ba4a4242ac9d9191e2a0c41c8855169123fe2a188ff12ea076632b81d9065123fe09f929702e223fc50f8b13136e1c8468e8d4513aa29fc697815303d23e724dbcafb136e2f145d68a0f173a04cc0f48b49811e3cfa589cbdb13b2348441c885502a63e7250fc13f02e223fc8b1871f0e4e351c9ec8cfd16da07a40998f9c91ff150c586832890ab35240f48a828a871bf42a188ff10aa048c0209317049608644d8942513a310d42d289d11366462c119916c936740cc80482211e0526c651791f50a82169c75184d5111f1c7c7508c2b111d21561b08ccf1626215247fc7070db22d9a42ac2c30b4a287c21a906c8a87150c74d47718db2047c1948a0301960ec426d870b0da221548638771038209222a1c65d0652150c98b8a2f043202ae2248593284a26cc4d880ab1691150e194813f019623fc94b857316e647e469c82071c8e150ca1289b3169210d468986050c7620b441a8fdb1ead150e8b18e530a8523fe47f9317049523fe19480cb053a08bc94b86fd0db215cc5b9916923f200b401a824923de112406a85ef193e50944d98b49086a344c7ab8605106e1d2495e863b13fa23fc5924c9f8e3e1c9c4a08c838aa233f2617c7871091033e067847a9237190448d4c198c46228a60bc087010602ec063935e935b19d44d649b1936232fa5e9c0d308891e063c08236979b1fcc77a821f1e110ad62d582b4943f4da460c9369143d17ce2f98d94909344644244bb997724b5a4a9c2d112a52ee65c48d9696c713644474b3f885e297a50fc2b3143d203e4078c9a961b195c0654a77904a2cfa52fcdc5272246c24d8ccb9198619fc4d849d1979a2bec5d68ba317ae46c46178824939b1fe43d98306936726cc59f86eb16c526ce37686ef19e126b68c784da8a8335bc2a0870110ae1fec93c92c5195125d633d928690ab070410d480f873631b22a1c941053a3dea17ecf6317ad02ae05589b3135902ae0558a77141e295452f8a3d0c0a150a055d0d7056602ac11982fd0ffe20944ba8b3f193e215217ec2fd0c6a096c7ab880e938b181426b8c16936727144dc89c1136e27344d989d1106610bc375885481572f3457d8bb9173a2f4c104842f011e40dc0558f6895e3023c1048f6a93971b643148ca293632c3465f48558c0a305a407c08f1905164e2c987270aa9164e6b7870110ae21543fd880f0f661c9c2c98ca1229e32f42178c628b2735bc6508593229e32622c9c4dd15e2164c0a989b12812272a650ccd1258a3282336c5b90cd93efe08b93f69f3f1cbc6a347fd8ffa209266fd2f519bd3d8e53f8d2f1aaa08cc7df4f0fa1ae13e2769c4af28053a8e9d4844522c2034c09585229c1b16bc7068fd29a272f344e68cf11a262d8c6418ea314ed26ae4d58c8a9803300439787311a492c3665c860516193006600872d18152d9e9d7838f27552be698b8af8969335546458b6b19f629fc4ea8d1d1d462f5a2a1c67f0a8523fe4d98b4916c62d9c047842f11fd3af626c8b5a9cff00bc73f81030a6d30a69848f8d018630a2241ceb5132e120c6244eb59d0a034c8e54ea9808e048a503c5ff140d30fe08485a7187d39c630180bc9c3f107c25c4e0d932e31225d0d24908e12c263718adc95e313dc5d049538aba13644a94345868a2bc45844af9a2422be49874dd9875a48d257cc0d1048e069a1a4c34706922be25adc39b1ce218520d5c8f3161e06ac19e4a27978a2d6c9a08ce886cf0cec0d383668aab15545134cc1894a17a241cccff02662dba2eec53f1072177261fcc3f22c24ea2624d2c7037d2dce08f8de896032dcc5808c4896e7422478883f921192c061ff83f11e252ba6574834b06922dca574cae9068e2c0265acfd10b163e7a62cc0d51da52ebe27490b096a70b545a94b578c0218e45c4861691bf237c6ec8cb4868b2efc603834516ad2dde06080c30d312bb65768bae960b473429d4aed960a) (ReplayFast.packedGroup 6 0x3a6c413851d0cf21d4c06586d90e3e16c45c9816f0e4e15841d688fa8ac3180c33c86d90b623784651891917b233144a98d1e82df274c0b790fa8a3b4c8c3a980cb104e32544b085610a39258626183ad110621dc2cb8bf88a3b1bfc75091630aba147248ccb31169615745b1416f8e2a328c0b781531a3523fe750855d111d23ee869887690cb19440be4827904e0be439d48278e3e209c4be4861859e3f92413c7270dfe2db494f8992858b0b1474647718b8e4aea3abcc55140e228a27cc39b09f11cee37f805f19a9039e073896108511b8638f872719051b7693b925f09711aae3698bae8d2f159c4324617876e50ca2eec5a921f9171601593ce83bf183c0ef45838a1a1b822bfc4e3270d156638390e5001602dc05992590ead1546383912d016d150e27393ca89230a4c24844f5808e4e1216cc6e51fb1017e02f85430dfe264c0b8c60321f1017e991897d0636017c08e82d90a85017e4be80cb06361c7c02f80770dfe156408b8573216613d47cb81710e4e3f7c4c988fb1a3e4f645b9842f005a11247fa865d0aa23efc67e455992fa150c18d82d886df199c1b7855885b31bfc3938d8b05b1053e0a784108ab309d4a02834089eb032c08f8aef16e600b417082411fc20dbc13a405f8dfe3a6c02f831b0a861c7c27a85591bbe458c99288570e4e40d430e861707261a9c62a8c830e01156602f831b12f913d67ef85591bbe1bfc27a857f10521ccc17486ab05b113d6524839b09ea18722bfc9810736402a2accab713d62ab41cd898109eb209c335855d073613d456e454380ee4c4a02fc05f2645097e0f589e680bf01dc37f825f0dae16bc02f875284bf01dc38f85590b06150c42b88211302097c1cd8fd68a87150c2bf458393fe28fc524855d161115fe38085618e4e362a02fc11d1c623fcc02f45598e4e351a2a6c1eb122d14b62ac8ea089ff030c34b90ca860b0b6c8ea833c858b011c2b042bf868e2f2a15ac0d522bd01de03b8cce834b1fcc5e68ee680ef0c14991837500ee0afc1d888770d964b8427286c1056a14fc2d790b30f32195c8d7877101560694090847523f2005c12587270e3e394c54042bf8afe0ad61ba807711fe0ec443b86cb25c21394360857321661e6432b877101560694090801704963dec36e41a59f7245540da816c82d3137c1d5920f02870eec1d58b4480ef0dd40a1816900ee19dc0c4827c80ef16dc03b87710dfe06ec48c8e750bba1bec1dd83ab022a42fc5018b4527461c2c8f4919d1bb905a60b48677216609f20b4c14300ee14fc3b880ab0dfe069448c8e7502d2137c33186070b8a21820b4c6fb0e120b6c4b18168834b01dc0558771028614fc0d2873b1c2631544d68121004617120d2c5af1f7206d40d281d9a4ee3a920a1c2b500ef1bfc74d81bb0a5a1dc40ec860702860afc970896100ee23fc33b827b010e181c97086f90daa26941d58583217e48549d191e91c2235f427f871482871bfc74d88ff0ee20764303852d0daa050c8f781df01561b543038143058a4b3c2a68c550ace10c49e0452d860a14b22e2d19d07760eac37c86070daa42fc9d191431bba4f0401a81de8a5b0764303852d0cee09f484e92e08b071c24120879e8a5b1bfc74d86d50ee20764303814311fe02ac296870b006a160c62a854d8dfe1c7c393897b22c62dc467e8bd9059e15322c1c7710c0e077c38588fb278114b62d7860709b6467436a8715194647a46ee41df85ba4d0a01ac6f9232a134c1258249006a45c40ef80d5120a4aac29690ca82871be416d835717323ee471584d31882050c955416985b60d5c3f78b991f720bf475c81690b8a160c2ca45c58b520b6c88f86fb12f2280c18c896d0b8a27da36ec9b10dba29e24bcc4df24ee25e24d8c70110ae1ea438f8a1124fa27aa4d6ce1309be159c4bcd133241e04824bac357053d23fe055888f8dfe25ec42a8ea0911b106420e85fc90ab37347318700887b10f445940f181e209f2407d34d0f591dc605587538dfe0c9a39dc7270ac6154461b46fd95da2bfc1e585268d7f0a4471145938df61b4429c83110015158663c930901820932055c71f015615848f38543015615848f392e10c0e333c18d825f0dfe3e1433b86d50e02215c3fd914f081a328c74d45919d720cf22b0c0ab199e032ca0b85610aff1c7c2a14561872602ac66780cb0636195c7c2870110ae1feca0b871f09f6097a2a1c55d04bd15060658cce88bb06ec66743b5819633521c8c6090c1645aa055c0ab199e0c1637f869a85fb36048c142b58e3e158c2ae8c3083b31bfc33140ab81561bfc05ac31b19a902ae38f80aa815b25e41b7833a815702b405582d515f21c2436a82b50dfe02ac0ec80cb0cae3e143938fdf1d422db405a9429111d097e3938cc483b31bfc19440ab815a0b5405586ff0652045c08f80cb14060ec432b84db0e2646bc37e93a306e23a4471940ad81561bfc02f8ccf0196195c4d686c526fe3a6a055ce31199d017e05580ad0e4e1c7c0ec8c8d04be1c7c17e8b3100be15743538adc85fb1b8c16cc71f1d4215741c8425f8e3e2b245ae93a7138e32cc37193eb0e02215c39d87fb02fa453c0a68b071a19076605580ad19aa032c7df865c815b3354393871f16da1c9c38f8c8d015602b405acb0d01964c5c10c92970e4e1c7c7508e9b1aa22a044eb856d0aba)))) (q (q (ReplayFast.packedGroup 6 0x237c58187e3213511be1b08aed08de297458e90192082088478d446f99ce33d46358c9918f6449a170c2f50e0a1c0c01b865b0cb20c848fc9317145e1b6417083638c2250aa170c939145e0b849b0820485c328bc36c84290bf20b8486a86d109e210a426184c1103613b2170d317145e184201bc0cb06521c1406580370e120d84005842b248247841b68353089610c42898aec849331343908c4e841f09bc16141199476503c5f940ed9d1a208c13b403781960ca438280cb06520464076811d23c2490417c82f50de21b6432a87db006e083c124829d0c9e2c2c17084cb1ee2244c9a98b4885c31b6437891e1023a1f6c585829d019643b42638f7108de0a741b38b4a8493083c08e865523c2120c08e86f10db21f6c8f080cb21da16cc1b1939f049212fc2378f7105c22bdc1258b4a84931b6437891e1023a1f6c2d98363273e09221b1c3631615083e32a811d23c2032c107829d0c8613fc5ba850106cf0a741b382a30ccd140657f836120d2405c1128f1889ff1b6437886d1023a1f6c8f090ed098e3dc451484ff08de4dd227fc5b30bfa06242cb8472898f062413a867a89072dd44a042e1805a183c0f1923715390926876867b0de2032c36c8c17262a1b4432984ff27f1083e06591e11282047474a403781da046406582c7262a0ca417a80370b3e083c87a40378db21bc436880cb16ba4c647b084ff006d03b60658b3101960ca438280cb0386032c194811905ea0be4920865516021b643788117023e1a2436893a327de03b43f484e30a0647845b38249283a0b8414e82430cf626cc26387cb25963d82124c6d9022e047c34486d109c6140c8f080cb26c220041f18b0b0ede03dc9728249169503b606581c30fd21404281811f23c2032c36c8483160e4f6c91584bf01da28a45d1941d053a48dc9fe4ba395fe0d847bf88010492394a580c0cb05f24c5c400821523c22d9c5804b9d8b4e3a448e14b6781962d8e40090f496bb03549a44b4988de2d2a4d9d1a516151bf6065861f9bca2f8a08cc0cb023247843848361001610ac1a986fd0895046606583290e0a0462163c0c701760b1a08cc11901960ca45a482f905ea0474063802707ce004c89180250432032405d82c7182e197c4a089b31c122dd426685b30c3d2d2608c80c5019602ec0df4b31817603140df4b2f871e3de2584c3670532199a580ce951281046608c865e838b4ab40e24af9853a391c13a40f182e603c403a459982ae38da08cc599023a046406589b306512bde0c091209367013c17a86d90e06382441f49a3a03241b41128f1a91574d8405c45998232013c06583290db21664381862127a1166636c850926521c5208cc0cb06521b6417a82f9248247842cc811d1c12044c08c83910e061c146ce84db0da24c1c16187130c3e494457b88ab13464cec1b08b0113de149c5818aed0796156c7c7902504ae41e24d1d2510996268c97d8e8501aa31640c08b489157494416185a511ee28a4455933b06c22bfc836901904ae3e22455ca2911ee494416185a523c2268c10c818101722c3c62c8aff049622ac4d9461f8b4a478458588f71452187c00f8b7506c22bfc84c461f91ee0b0c2d292c703022c3c1b08aff213241b41578bdc8b33032c19487050b32032c0e14599a4820be417a80cb06521b643818b2f162616647c68677270209ec14a88308b331b64589925101962cc498b930723c20b0c94b8b0915f2169c6518eb50c3e125c36884cd0b3203046568b49961e091c5a44af9945e442c57c917116970d845a4cb0126ea27ba584cb130b4a23dc5848a28962719d48684b09a62e4a5c9288b130b4e328c75a861f092e1b442668599018232b4587824716112cc62d78ffb0f32120a597c0cb05f2478417a86d9160e28bc98b83e716162cbc33b8b93058a328ca0e823f216643d49c04b2f81960ca48c482f905ea1c0c51480cb058623dc2d293170432478436c8b130b4e31244008cad048e26cc1b38aff11552c4e517910b15f245c41b08b0995fe22ac8304b078f32383257ed375145129965e6900e94770ae4a084a35946a12b42578a64946b28d451d4afb89321a62213c4271c3d2bc627e90c9085102be25280ae932349a489b48fd91fa264256ec2af22a52b3e9be8e9a959329dc5238876956f09040ef4ab58b4a10e253cc98b04f928fe1b98a3e94ef19dc30581f109b5291e36589a5218d28fe9ee93ba944f4efc2144a1f8e0e16ac9c74a11876221da507c56725c5281ea178c8a904f209c1e64a018d06350a4fed2b1273927de309865c93d745040bf49e783d607a44f0425f83d2097a4e9c6cf05ba0b7c93b8963024127465ed872117ad271e3908cba938b15a408d896293831b14708912d263a3d6a4ddd0c109f126de2bf811b1ea122be56788af156912c62588d3525d631724d8cd7d18f10e7695b839c935b021c0418278930303cc23d496d8226501a4b1d3b31471254e9ae915c923305bc66748fb91e614da413cc3d08210f6e332865d07b610a23a9c5611e391ca620e84210f79026607980988dc707ac56d416f8dfe3a6c0dd816e8ac300b4741451d8832108425c443f83fa017a156c43f0b5628020b7c16f199d08de156823682df209c38f87530db2032c28e867902de1b8c4da87290dc647d43f28b310b6237846518afd2602157490c416f8dfe) (q (ReplayFast.packedGroup 6 0x4954205829907d6194c1a9863706622e3204dc62b0e0e02ec226824f0136466c22090e50016105492a840b084610cc92b91df06f6122443e83eb0fce19a411b409b813602ec90e86770e1a18ac90986c5135e093c23881590602440c383912d23fe10ac92a840b082210b422591d107d610e424081cf093e47141a9833103260a020acc7070e1a18ac33b8471225a10ac05d921d02b2477c947841524aa102c2088353286210b422591d10662064c14641598e0e1c34315867708e244b4215809b0176487436289af089a440c33e86bd0d8a194c8ff86710d1a1c2492a8411085a112c1f581590d422e5c31b921686030c049478438851b2e3c1464159a8621edc216407981a601e401581a123c901e633b870d0c56484c36289af0176208c0ac921d06ee19c434680050e0e11340d081a3033e002c03c838708ca0e340e185eb02e610441a9843300aa50c421683b923a24b743c9438d833e1b1c35e81a30a7a0684005842b00f206d4882844b24aa102c2088353086650c421691d106621dac1e9415981a219dc87a827881770e4405d8159005a00ac00c83a9280e42ec2fd838d0e9905661c880a30cee1b540ac84bf21ce46f48f240bb817607d4a064159814619dc443839109a2035436a80bb16ba370c0ac898689a319dc36a888112b90e4605d815709a216e46c780a30daa0e449a98f71155e43748f692f721c2198493f802b0b321ca43a644d1a17a03dc26840bb817629c40fb862b21761ef424981bb0cda00ac1c6874d0e5238da336ca710c561b5433b88810cd929c61ba8fca81770e4404480bb019206ec268d0bd21760ebc26843918cee07d41c884db075e032ca0648e393d622ca407c2b3231a079c40747bb8cd650823a0c2d124420d2c3dd874111c5263641482cd131929966a787211aa506a622f81a90f861d446fd4a578daa136c38586d0944f2ddc03a48f78a6614ec275828a918b0b545844819a0a242041118f3485c30b844a045018a022e6a28dc54f0a351e1600b88188eef161c2ef42a78daa1972152c11b218d03ce0798a8d03d627a2079ca8d14e101ce462801900e61c24015802d01e6169415386470016106c82e841528620fc43c2843081e7006403982a5118a1c2407987070d8a1af400c802b005a10ac896905d0896194ca18841507e21ddc21842a5918a00640398707005600b494d859f24ea0854205841100f20d4c00580d101aa0a94922842b225a41748b385ed0872112ca18841506aa113402c848f24c2064c70b8368918b0064039870706ee00ac016875911ee4a6c10c92f90b3e49d410a864f08164bcc318843908224dcc068841b00fe1a849229167085a48141aa90e5118923de384802b005a0fac47b82a724de4b2c1a9840b22ce0d54198828b15ce0bfc1b648f78d8a1af4384843911ee194c1c380f3a322002a039c709007e01cc06180f322fe19823accc5f26e237945f080cb15460c7c58d8a19144e3132177c60303da0bbc3ac87a707264f242d04a3b8b6e4d52513d29f18ad286650c865518a6289c5518b1b18be22cc3d686331c0a315a2c2c4df0ad61bcc8e783ab0b0a4cda3c1c2cd04121e0c8c64a278196318250ccde5063e2f8250bc1f50155285618e803693ef0acc10492a72319277e1a5928c86670d2c19949b385b60bf418249a385660cbe0f3832e8bc72b742f14967a706408c20083f51dcd178e60582b31431002600485e30bf9208e0fb81f1005d1fce19186f506551f4e237907886530ca406583268e9703a47cc428d80fe0a3484b439f88aa0fbc3a587d324060de43cd839f0c6227da3f1c9df152e079c50c44bd843e3c12080c4bd020111de041808908ed1f1e82a890b210913fe27f8af519d51e3e29587648edf111c1f48ca708e11aae1b0800a8d331b54589468989863a9a307d1b1254a22ca2fcc3dd0dee4cda2cbd26b0ea21f0c3e3450fa1aa2eec86f82f70d5512de1f784b689ff2bd4613446388de4212230c46108c513c636c93fa88df41ec7e6850f1f8d0b86170846f09e2087c5e685131d8913c677385131d8511be3f982250446259a1b1c15716ee357c34c4271a3f20c8449c827105ea0c84900832105ea09c43828703006e196c32c836309920df21b1c6d9173a13b498b8a2f06c50df69c591c285c329942898fa726ee3b1a138c2e124820be417a87050e0600dc19091f90cb61964138837d0db206240ab85ef08de3dc486784f088df4fec513437d8cb2196c13885b302ea0624237837d081e206c278c36109fe250414e8f7b13de2e6c27844ff86c213fc2a38b030a031f8c7ea44ff86c204645768fc3028a3c121bec3ed0db213b49fd8409089a34642d2837d12820d8414e821b1ef609fc4f790951a2a417c78c90171f0e038c3c7437d8db213fc72991712192161c280829d0a8e0df2280c5a506c2237c58189a286fb0d8408c8aed20ce0df453244ff8b4a0d844f784f10a8e237c50a8ecd20d913c650b872514ad11be0d98189030216cc1f686d9182e3dc457c93fb0b4a13b420790cd165e09fc7ac846e89db10a42fe84a10bdd09c61f686d91c8e0a6c1618b5d1ee217bc9fd84291ad620c487685b304fe0a541388b2f1eee11be1b081811036145c0cc836108de13b429386bb1606180405e8ae927c913b678c908f207a423484c80671d6d11be23783610a8e) (ReplayFast.packedGroup 6 0x19c03c8303063e18c432f858506421b1c36584eb031a0dc41ba8a6910b62c6c31886f30cbe1b4c2878127228a005c1259374831b13ac18f81b1027501e61ba86310cbe02ec18f858501360c84758818d0cee13a4275882300f200ba0c6c6310de6197c557854d00ba0c7c36985cb0a6e06c433b813b021a1b44311818d04f9172e31886f30cbe06ec18f85cb09424cda2e5caaf034617922a6c6c716110c0e514831f0c62197c2c2830315990c1e42d8f34860701b432f855b160e38240dd84cb146a2a5a033cadd06420c7c03387030cb607f416c8aff060615344fd8a6f0412180412f9059060e1e9a2a6cadd0cb6019c19081fd063e0b6457f83030da6153489f4307859a1bb43d985e120b60c1c31e84d5025a172a2a6c60103d639642a6882913e61ccc9318a9d13da28b44f843038e060c7c36981e706060bc43d685f51b2e27dc6e5430383ce18c41819035153d0c0e0f386310dda08248c687830f5a1ebc2fa878d0cd6365c8d482290556018c002814512824c9c50442d9844e0b6459e87dd19cd0b664fb87211681089e4fa854d1499019e345831f00ce0c843798aff02bf105c9268109266d019e56e831f0da60dac381865b0d162bfc372815f00ce3dc486e8a1f0146192c916406780ce04be0f589171659019e0f5860100ce2c8c5ca88b71539019e1278209059a1bb40f586011196416494e878b0f6a20b43d6805300ce089c183830325ae18f42fa8285025e123c30a892923ad057e18f8b5906e225346a38c7d041225fc6a082d91c0a10bc4168d0b0f52057c93e8bc28dcb196c56e86e50a9a1c844a74b1b9e8a0cd24a7c1bb0e5a34a24a6c31f0da63dc486e8a1f0c96002a372c1bb063e2c72345c36b063e2b74127865b16361c843728b3d129e253467382cd041218040f588cb253a1e2c3da882d00ce089c18183070c760a140cb868b23ad2c6e18f8b1b16812c7639686a296372b742a68cea96270c7c1b8895c96130c7c35e864b28692c1e8f0843095ff1bcc57f4b019c7243a257fd1cf08124f9a57cc6f30da6473c26f916503021e844404add86422b721e9c32107a52bde57b83ff07f63cda57bd0a708023c9257ac1eb206928ce519903b07fe0fe4821401d85660072562ccf30e4233ba22bc39b08ae13e21e9c3d315892b9e4568ce695bb06ec5714ad79da23cec28c8f2c959301cc8f24ac383ce2932227d081089e41ca551cf47028a114254fcb591b2e2d8254bd1e11e6925be173865b169a2a5c4b74a9d85da1ac45ad4a9795c605bc5aa865903d641945a7476b9b2a2b6a1f7c6f30db20bd418e87db0ed618fc32f418387de060c9b04a8f804a004c0fd467d876e19f49864a8d8b5e4fcc9f847bb83d60bc430c87bb0f5d298e986807694af00e47fd4a238ab63a7225ec941034a0fe477884bd1dc5261e986865e9303194c33d892d1113085444492d48ef749449634261809e44cc0908261221900262ba85af0d8e1c1c5c08009233a42cc916476b89be28523b1c5b300b90fbe0ce876a846f0fbc11b46df9c6a2be236dc3b1159112a636f84a889370e1c24d92f70ec505a61d88168819f484c06745db89d21b6a17ec30b05f90bde17b8c5082cb0144793415f82be1dec2ed8165075239524b9c56f0bae25cc92d495d8e0e01cc905484f8e5a21f2418c6791f963aa413e435d86ba4fb207ccb5d255a03e4418884f21ed1fde5ae87f6807f00fc03a919d1301230e15981e71f9e2b0a457c65b188522560f58db4910f07ac15c822d185a1e2a43ecbbf0e422ef2417c3970fcf07ac70c94148fbb4e34a0a47a189c216a428a84670bb91e4e2ba92f08f23308c5c38a2313462a7a3b5c1832801071e1d781c68eab15cc2bb8e9a8ea746848be474d952201da394c5b125cd1afe96b8b8911291aa61d885af0ae619f6026821c8cdb1b4485f92268bf733b4666842f18d1164641284fb072a37aa2a4d36d247e023c637433f85b61642171c33b067e0b8c941454580720172268c7091b2512a637286eb19fd122636a933889071f8c240c72508f7474c53981e715ad11c62bf8ca488bf023c00e817d0ca21e82220c4ad0d510f4e3908ac08773082454743a9847e0d6419f439d908214ca1c8c72f16d90e365b68b650cfe2da21bec2d506f903c603480f085331814343829886d31024653404b80961e42199c1e913c9027632c809c86633b547f382231fd50c065a88a6302aa34aa14cc23305a20cca146cd5519164edc68e41cd839a1f82140c587259109ee24a928484cf151445742638cb220ba130c62121a908de3ee803b08aa0e7210ec1250242042425c4195a1b21d4a0acc06d0eb1024e22a809282ab0acc0f4820921de365a07fc70520f102763828482813729dc32d914c80f3027413e40398e1a1c1c38480bb089a19dc1278079125a00e40f882610c56099c14f926f118611ec8f5842b225a12a4220844b23fe105492a841106d210e4247803b043a055201cc70900f224b405d87070d921b1435e86c7089a19dc1278a57075e0ea42a49255079a0fac02b809b04fa0da4708803908be39ac3aa842d0872065435f409b8e1224b41f58263043e104203cc6c5135e1c1c05d867700f209ec5d8826d25b602da03cc70d0e0e1b1435e80bb0cee18ac9098079013609e4461847b01fe44b424980f9088210e420d80d72656))) (q (ReplayFast.packedGroup 6 0x2432d832102c6019c3ad41638012019c1908163049704940208952844f2a2455f89e5236e2af20b1c18702c619e41ba827c82c70dd418f80d924820c7c190800901b2089c03381870f0a058c9ba83ad0f3245741b88e910d9e0cf41254227949e089c4f241878012019c190818702c6011c4a9428f864204920c3c067213a05cc06c800900ce0c848998c2881b300240b187e521660c7c00486f302c6137c03393e7081220140c3870d0e261f943cc832122660f6422187850432103c20b865b24da1b4c1b8837524ba250413e88150be20364551828f05ca278c0f48aa885cb07ac0f38a36851f0cc41728ec31dd23bac76e828f1dc50b960a28fa304463e9a0c3c8f3030e2052115cbcf0e422f2a0dbc3b915b1058e19080670249057e47993470a75052e21d81db265d04ee1ba894080f3139c255400980121bcc0338321063e01e49f3812480f344cc1f291db01a6049415b9242801337ac036807900ce0c8418f800923c244cc1f38785043204ec1048a89166a157c981876706ea1ea434a894082771e140928deb0da628cc77c83eb0e06233c2af82611dba2b8c98691c0801300246f5806d063e01e41908a8904120dc4033813b13ca2b04159822b0f1217848d88ada82770c8409285af063e197c02e867d12b900260338321024a37ac0368079063e04ec004830313e900262d7806706420c7c59d814b05e21eb42fa8d95166e19f4004414b8b5e0c7c0f281eb166e4c34004c00900b904ee18f85af1bd601b403c8209059a22cc1b8929d0f5a07940f5878d0c6608ac155813b02961b1c38586c512ba002c25c827d152211a20a5c05d19ca46c4673413b859a37ac0368209253a079c529860f14a101e66f58321063e2afc59c88b300da1ebc3a28079260633642d791e11bd60c8418f8b39027601b403c8321157e019c18f8b3918d220bc67182cd00da44cc0a5804f0242057c33b805d250e17ec224842282bf31a455f89bf252e293c4b281e7011e3aaa0a5c06d12962afc10e84b9002e291c1838cee82770c84033831f167237ac03680790b6a478409d821d009a261a09dc5b506422afc1c983b719c649b40f58e1d079a4e3c5274079957e22cc3d787451bd6325c2ad814a80cf01e456e806706e20c7c37988b10cb2058c8f0815f0caa0c844a68b1b06ea06c40db81bb14d204ec014801509d626dc12583c305ca39e42928b0b20950b96323864f0c8209a209dc6f311621964369813b15f2049c00b82e5060238dc8f2804f013e11cc31f84e725910c0606a83e1255e129410a8968831b1c8423d4163863e06c415b891b063e0dc458d865912ba06ec0db81b106ea1bcc32a83210da606348b285390da222040b183e10c8e193c7ba867b01ae09a4682823d05c906360dd81b109ce06343238b04831b196427384eb063e0dc458d81bb036e06c41ba86f30caa28ec190818d04d2193c29d85e501aa45cc10a42a99dde3bac3508ee084d30aa4329418d8cb213a40c681bb09960c7c1b8895d10b60dd432a8a3b077a0a740c587c10cf609a4135894114462a8c5bc8c1e831b139c8f18fc10a750436145810d1b61057e0dd86550cb20c840af86d3060216e43ac806d031a157c6928da11a610c063ac806d144606368f08b070b963dc40fe8a6f03ce3bb20afc6590eb2195451d818d0cb2132c32a8a3b0eb2157c0af8caf18c6461c259415f8eb2157c1de855302be31f20c6cd251d3a288c0afc1eb1ba9019e033807915ba0c7c0af818d0cbe1614180875916c232dc640855b23550c060338079031a0c7c32f858502be06ec396865f18e622bc26584af00da288c54b418d82be2b7418f865b15fe063418093948d171cb40c64301863e2bfc0f5830116562c841cd863d88ae1ac444a4301863e2bfc4e382cd112a0e6c3908c84831b2d8469e8cb703d6263461d415f95ba1bcc190831f031a196c57f815f06022d8469e929f1a95063632f818d0d8e3822180c6f306420c7c369865b03760c043968d22860307ac180863d1ee10c063968b4f253e0c0231ec6c70e0e0f3432581fd014648b22e5d1e1160e3dc40fe825f1dd915361908ae28967195432c844d072e28ec26583bd214901e603c80670cb22b12183c8c3149d01e66f58321063e01e48f081bb060e19e433a81fd00da12cc2af8eed0a1f143c1998abc8a1f07ac56144b395c62cd466d929f19ad0c1e36993530b724784190888121b61f0458385df16ea10cc94984b9158e13fc1c9855f03d64c6c43e40798376019c190831f00f219548f084cb1bd60c8418f806d060e2b8c66b8c67072e1f9c59a43078abe3cd425984ad18d501e62658deb157e33bc59c8c690cbe336403682cd095e157c4618f35149e19dc07840678c62019c03c8deb0cbe01b4183806700f237ac318831f0da602ec33b8b13108603c45ef8b750136132c10c8f351df208242208b34860f06ec28786c700ce18c432f8e0900f237ac18f8add00da132c2a68a4b146a157c183454d83ce153410489492319153659e872d1669143e03380791bd60c7c56e806d060627d41668209253a07ac526850f1c124a4c583855b1481143e0dd8a531bd628c42578a4b0996157c54b430383ce0bc43d6878d045208b410482b3167901e6033863106420c7c379865f0b0a01e474493370362476c15b8536831b38243838b0880f3) (q (ReplayFast.packedGroup 6 0xdc41ba895d0f8204fc32a83c7272605640c7ce9305c1056610d81db067a03549d5818e827f01d42d7831f0042019c1b8895d0f8204fc0dd80090a1a0c8436e86c10d96138c27087d50cf606f41ba865f198217a432980d5053a222209fc0750b5e019c010877a814b086c170407583760a3a039c7ed0679019e19080670b5e16cc09240678cb606ec1ba831f001214349208659064247e489987850eb608641708263183a17f201fc21b01aa4892010c03f00ce04fc19091f9014a0494986831f00121434920802112c201d41ba8159150e276c2a7807282b304cc6ed81591f4d02960dd806680eb27e46ed8aa113c101ce01f831f06ea46244a0829d26e9019e190802115c500fe190802115c6287c33c80090a1a0c7c2d88e7b2482019a010c0090a1a0c7c01085b1248200fc50f938f00cf019c15884c305b2026403987d480cf002428685fd258e17a41b8849d001500fe010832105ca00fc4b08124807f0b94010813f063e002428692410642029401f80d5018601d41ba82e10f0a085201fc0a5007e008409f831f001214342d8924106421b4c17692d105b21c541ba82c108d60b84103829d05960bc43d6878d04522bf4480806685db02941728021063e002428685b124820c8436985fd037a478416c85f1031e04943cc87930f41029617280210b620024286844705da17f425087d5037a2ed405242ed80121434172832122661f2a172c1bb004100fe18f80090a1a490401086750b62196c01f80090a1a19543b782e4827f16c4004850d06420c7c0fe89650caa196c33a813f0ede01a4172c69905b310c41b6851308350aa620793bc830f0a747238276813310cc218851106d9019e7768967204a11ac1f9901e80430c8401081250da6061c004935300ce29c4172809905b20c7c32c82a90a961a8a04cc321004204942dc91f900ce1b4c9a9800901320bb49c782e485db0c840c3800102490b960f381eb14c227744b58a4285b30084190812500ce061c2dc80090a1a0c7c9208b7523c210c49c7800105974784165406780121434033865b16e9061e0928bbb12ca02ec71c4021864200843c281870c2e01349864187864200843c280090a1a0c7c920818723c215fc93682268597079c4fc8ddb1451089e004850d063e0dd40e09125042a0f8c170413b888e1f2c23940218b6a0c7c004850d248200840c391e1044e1bbc166813b0a9e0924099854b06da31149c782ef145104ee113831f001214349208021030e478409d8ddb064207f412489e70001089e010818723c20024190831f044e04ec0fe89f90001089e2a7854b162d061e2da800906420c7c32d865922ba1b1c9c781fd030e47e411380010552152c4b742a9a0b21eb43d385f50f66092c1548d950a9634aa154c54b1a45092e16686ef2669089e0f381eb13f229bc536860f14d5000618f817506e20dd40c48181202e25048098f651fda0a740009006830f196c19085b522ba1b1c9c781fd0d9e1b04004850d063e490432c824b0f0a0864004850d0da60dd489285ef05c104ee9ed86c70862375c8f040d9a0063a7204cc70b0862010402280992205019e704865b160d008670486c72525002603380090cb2036401091e1027505663ac82b313c104ee18f86f11162195432c83210da604949f3926d0a9a19040928e1302c5008606c80090cb2019c09d91e10de2195432c8249063e22c419086d30042246c14784df0a7214dc936815900da058c02780471c263e947e084cb08a231f46388ed3121d058e3c283e109be0484011810721aa374c24d85510b8647920acc70721aa1652010c321024a1954190912b0b5e008209dc067001203640ac86f102760c84369831f0cb2195409281eb23c24f9c93688cb0c8e193c32083cd0f163b7486a822d02420aac0b18e1309960aa20acc13b063e1bc432a865906421b4c14791e10eb207ac45888cb0ece1e2c114822d02c62ffc0ac8397260631da0b1c4df0b6a4f9c93692770c82492c9334159a3c206b4386926d04c23b9209dc65902b2001418f86f10cb20c8436981eb116204949f384df07c219043b290d5059604841768e130f5a17d434f8c5a81b30f4c00486591bd619540338321063e1b4c899812523c20364284910d00da04ec4de8b3719ce0b344618a4d143e4e3c9738ccb24aa054c5d4413b863e0024378865507a603641c983210cb237ac03381250a1244cc886804f024201b408393b524da478492086d303d6232c70e83cd1d861e2c9c790d5223a0dc41ba822913ea190c17f84bc81b3019c004865524da19648f08321226637ac09d806d01b104ee00483d30caa07ac673872119d503667768ee507e20fec77387cb1dd50026190806705ca1d6c18f80d900122ce41908abf05ca338c94f8cec80130b9406c831f001204ec9968b36827747e4004831f01b20b941ba82d9030e0c7c19080670f0a086410483eb0012049406c82e50da609f43898703263e4354090927709aa22b4573860f19c9002618f832100ce1e1410c80d9030e058c172924115122a9c55e820915820c0409d80091d5a2b6c33f8a5f08a61afa004c0d90642061c18f82e500ce4904004878504322a241048227114e04940209271218e09f438984268277018c112813b028a0dd47da4301860238fa113cabd0666089c180c9371ffd0b9632d800882c7) (ReplayFast.packedGroup 6 0x3664600412787261cc43968c010c322a6a00ac0150241037e284809c81bb005c4d8409d8ad6015437d84df100a473c7d287990e261c3418e88a30f0a353489982c501ba4c7c321809d1235037637d84890cb64f14883809d8a520cfa04ccc551d35024e174891c80ab0b6c16e8055012619e4050804d1d19024e02a8e1305b60b7404984df24ee1c4c2db85890589015616f82dd05a61b249ed8099005e01542b38c550b5e274c899814326aa2b2a02ac2dd01321b249ed8055013a19dc0e189c51476335204ec0550d92210c0e1405585a60c7c02a82dd05be026409089c50cc9015604c86c927b60b7c16d86cd0cee42440a184db0e960dd40e0805481331b240628099013a19dc84892111359027604c8e97063e0b7416980dd013a199206ec7130402507a04ec5691b36032406284df1c9617942048dc681331b2416f82d30b5e01749bc82df05a61b2437d84df0dae065460b40938ad63a6a011ce97005d005609b86fb002a008c20491128047107400ac093002a141c17c8124802b024c2e286fb0056008c00a80291cfe04dc88984a12566027417c8125013225d471c89650c5a0edc51f409d89d60b7c01586fb23ca12248ab40998126171417c8e390caa0caa049c1370056005401180290df6448c04992950ea23b7c08b91131cfe128404c87090e1615448f292f7053e4e846ee40998dae04dc37d9113022e16d44bc84eb05be4472049c6d5002a448c09b802b0df6023409282890a12444c4bc8fbb02c5023618e83b480cf088480e40558b9a09e2024c6f71161010e52d858319fd00ce1cf8094804307440244001800e0c84092818900860c8400380330caa2c0432c80090a1a019c5ba8125160e478401084cb077a1bc418f86d3053a05643218b0b21aa0924000812713ce005c13a82bd0429010e190800700661954580865923c20024286806706ea0272019c033046a03bc019c00700ce00840048321063e00cc32d8ae300863a7441287f90f66015458b824b188501562868e89077e089a021c3210012019c0038ae301b20c7c004802100ce001c019865b099614345ba80431632469c5b040438042001c004831f0e5a1d645968b230882100a019c3210066019c5714033801201540468033064200240338007063e00840218055011a1cb4097408d863e0c84004802100ce001c0ae804280ab0c7c19080090042019c003868b00872b8c74e84d70086348c63981eb08ad010e3758033169a2094166813304122732019ce6d1ef9001e021808d080a002428684e3023644141ba8033063e490401080670d8e001c049865f00aa0b8460e89410f322f242a690b309aa152c55186a318e622b4638405582b22dfc10d40078cb2008403384cb011a1e64004850d06e2010c0d885df02360c7c58d8a3921660604882837501261014363884309c600cc224867b1eb2093c13a829d047a01548168e5515ee11f4003409380ce023402184050d8e424400f865b0012143401091e109c6089c1908a190f2228a415984cb0f32112418f924106ea42cc551844e811b010c18f80090a1a4904022808d0caa189c1b482d91085023618f808d008a1c0c004850d24820c8436980930cb20ecc20483a30296086416c833503ba4ed43364093863e0234010818f053a00cc02187c324ea25742638842811b0114019831f001214349208021011a195432c837505c202461bf910c811b0114019831f00121434920836906ea0b82019c0430b6e00cc046862b0971023601980430d8e18a4421403383ca010c2db83210da607f42b090d90132101436382a52512210c13981d304de4a3c010879908923ddc12780670012143401984cb00aa177c04683e308fa001c57b81f312161482046cb0b000e213423f848721690156010806709960c7c004850d248214d42a78ddb1032110435140338042010c3cc84491eee101426a824f00ce00242868321063e0fb432c80330792098c60e820508fa001c47285c1158e13fc37588ad011a2d5a003c043063e0024286924109e6015404880071e6e414c1119082800f05d406f809506e2060404987470332001c1bd873720fe0a0c82740919eda3afc1118f8080ab3c94824822320e900ce1278067004210a432c8f7700861e6418f80090a1a49040ba832106e2060411c93bf0a02066423e80550f8e00cc7a685131f2101562e08ac720ca13fa019c05508c6037414292a12462024401d80331e49026619090d90ac20c7c004850d2482008402882010782075c381804508120b64008408d8d060e32021c32103b202640b980690086023432d909f008a087204cc1d9027e0024286831f0da61c0c11486232482443c04c90d484530c843ad81d8844f19541f38fdc83b347e4190878522660024286831f2482019c1ba81c1224a089c10a8659040a0b820c7ce470b3e195432c87c282b31b4c327803e827f019c004850d027e16a42ef413f80121434033813f09c2177a09fc32100ea008425c85dd0012143403385de80eb0ce40ec4067837601d419080670f2606d49874067837601d42d7806723c20024286831f2482008419086d3027e17f404c8bab0e2a0dc41ba81590dba1b0436586cf273e0cf432f84cd01aa12644c04159a3c21434920865507d2133406a821b031d04fe0dd80750b5e019c8f080090a1a0c7c92080210642))))) (q (q (q (ReplayFast.packedGroup 6 0x8560378490840301bc3db400f80de003a0f9c06f240d077603791d683b32e4443e41d7a6d60acc15c8a208383384c00a41b18d8a49fc7d0800a819b033410b41af856a002a0ccc39b03d618f20c3ce35030d063e0f389c882fb2e0c60d417b981a4f845f841778e4a2db200ec1e7003905a6391813e82c71c8409f415d8e4a02a20acc5750001051e2b580010645037606e80008287400c5a140d99652036464840a98152256a09fc13f081a348209fc95b02731c14000412f8e0a3c32054c40d06423482049c19f05410206430809280ff505c08e807f1b362bbc7aa889110f2257c49588fd11e901fe1d8811d282e047c08b807f1406135427084e309be13f486f93df0cae2ec42d2843514ca45bc04091c90a920acc68b8f8281030a343908c8f1a424edc6ac407f876221dc74d406f80de1c7c39389a080fb079c1a8406f80fa01bc44589a080fb1c94037890900de222a03dc6f5136501be03781bb00de0204097814700fe00042bc80cb0ade14fc03d8143015204fa03dc07d00f6219c09c8884828f19c434640a98da602a4651807d00f6282c2c8887310061acc0be41438b624e3a09fc07d00f621b449081398ffa05f2097c06f010200042ba8579019601f403d812f114101fe0008579019615d403e807b00fe22840dd812f90de0c7c48688cc80ff00042bc80cb116a000429f856f0af2032c097807b00fe1e7409c88030e6622cc0dd831f10d104e6000853f141615e42b786d30b22209449f894710e2248433a8880825f05ec3bc87ab0ed2397441288a48103269c390899880df04bc0378139064204fc0a18e4f0152020403e8147218628344aa80010ad624f20a3c0010da601f4040807b1022204c40b87430c5e1acc39a8179124e051c4c4815d02c605642b5886f11ce24449a9891f095a116a0b1c08109ba16f43a9851b063e23220aec001010215dc2b8892f063e058a0a3c15d0cb2051a0b1c7531199051e0008911028e15ac6f5415d80021b4c040807b07da051c0ac856b10de239c9a9891f095a11641cb86551269056649788e925be21c20a3c001010214343a9857d063e230496f88688287000429f8a0a827f000429f86d300f622a40a1893f0ad615c44988915015204fc476831f11a6051c4718923218a21ca0a3c08100f605a20a1c8a9063e051c469406f825e25c44ab8977000214fc18f88d700de250c2b58a0b1d3901be000853f00fa01ba097c12f02860c8418f80010a7e1b4c03e807b02b202a47fc88810b5605740b18571031e05dc3bc87ab0ed213ec27b86b105d6226c1ca889c831f020403d886b10da05a625687ea82c7058c43d88710ee621a20b1c07d00f605dc3bc87691716229447188d082bb01f403d8ae311ae243443a415986423a74054928682870c84492884f124a1b4c054888115c601f403d89270f7e19440be872110f504fe53d892682731c8c4d3412f934e1c8c4b841278e423042090c2d506cd037e38094130d4e236206ec57915c5027638486aa80ab137c2fc4039a55209f2009c02f1bda4a62003c4df00aa001c01c8013013a1f942b480dd0746037c383844900161c1c37d8121080e14e425081af05f249b42f281bb0655048637d8137024d037e04e80550072004c06e85690df6137c36b8c2f00e204dc06f811d0329037e00986d700aa00e404e80dd0df6137c2b48c2f0efa01c206ec5690df6137c36b8c551c961e64386804d2232037442483d7073a176c9d290e30efe10a206ec56909be1b5c0388abb176604dc09c911b0bc9004e009800719a9004e0098039000e1972009c09d0ad21f9426f8071157604dc00987072332037a009c09d0ad2137c038813706361f9402a86fb0dae30cc00989c51f2a165473392771f721c4c06e4013813a15a426f8071027204dc55d831b002603246cd91f30241049e38380df0702444206ec0dd0589037e880800a813b00e40038664807300e404e80df0cee507c09781370286049a097c0550072228c04e8fbb025e141402e412f813a037c33b8127800e237206fc0550072306204ec4df0df60ec42b4887715664d4404e877d22ca068c2d6409d87624d4455994170fca015401c88a30c16137c2448677000e1bec9e282c5067e0d5c195403980721c348d780070cc500e604e85670e1a46bc36289a500721c1c38480070df6137c28686312246037c0448449070e46642f6802d152614f406a80c3093e09341898529138209a206fc70905f6002c2118311061e128c1b683eb08220a0c976923914ee0d5414f820b039e102a04ec70d0d8a00e4383805509be1b5c25c91430016164c2a890b32375001e02a84df0dae15ac04e8007076e0eac1d880df0d8a1c1c32a91430016164c188875c81bf001c33b809d0ad6015426f88a309121894a0f8168800f037c2b584df24ee027402a86fb063a005400386c50e0e049c1d380a322224822093c6fb09be1b5c0d691430812164a003c0df013a15ac26f927700aa0c7400a81150726001c37d86d70f0e455c60b8f951ea235f48fe910d081214e4294833b024e1a5c45185ff1306297409787ad24fa18645d28bc6825f17d431a8757174a31fc6868d47230234fa093c05509be1b5c37d809d0ad6037c93b831d002a1e1c0039157182e3d446be91fd221a102429c85290676228c2ff8393024e2b8c43e927d0f5a) (ReplayFast.packedGroup 6 0x1c4054805f019e032c131806d17de0e642ad923a819f01c432f86f101960234382803704de070c010c08d006e1c140108c5480e300cc0548aa50cb601c204ac09501521c8c68340978e4a2fea04ac721015101c6065806f81520574477405f8e4a2fda028c003011a130c33c84770df20b4c2b98a8d0c1a45741d682110d8e040411d40338e3e04fa018c07f011900861f78a14800747e4001400d87f6098a001c0030542003401080db1ad10086112937a801b0a346b980971be9000e36a86d30cba00c400186d50da61b64327800d03fa00846c28d690c923644350891d04be079c53740218c9e01440068031000600cc01040518daa1b4c71040338c92098c36a86d903fa107406780330d42017a019c6b50da61b6435c82251c1600cc29c8313064d00ce36986d70aa9008636986d50db2193c00681fd006218c400186490cca00841f680e11d0d008631886d50da619941f6805f044a37fc6fe879b0fbe480c2e487f50d1e1c8c25d400d849e00c43188003051a1b54369870f0d7200346c286490cca3644350802100a210746b482771b120a0c14e8d45062601c437040219b0a1a841438d7f01ca35ec3cd87df0f4a172415d87250d1d003601880030daa1b4c36c8053001a3a1c32486651d1e0fb41128dff00a200848e381d11cde369c72f8dc908aa065c100400d8c92093c018863100061b5436986d90cca0fb401980e1001a3a043cd87d9246202541128db30042383a006c28d00064afc0188631044a093c36986d9064e0c3c189800d051e36e2006c2870daa1b640068df91cb600840988da2801b1a841438053032e0854100822700de003473e844d06ee458473940e1851a4afc36986d91d3e39dc143806f064e0c3c1898e65032e373a019c28d0e1e014413e82770eda00cc067c2251c0d00ce019805f844a383a019c29d050e0894701800d27120c4c6fc81971b7100c63188003051a1c3c7268d730c9e19240718e451cae0fdc01880331b3e017c13b829d27120c4c71e8dc10526065c037800d019e390202fc28d000618c46b9864f1c8a192472b8e4d0066367c0188df520fa1b5436986d919aa03cc02f847b089a03840858e410eda392499884d30fb238a490d81cc8217014c071828d0da61b643cd92030fea0c9c25b830f06261a1471e8dc1032e07ca070c6d90daa1c9c5694033851a39340188df50daa1b4c38786d9011609f40884031851a1b5436986d900a24ad401081fd1c8200c46cf824f0065033e3b68e4880a3014495a4003a582108400192c109824ae2001c2a100060a9c705400381c20a841468003019e089404b40cf851a036c6fa409784423852001c2a12582000c070809701ee2eda04bc2a308320a343878277012e1c4436a86d30e1e1b640d0898b01e6033c66a40e1854235a41468d7326f64b041508d6900060a3436a86d30e1e1b6407084c327120c3c13b8325087e03ca070c0030da61b5432e92c1054235a46c486b904ce0c5c038400380061b5436984210cc9000e15080031ad2025c70540db844637ba04bc28d1bea1b4c36c82231bde051419383131b71000e96083ed01c20a24318828d0d6a1ae415380971ae635dc6bf841900b235ec1bc821f1ada19246c8848f07a2480c0018d8d0a66066c38e82670bd616fa001c28d1ae61ae424b80db000635742fb81a31316099c10985f881b7125c38886d70e1e1b640cb81931ac2359407b90e50bee042c2cd84cf228a11e204bc0e1051a025c1128e44812f4b0420c828925820a3404b82251c81025e1f68631051a1b641128e3d044238543248e5701b60a4c146806f032e3704081809681b713d406d42a7851a36241128e5081c31b54369840f0cc9036e14680e101b6367a0e8c28d0daa1c3c36c81d106260a749d081fc85431b5436c86d71601044608880f2851f013495a42678daa1b4c36b86d904ce349c0f584ef19d1033e067805e851b0dd496942898da60a9a141c6d30db207ac48e427384e61a1c33f8d4684f334ec5158d3c84e728046a0426f8d8e192c04e42638eb2412c5b8861f063e2dc430f80010ade37ac2ba86fd0eb21c846188a59163d01a6034866281031c0442b87a90e4e1bfc040424d893202e2040c08112f909260f48d488453068463a41f78f0237da0f8ca991509044638f847a80d308a437c8069049e08e4667406984521c2436a86070df20b6c368806903e21fbc0888a4680d301a40f8c6f9045208e4395406984521c240348699264504460f88ab680d3195c67c86f90c0e07dc11486d505b601dc0f887090cae20fc33b86d10dfe333c7dc858100d204445028b0b049249449418de0849315ec7ee42298492037c42b87a90452092e34a8076845308a432b82490dfe092c12688f903ce09a4512424d849208a4125824d04c61c9c0f38a4504d316c42a242638dfe09341148ca8849b2154124424b8492037c465885684530924303874d01be215c3d481e524c608a211cc2db06ae08e2124c97d0cae023211cd185060907de0fb89af00ed08d61b2866081bf333c37f8e9b0e4e08e411a91630e4e1c7c18d897d04921c0406f8dcd26263314507807712ca06ec88742498e4e1bfc2ae8563198a2dc4a0c87e5087d08d6393831b046a08e66d486e10e0108d637f800711fd037e0f680de84531c9c5f6406f80de425a113c06f2409)) (q (ReplayFast.packedGroup 6 0x1c7c37f872722c6264c0708bd900ee25ec447818f0a7e1b841568c9c80ef150405080a2805700741348018803b00ac00c807713961bfc4bd801d01be215c3d4824b0031007606c801d1fbd036600c8077139600aa00ec02b0b4e0064383805d00ee079438f917712fa117406c86e123ea1c0442b873d0f5241644da89ff003a2db206cc54301b100ae00c86ff0056285c193801900ee00ac0f2801901be215c3d48a170dfe02ae178897a8057117438f801900ee079437f802b01be215c3938fdf22c6264c66a873d13ae023c12e822f04662e645ec402b8e3e00cc00c80771fde1bfc8b187271fbe264c4eb8b6d085e023c0558d0f1c6a08247b485ed08920354069802b22ee270c0b682f31ea60d049ec40ab8032195c06c40a38cea0ebc85c92fc80330064989403980720702050c1f901550066050891901be215c41080190e7607946ca84c48143246418d891901be215c41080190e7607943d481d88033006448c80df10ae1ea40b7932324fa1c9c38f806f17b1020e30d8032803324640b7861312fa15040418019005a256200cc019005600b40238679063620c4517896d014603e47464083923225f40418541008e0b4c0b780df10ae20d43fd88210cf2184c37f8c950c0637446ca839303ca19cc98b82851d1a0284017810902060c14716803301da08bc496829f1af24aac00588df04de1b848a740ed85a6040c33c8e8d063603b2182c2d3020619e43018673008e4c5c746831b0c2610ac4ce822f01db09b4076881d052e4aac32e42858dfe24644be831b060a05ba041c541008e05bc33c80830112202491689131b5d09f686c8c1682df05bc8b142778a1600ca0b7cccf02de037c42b88210e3e1c9c44f8d5683bb38bc01941d991761daa0d0c2fb15d22e7a05dc1a1112629e2032c39504c500e601c870b06ea09f40b980390e160dd413b929b029d00e6947870706d602ec1b88353001644b41ba806504c600e42328469286100e61ba870b00722562032c42b08960164383824f08220a1492281d9232617b48cc842d08fa127c03281dd0d4210e20ecc7070e12011c6e18e8b21d102ee0f280bb03ea0764a1a83ed0e0e1c2421585ed0892127c22580d50cae0ddc21c87c91ae2196c193840b07d60bec3b041d98e1206ec265842d15c60764931873310ba0dc44ae831f01be12c218ac8250a8e3fda187c679060f16c4085430580de3012181c7090cf22b3a180c50325290bbe321864d00a101b6036826280031fdc000866483e307b417841b783e21cbc0db42ed9dae162c78f42e9961610a4131413382664432172cbf30e422fd2001c00310b10b7e00193ac85bb000c89d410d8006043201fc003007d0b66001849a84c3000c13042cb80061e3a160c003273d0af600184608577000c2cb42a9800613b2153c003195506560018194806b000c01a42a38006164a150c00327f50a4e00185da851f000c1c7428d80064472144c00321fd0a1e001942a8507000c6d8426f800644e2133c00322e108ee00192e6844f000c98c421580061f6a109c0030a5d0806001890483e7000c98841d18006455a0e6c0030629043e001810e8383000c7b8419b8006489a0cbc00321a9064e0018bde82d3000c2f74163800630ca0aec00312890526001915a8287000c420413f80060e2a099c0030f0d04c600187648217000c38a405180061b42023c0470aee00040288a13127101460238051023a15dc000934b0b6a1f942ef899709863122028c0470aee000402883228203000449c40f38dde4cca023ce9b008e19e44b040478b6a1a2402383ad10ee1b1c2b980f326fa254a079cd751d350396001935280a301440728051063e130c74d40e5898624e2028c3ad0b6a1f9407286791bb205cc0288ba10aee295c32e405181ca19e46ec81730b6a0eb411d80f30202014408585772545042e89684288203039433c8dd901420eb42da87bd0eaa0872079c0e50e0e4f6a072c0f326960392079c0e5075a375c27180f3008205cc8818f5f08e503ce2bb83ad0fca10a432c9189055103964b08e9a81c3000c6f040dd802e006430840db80061bec61086d081b3020437f82630a5a020406c87271b161c0442b8e61201503662a0897c810303642a08d332646000c2d781e50c5218ac6f08c550dc247d404040d99a6601dc2a086ff01b2298c99e853f1f0a1c0442b87a90e3e1c9c4bd88b316d903662a082630dfe14b444740cf8b5600ce0198933037605a468440a987ce0da41c440978d022b6a04ac003145900de046803680e30e641314033827e00cc04b405f8b5e0704402403380be00cc623406f80061ca202fc31f02c6017c0198d1c80bf017c000853f00de098c04a85750ade01c45458ab115722094099942280e3058c00080950ade3344038816320062d1a038c001012a15d403782630a7e01c4594409580de098c000853f00be02542b5813f02d22b8c5a18e9d11660b343d687af1b4a18cc335839909ee34043568d070caa340c341913c812b02a404a813e815301bc131805f15722ccc66491b311650256391806f04c6000429f805f15c62d0c038c8b302661ebc3a2814880df00042bb85790ae2025406c813f00de01c204ac05f01b901c63918cc880df1c8c0a1405f812a01c402f8579000201ba04bc721012d01c60198aa50151017e0658bfd0196) (q (ReplayFast.packedGroup 6 0x134c74d8319008206d409b926480bf0154384872104de1c840b789911d36264c45987ad0bea203c34f83f30d320062010c2d5004101564bd800719aa3a6c02082d5262e44849f1814a806b443425c4031833a4992013c2c504950026082816b17a604aa003c007004e002419440278012009ca0c865d0ad2001c02a402780123a6a010c1a724ca0d02004c0070012051a00acf310b163cda004c56b0012001c08e801523b2070a00ac021002a197a010c56b000e1bcc9f384df0bf201241f08021100a1c3417a8130804315ac00386f327ce0f8402484df0bf2045c08f8015001214248a4836124fe01840428089018a20ac29b80210715005600a86552616196c379856b0012001c26f811f022e4f9c04e885100a20b5c17b8027032100562b580090646001e00a856b0012001c62a8938800f00542b5805f0cb6478432a85c5000e0024161930b0df6137c1dd83ab0c4218ac8ee8ddd168a00940c880da802b017c00384df012a02641d8919d006a017c04c8cd5006206ec00a4035876e0eac1d8803107ce0cfc216866300ee181c0b180350f3e07ec198825d06ce079c80240959c263a6a02fc05f06363ebc02f4087849209ba02fc05f010e16bc2b580091271021e982805f866615ac004805f010e240c3928984810f0ccc043805f0ad6002460040878666201400a80870d8a4d6400390ed0cbe011c33d4087800e0ccc2b581fd100a0114027800909be021c24183cc810f1bec04a405f866620141c9805f0d5e180c56d82eb0f5a17d4043409580a2036c1bf90be810f1b8c30e405f80be0ccc2b58009152a0ccc40283930c31017e1998805009e0e4c2b580090df6001c26f85d900be011408a81fd010e06b485983a3111a102416181810732175c29c92ff27aa14a434982a302163d240d883ec810f001c199856b03fa017c08a88050df601142ec804f0726002426f8047012a197c161815d010a021c06388070363186443f8899112e3bec45e415d874e011c1c390bf02ba08446ee882705b206c2199c179002a0262171c33713250b16391823483eb14ac28f82e883db02040ee83ad17020e7c478417f8cde36b41f5417995963a6a0a6c1a70682052e082926481bf197433b86630296507c36d80df0cba09a40dd8677262e0b12088c2cb0221037e06f865d0cee052ca0f80e1037a06d43f680d7047e0b8a0a5c6630cba06ec0fa8383024904461ca810a81bf197408880df0cc6032436d81bb03ea0492088c36b13261814064865d0cc61b6c13485bb0bae0e7c19983350b1a0da206fc36b1326181433184c10cba09a433b83350b4a037c362860902160e541d984a707920f642548639105a20d46de836881bf130433b84db15e622341d284a707660e5206cc97b06960b448ba8d832319010602081bb132101060208992812f0e541cc8df08083010418d8fb9029a025c06c897b03ce45d206cc0d905e6037c48e82b308bd036617887af07e6219204bcb99045e0b2c34c80190222180c2f980d903da025a020c04105961a6400c8cd3029a05e43bc873f113e45d2020c3f3008102b61ca8399071e15b413b93e9006501060bf897b02ea4a5c1ca80e107de0b5498b912122a202b433d80410196195c19a85a502963e0c76082231edd0fbe065807f0cf505fe1f788b30f5e19441f9817e87ef3a843d7866b229d07b60f688d903e10fd6142816d103e0c7a1f9d175011e0da21f8c72106550fbe084872102dd0fb6501867a87d70ab434081f8813b3dd404e43e9872e09da1f3c3b122950f5e24992fe87430fb41d0432187da0c821e7c3ed079d098e1fa826287a70fcc13143d187f2098a1e5c3fd04c501ae0358262878f0ffc13143c38ab6098a1e0c3f104c50efe20082628773153c13143b58796098a1d9c587089100ce2918032875f145c01943ad8a2a00ca0b3c16700650e7e2e98032873b175401943998ba200ca1cbc5a900650e562d38032871f139c01942cb8e0e00ca09fc13f059509c618e827087130be45804015809e00521aec2db06b90e0e03f86a886e713841c441b18d7a06c2180c383060108a61b9822880ff196c03f40098a1a00221c5c5e71b0e17921aed05706b90e2626f8af085a70b4c4e941959c7206521c3c5b508e101de30386f900ed0dee8fd803282230c6c0884377a0ce3fc42c5906a86e3405c834821f2079037606e8050803300649b34031803200c2124c019049101fe00c807e80870064021436b803229921b4c019140d0d9e00c88fc86cb00644e8435180322b8219fc01909610cee00c89aa8673006441c4335803210d2199c01910650cc600c88b8865700644cd4325803226a2190c0190ac90c7e00c8cfa862f00645924305803228f2179c01915550abe00c8c6c855b0064645429f803226e2142c01913a909e600c8a7e84e70064533426f80322a0a12ec0191121092e00c8d34846b00646ad41f98032323a0ecc01917b5063e00c8cfe82df00645b7416d80322f5a084c01916d503e600c89d881db006452a40df803227a206cc01914fe29f43408a8281470064649409780322b9404b891c814309cc13c408189c200ca03bc70905b60142034c06914ea0ae450d4069855e0acc608402b8b62038200cc0192645007606187090469006622e801d00321bfc0158047141e01a4040402b805600742d880190cea) (ReplayFast.packedGroup 6 0x171c1fa87090d32264c94f80188073079c0138047056600e2021c03b00120bcc14f82ad062e0fcc407403b8d3600244bd8991011e079c4f582f08057009c00380a2801f01cc19a85a50cc6009c00780472165003e01386630cba00ac007840f082600ec74d403d81020fa201dc0070b5e28449cb85fc8057009c331865d001245dc3148e9b0b5e0154085400f804e198c023865d06d6001c4c98605001e09bc07683050ee20204508802a801f0dac013865d13261814331800709520024007866f106e20f43a487190c7600ec01e897b03ce096201ec99306d6181433788370f56002412b80aa8077264c337883d0e323d9c01d821f1f0500ee155825a801f0ec4309800709e608bc118803b1ece3e2c7c9803d04a201641bc83a11f061f3c1a7934f236a003c07d80431f3612341e78519027a3d3a021c00700bd00ee1d88613000e13cc12a82532042409c80a803b00b20de41a7934f07421f3c8da800f01f6010c817874f2062017e2f3884b06f5010e023800709e615cc99085e7027a40ac8188fb30a3208da01cc06d0459002618d8009004e032c03f865c80133a6c01380cb008e04742d785730072010c1f88b73005a017c040800903d9017e01380cb00be00e44c983f123f22dcc0da81bd004e032c03f80190c0615cc08e8047002e00940f780a706ea09d4117823d02fe43349ce88371b560f6a02fc0cb0b5e047403f80471c624a5c5b9802d11b6015602382cb076647e49164043804e16bc08e80cb008e03841f7802715de2dcc16a81ef00c100e60138007019616bc920811d008601fc00c8047064a0ce40b78b730c1a0b5c01c81ef23f242cc1b68d9300aa017c030c241029a018202fc993004e001c0c781d905a2017c04187b501e6081c11081e304ca3b1a041c60310424b64a058dd080bf0aac10f822504ea24b476240559d860dd47d38275044609044968fa28073009c08e80f90196011c0fc807f252e09bc043808f05f23cfa013c09d198e009c0c7854701060ce461c402782560274041816f19aa032c0138e9b00720dac32e809903f2264c59f80ac80733354013812b00720274137805503b20acc065865700be0062041ccd5063604aa02fcc35132500e60138721016a00e474d8cc703f2335402f897b161a00640658083224e264a041c4d909ae020c0c740b580e6335204ec721004d00e601387210072027466a805f12f60c0c0ec803901f2032c2158e9b0cf20c3c08884c30ce2054c884817306a902764c98cc701f2335402f897b0606076433c80cb004e3a6c04c830f0222130c00c867102a6180c6f3869d132900e601c8cd480bf05e4173812480571c8c1394027804e02d466a805f0376036c48e8ea1050a19d4015816d04d209e42d8927d0f4e491c6f9831f013a0e3c1cc8993279a00ca04ed24702a60b8a02fc0b501b624742d88cd51d42006402f809d02da08ec13c855500820fdc0f8409d863e37cc48e405f99aa06ec06d891d19aa3a842d8805f02da0b3c32e801901be0b2c0418399061e01c404e83510a7e1b0a06fc28519aa3a842d8805f02da036c48e84d902a6037c11a871b0f71037e142805b1239036e2d88cd51d42032c26180990cba037c06d805f010615b40dd816d0bfa0a148ac85bb02a61dd206fccd5132608d4750831f09ae037c0dd867900de0a14088816d104a054c2e3858e81bf0c7c66a813704f208d47508cd50e8205b46f180408133032c9bf80990cae05cc19a8ab4816b3a8408f80b5104a0c7a05accd51d36045c09580df00aa05b4098836b04f208d405a81090532264a08fc13106d6335474d81170256037c11a87f90f66047c02a816d13be04de18d8108823f1fe440687ff0c6a04c41b58cd51d36045c0958235055a0c7c08f80df04f201040b68db7132504c666a812b0196195c08b40df961a037a095ccd51d3606ec09241179d420ab400c833b022e04ac48e83510c7904ae00c811704f207a41568ea119aa3a6c32e80cb01b6115a08bccd51d36197400c8235055a3a840cc891d0196036c27c87ff0ff218d440681171326180c217871711c1047e41d8992822f006432e80cb01b613e43fc82350656020c18f86e7132626ec30181e50b420c6c030810905a205b206dc4d709b2020c18f40bf9326268c4bd409d871e00cc13b88eb0591026626181c680fb01f48cf409782721c3438486c7000e196438284b923c2025422381af1769025638284310d8a195432c86f10836098c21681a9001646e492b8652811316c423687c480e7037c74d406199aa01840b380bf01a601cc3678e9b072a0e74019406199aa01841ac823f1732199c19340618e123a6c1ca805d00c2264c4bd808582e2006203bc3ad22c200ca030c0610cee044474d406199aa018474d82d5023e032c6f482411c01018616a8cd50636312c0bc8a2f00c20b541b74061932600643018cd5019608bc74d8ea100de025c866811100c20f141358837133a35e403b872107d60ce449d407782120ab45d3831e80c31cfc3b488250c2a0aba02fc05502f21c2402e865d0dee017c57780cb0ada0f7418d815f06b60ea44fe405f82f2001c092405582f23354030805f02123a6c11a86e9000e3a8402084d900aa0b343848993116610f43d385a10c0a180c1b580190d320da432b806480bf017c030c2db0df633547dc8b9906ae)))) (q (q (ReplayFast.packedGroup 6 0x38603e8c1281bb01f460340cf8aea0022031c07d16f900be00480f325123bac785865901c2360413a826d2165004600480ed0e0a196400880cf020200bc18980dd00fa00140318b5d052e07cc10b93b5005a46b417480070409037607a9080805f002403e8101019e196432d87030e0a001481c9051058e2d7408480f9028a001c7db8e89235a040c18680dd005d042603193b505d2358c8bc8e24820301f4067832281f700fc1b9819a819f002404386590e061c1400280cf210240e408780f5828a3f22067c00900fa0be40438659255a391c15b80cf028a3eda008c00900fa1c1407682210222004404382f9202240a495682b701e90046004807d044219640db800900fa196c07d827d00220e2408481c5202103ee03e82c303fa4042008c00900fa196432d87030e0a0014031800700320404169856103a2353400880fa822308840768111022e047c81a800900fa19645ca8c10823f002407682210222196417887ad0bea047c090c7251aa1047e08b82211729045e03e800905ce088432c865b0e061c14002806312fe34f4605820916b21cc46928109000e00641698101055215846a680108223044446588448223002403e865902221c84397906518250446004807d0d4a196432d872f18121a0c60640ed844603b2084c009010e049403185790cb616cc1c485fd205204040a28fad020614c485782e8820340a40a284751f5903ee1b982a9020103b6076800900fa196438185770032001c002806301f2076c07d84b905d20aa4271810182ae081207dc00900fa15dc00c8005009e0e8c28182a7019a030408a8c49011503e6828814508ea3eda066c149019903b607680f9235a00241128ffd0e0a19648148219062603d207cc009000a021c1128ffd0e0a1c0c32c810f205203d60a28fac81e7196c004407980120be438188cf0cb607440ea807926c903b6004865b0711038603e85e303d602fc0eb40df878601fa06dc00900fa19542f140d980fa2d8a03cc62b054243740fe402180fa0082013c00900fa007c32d86591c66199c5778709255a0b0c120861122d601e401340bf8e4602fa065c07d10a502fe04780cb01b202fc067807d0012021c06f80d180fa021c09040bf801202fc04380db00fa002406c808701c2034406fc36101bd038603e80090efe32b406fc7052129034603e808701a20024382881881b302fc17c80d881b7196471a40d980fa00241a18087019e0a7433383450af21964814821b1c8e08640609081002e089488180ba819f0024382902920a2088410f80bb24e24202065c08f0196033a01dc07d010e00ea065c07d010e051406c803b0195036603e82f9010e47e477580d902420df477b80f5120d0366004807d05f23bac21682f5017e021c1a28aeb0a8e2bb4379865b0d7607a44f78b9315d20a841cd8f2081a347dc46240cf811e02fc004808705f247e492e8fad1d9e089411086591f92391c7db40cb828a47e478b40bfa3c2021c02d801f00fa01b405d8f1707862baa05dc0090e0a3cd201ac019010200d205ac07d024d02c631081968157078413a40a98012001c0238a14814f0f0c78c40a38032001c054409d80fa24e204dc0090aea16ec2e38fd31ee600f204cc07d26c2068c425408f80fa260a044c00900fa15dc00c865b008e2bbc2688b730cf607bc12090b30111023632c8008811701f40e14089918a09d2043c31d0011021613181a48107002403e856f0de60e541c7839926c501fe5f7807d82720022039c0710f7501867978f290b163b6202fd3290215017678d8f050d423c5a02dc0cb003e0d8202cc2090719015632a80088087033c1d640418082010c78983c7211d010e1e083d31e3101068468f1107a2422201dc361195a0df201cc2c30a0204641bb40218302070a00fc0090e0a0b54065808d03560024065808d02420b545778709006e1c0c003829305f200e432f9107241a00848b581611a72026c121801e80430e3c3848197000e0b54065808d262e008401d828701a24b84123403985aa023406591c300120b54384803712360a0c17c8027071e032c04681210e060a4c01c8030807701e4587403980120b54577916b03c6090c120801f803e16cc4b989ce80570ed485b402780120bd43818050803316bc0808008801f00240ac8575001e2e0417490d31155003e004857502b216bc01b800f0cee19f402e83ab05960ecc005862b10024d8405d400f801215d40ac85af006e003c00c86c70dba1e140448959016100669ed8260801f00242d785750d821af49ed86dc80133354013802b05963a6c2d780391d36002401580408013009c015808105963a6c00780090076010c4c980550df2058c1338279123a05b400c832f04662844155807d00da022c8f891e11d5d015602180090076009c0038235063e05b406c81088087002401d9175017e0d9201dc02700560b2c74d85af007300244bd805d010a264a00cc0191b7605b2015ce9b0012009c003802b12f606ec01c803b0b8e1c841fa403b80723a6c0dd800912f603e490f81d88073009c74d8039132600244bd85af0e1201740424039a2ea1a6c01d8369004e003c02180070df208e401584dd00aa079c4c8836505e2016c3d685c70f1a00e411a404380860156004897a8087010c013802b1d36001c0f382f10f5a1e3401c82350212) (q (ReplayFast.packedGroup 6 0xf1c77040c7890206a204fc0931a2e015404f81fd01b6031c0d4872f15a629ba06dc0550126027c0fe8d1701b6031e063900c81b7063412f40c7811a0154013837f2529027e04691e11a2e1044013864100aa04440ac8087006e043407d8f071f8a05148394093811a1494013864700aa044406d807f03ae01c404981fd03fe021c02d83c32001024e0468d170c9e478408883c31281009e046852523c201540888159012a009c47b853b1cd2021c189830d024a3d6c0e0815b0126494c0fe81df018e0a2404f814282d311ac085414380fe0f0c7bd817082731f4c231846f133d009e046803723c202542928159043616c425f8125026a345c0c08027057a0ebc0468111005a075c06d807f0232037c03885c72155025604681110862025420a83c1083504d604691e100aa07040f882cb0ab2158497b4129811a191c126810282471c947cf41079c7608b2081c11105d103fe3b1812481fb3214646867f191103ae0fe87cd0f79039e07386830d021cbc0a640e981c21cbc6a840e7990e32343438c8081a71c8407040c3800e4902060c177023d02160bc80ca805b00b4042812f07a603fa058c1a103aa2c9a042c3c1078e3c22016cf0720de0f448394029805a030c04283e3000e00a400b809d0372048a057c941002200341df8ee51e0e087c7794085810a027204bc0870515021607b80ef05d20214966914d01d2007434c4085800e00dc04e81b90f0901e603c8085128101e640c81a507a2263a033c30b05dd0046008809c80bf0064463402781f602c485740118222004401391e1085a017c03c91e100ce0ba404b82f50286476c1f285fd0316071a04bc1251d1216cc8ed85fc80f3057c01b822480cf03ec9948621032e0a1c9ff90ae80bf478400c80a300be0ba2013d1e1085a056402a8027000e00640db803708ea4b1c08b802f276a3d0c0b180d300ce0bbc18c813322f20b849ed809680cf013c0ac86cd020e0b6c18580af20ba218c670402f80320ba407384b8804f056402a863123c210b41c480fb05d2009c323864f0e2603ac2fe802f00ce039c79c8ef7022e0494744828d0522030417d81810faa0c3476d850d041601e207dcfbd05ea0852013c0550712478421682e90c9e009c03381930249019e043801f00cd03ae7909045004e088c107907081cf128436781f5044d034e3158194818307240e589591dd501e676783c71fc5019e8c8804d212a0f1c78b404d834e01c40d7402f878e23540604015802a01fa013cf2100ce411200ac07100ca04e2008c011005e009c27980070eaa011c02691f91dee3cd400a8ecf00f217ac04681b701a63cac06ac4a1017d034e2898321158a202c31b875f1e72082407e8edb16ee070a00ac42d000e4904081830d267e33dc5bd822501a63b6c0ee8015051e4bfa05fc019000e08143d184e3097101e677b842d0eaa006400380f302fe055c08b8225038a0b4c785808d043e05a4775837303290136013802f00220be408e91f91dee3bac10f80d91e15009e017801101aa1c24026808705f20bd462591f91dee3bac10f811102ce07e478592ef052608bc013404da3f203540178011017e3bdc384832d01e63c2c10f8eeb009a25642b08e3921b207f403c8129002607240e98f2102ea061477f81351d7502fe06a8709002203cc04692ef02a2345c8758f390712045c0928e891dd60d740e080eb078a1114050845103d602fc55640d5805e00448fc80d501e602341c48eeb1d1204942168ef7043e3c2c68b81c1038a05448758f39085a064c22280a10332337437140d59dee0b9c04380bf23223c5c04681ad04120e4407c40c1822240a204bc1190a1e4042017d1f9002203cc944842d005e001c9178167011a03ec0ed8d8100223c2c3aa8f35008e001c21683131d9e025c06380c101aa08340b48f2b05d2144c027811912c6039c13a409783b61d5400c8007085a085c0e6802d0a060dcc03ec2a902ae0812017c02f011a0a5c7238217010e46b201cc07d0071002604b8008812b01f404a8008803b01f400e423980fa09f2034c07d00d1068603e81a0846f01f4939412f825e002203dc07b001105f603e817c82f701f40bd423580fa0ad2119c07d0fe1046603e8118846301f4163400380fa000a07fc0ff0011008e03e802283af01f40eb418380fa060a117c07d18e9089603e87f2844301f48d1421b80fa16620e2c07d0389083e03e820e842301f41b141fb80fa470a0fcc271001107ce03e88c483e301f4a0641ef80fa31620f6c07d0689078e03e8aec83c301f45d241d980fa31220eac07d15d1071e03e9360838701f49c541bf80fa445a0dec07d239506ee03e928a836f4d6c00441b58fd200220d8c07d100106be03e86ba835b01f429341ab80fa27ba0d4c07d0fc5069e03e8b02833701f414d419980fa4a020c8c07d15a9063e03e881a82ff01f474b401b80fa006a0bcc07d1959055e03e815682e301f474c416f80fa29720b6cf61001105ae509800882cf1c0c00441618dea00220afc6f300110566378800882a701f45f5414d80fa303a0a4c07d05c9051e03e8be6827b01f45f4413980fa2f9209bc07d037d04c603e8c14825701f4604412780fa304208fc07d1621045e03e832282231c14004410f80fa2882084c07d1439040603e8c0281f301f458a40f580fa306a076c07d1819) (ReplayFast.packedGroup 6 0x4dc0ce8007006e000c08b82db026e0d7c19e402b8006001c01b87ef022d000e01c8087000603cc015808f03d600f201ac1eb1a7900ae00180f300720234043808f007a00d4015403d8246078407640359b7605ba015c2f10f5a17d40158b95045500ae09180628007044400c8003002212e2001c111003200d401c804d010e001c36380010fae03dc04e802b046606c40dd8e25042e005c10e9329000500ae363809d000200ac3b1865e80571b1c01c8161009a001c36782c1013a06cc99f80350fae00040888d17007a04e40eb80690b8e0ee4015403d8222000401c865f009a345c3638161000e1b3c160809d006a1f5c00c92d10292046401683b71d0a08d43978191008100d6026818f072e020408884b9059600f41c088c70216119c01a404d813a033c0254039807217ac08b811d011500e601c81ed019e16bc00381e30002030c029800b09721b0436386cf09c6045c8fc811d05f20aa40d880d9183a0292025c0010146478400881028083033c00080a30022010201cc00700a2012c01c8007009a168a01cc7550032001c025808d158a011c8c884f30832103c212851d0b460204271924109920f5c08b81c30bee42cc08e82f9007206c406c86df15f640fc1b88321101646d465a814505da3bc403083d51e35012e8c880070096013c0299241008e1d54003840f117e1402029c00700a300dc08b404fa322013a020d2d10081013e06780010bee030c2808495017d012e025804d819e00042d785fd01aa045c08e800b03b203bc081404ba3220444061800b0032000400384b90102055c3bb80bf0a0101260be811e808b007c0108681011a2d7a021c7210e4a047a017cee102e60ac402284171eba404480684b5201d009e3918100804701b41e181111e31008639286870d0604c200ac17917a1003e03680a6801b039c07e400b80220e8c281804f0016011c00c807710c6008400780870111002e00880070016106497781c502a2212c441400b8022011c1d190b3001603cc281804f000e11d400c800102ce106416e80cd002a003416f81170632042c9cd82390cf5003608e800c802b00ec0e890b30002045c184810b00a219ec055861080170b2c1d9800b016e107c0594011a3c200241db83ab2166004416583b32459004602f8008801f0604752400d800e022c04c81b68013197c000c1590222015404691e10002003c0068007001200dc008926b05760984099809126b2045c185816d02b601e2008c111001a00640038001011a478425c82e909c6008a006c00f000202348f08055022218c41de812905d2193c3208027001a005401780110086345c87a823102a2224c14a92ef049e09fc7ba80491e223bf471381f705f60bfc765810d0281012602b83bf2152422c83190a1039e1f84334848b0f2e07dc2e7806b0d220d3439c40439e0e0efc838402fa08a0efc7794011801a02348f08055001e0ef4008821f1dca01541c44029810e016a008c015011a00041df8010802b0034088808d23c2000402a800f077a0ba43278f23208e00541119072802b02348f0800f00aa0ef4094800d022242b400082e90c9e411c14890a51e46038c02984850c620aac68b90f5046205444498d11049e42340e78f7521461f84334879703ee1ce42e7834d0d210036088808d23c2000402a800f077a0ba43278129002a003401483cb1e1a3be479e8d1721ea0a541278f011eea073c799843724521f82014c00d011a4784000806d017500360468001001a0042013c431085a003420a400f800202348f080550222003c01386c70d9210c42168095001a0b6420a804b2459009e0078001011a04440138043005e021c01b808b038e03640d88049010616c43e892c71726035c4c58029048a0234088828108e605940a1402f804e00ba021c08d003e00be0078124804f003c0468055004e056407d40278382345c0078001011a478402a811105d2193c013808701d602ba013c111011a478400082e9004e0f7c1f08641021a045c00f802f031211cc17a813f1acd00be088808d23c200041748159033a060c239859d0c8a14da013c111011a478400082e9088e062423940238002023408887d507c617f40ab400f800202348f08111000e15fc0078027231200bc0c081150236008c09d82e88047002442380a900aa07f468b81110afe0064003808d02b2119c1808163075a057488d8023018a212c0db402f8012211c05481110032001c000808d23c2056404581b7013200bc03a808108ce010a013c00927b5003e0548116800302340008007006e045c00080070222009c2bf8c1d0012023429291e10436013423a800f0382345c01681d702320ee404d8ad7216e0f4c855400f8002001c046821b0222013423a8b810d9e009c2bf8c1d006e03dc29291e102b208cc06c8951063200b4007864903ae04641dc809b15ae40041e990b6809b009c0008009022200640b44027811a000400380370012044400c80f70a4a09ec26580b9049a49440648117037a08049ac816d054a019a000c055011a009c08880f704f6478400083bd005a005403f808d02220f0c0368f22802b005415c8c2518fa01946574027811a009c24a8e37009a024c09a81248127021c5c9805b1591013668b808d23c201540888093013e031c043801f00b6013483483c71e09031e0fe80c72026))) (q (ReplayFast.packedGroup 6 0xc007803c8007004407a801101d200b4001808716da004c01686010012002c0008005062a33f408880070aae34dc00e800d0105001e00580bd000e3232009c0130d6e2a02009c02d010e2db2008c00301d20004002872f00120444016800b0c02021c07c8155021e00442ab802501ba00740418ebd02a50046016808701f20554087800b17aa054c003cb930115000e074802d010e00040028003000e1cbc00580f902aa043c0e08bd502a5001e002800b000e1cbc0124007813a04440168601010e16cc0c9800716b61cbc0a980f90cf205540874007810e135426c8399000d000e00480e9005a18040438001000a000c07a803316da1adc2ab8547150234dc67e81c1015a003675e8c8c800703d4000800501d200b4043803316da1adc0b881c11aae39c46464001801e00240468003011e00b4000800d001e34fc4438d50801b003c0264003800617ac04e4003800607140068003010e00448c88009001e02340018087001a00440f68015002e022c0258fcb00d10046072808a801b000c0438085011600345a981ec801b002400181c5044202341088087010a005c02e8d2c8007004c00680030022002401d808d1d923b1c00d8ec5043e0be47614011833e021c15b400d8006002406c8087011a08a4089809700223b22001c009011a00340018011801e002468b82ab010e06fc06c81f3007206b40d78601002207940f8801e800700240078003011a003400d83430096053c00c8e33020a060401880828033003c004804b010e02340d681af0c02008c00c81ab03d200ba011c00f0012021c0d780391726007e0588b5b09b202b200dc00f010e081c0688e35043206b40d780411c86062456881aa801b003401d80178012003c00b8015010e02340258ee3043e3bc40688219247a010478d818900422b440eb40178012021c04682290336391c78d8ef100420162006c009001e04b40af8087000614fc046801723220d4c17a82930036005468b815125de066c5c9885f1e3611140238eb3001a3c542298f1080370024007804b1dc60d4c043808d00d2087c5c98ef121661b7a00bc009010e023416a8017002a01a403780ad03f606740c0814a802b021c00a8f04802f021c0df81f28027021c00991910006005c01c854703c5005e1a9804880271c2402440038222000a008c1071729000e004808d0006066c00b40038012004c77c80031e5a00440468f3d0c6e038409386810299005e00f80138012003c0088001010e02340689357247a3c6479e81ad0042006c07a40038012003c0088001010e10c4046801301a2391c10c803f26ae48f4786801704263c6401b92e900323c8c0018679030d004e007800900220234009812b00020384043800b08621024791839b028e007c68b822902a24bbc0cd8adf17264d14974401f801e004400082f91281004e0078ef9002200040438209008603e2008c009011a004478c8013003e4d5c0f78ef90f623cf4011820900422db2011c009011a004c090401f8012003c0468087011e00b401a804b1dd9004e004800f00223c6404682b91e1a08a40cd80871e7a023c44380a08023002404680110026021c16a80d118963be476882ff003e0ae4786819b1e7a01141c6401f810e0302009c009011a023c0168013110e0482009c009001e023469e82b91e1a066c0508f3c80230024007808d0022021c047802d0026221c5e083471a7d004e15f8d5080231cbc009400f81e60026027808723c2007c0118111001e00e41e1806d0012015401481ad057200440158e470042016477c402980aa013c043800f003e06b4011806d00720f0c08891e10b4a08dc33f8f3c801f013c01491e10222003c00540238016013c014801f23c2021c0098022809f00b4027805500a204840934051809e0154016872f01a5013e01e800b00e6023a026c7250001000e001817a8097000c1c44049800607e2023c00309e1010600193168073000c0d3403780061e52019c0031989000604780010066000c03f808d00e500ce019802d024d00ce001800100fe00cc038808d005a034a019c001011e07ac70d4001805a0004095401d8cf205ac26183070b62071c0d881a3131600740ec402d806600b401e40338066000c07980de8067000c08880330cee03cc04e80f1086203fa019c003006600b468b81d7006e29cc52480f3078647840084037805a00f4047803303ae079c01b87ad05e100de079806d0f1a08b2015c3c3005500ce019800b0042000c0888d1701e618c401b81e5078601b48fc8f3d128246b45c240378006044407983c300da47e477691ad12ca2a3c101403383c200b60478f7d15ea023a015c06d0056066c9678f3c8057421c513812e803300640094025800601fc2a38148803719fc11b4019856606aa009c04906923ec2008c06d025d002e001807e800f057c47d80328007004404681110032059c0018709000e002c25c86cf09c647e4009807d0205004e08880190022002c25c84e309ca011c079800301ee070c00d8017004a004c33d81b48037044400c800b01ee070c25c86cf0006006c119833c8037000c00d82a480230444015801101ee012a015c1110002028a008c0030072001c01b8117000201ec0658003000e00dc08b800100f645e418892df1d260bf401591e10222046c0088b81005a4f1c17081188073) (q (ReplayFast.packedGroup 1 0x2d439280028003000c000802d010e010a000c0030002001c01687250016008400292d7177220b441083850e42042409e8b93004d001e00781e10007) (ReplayFast.packedGroup 0 0x23f2002404680010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38026 : (runProg 6 (evenMask 217) (s38026,get4 s38026 0) p38026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h92 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u28 := (R u92 Z1394 92)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7503,(R u1 Z5 1)⟩,⟨(R Z914 u84 84),Z5222,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1836,Z5632,Z1836,Z1836⟩,⟨(R u57 Z2509 57),Z6376,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4197,Z7723,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5311 u120 120) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5744 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z6626,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z405 1),(R Z4420 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,Z5432,Z1359,Z1359⟩,⟨(R u74 Z2169 74),Z5817,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),Z6825,(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),Z4688,(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R u65 Z1692 65),(R Z5517 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2292 u76 76),Z6004,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3500,Z6989,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7545,(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R Z5246 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u116 Z1861 116),Z5656,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2589 116),Z6432,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z292,Z4275,Z7803,Z292⟩,⟨(R u71 Z1171 71),Z5357,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5765 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z6688,Z2888,Z2888⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4519,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u92 Z1433 92),Z5459,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2217,(R Z5837 u127 127),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6858,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4727 u120 120) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1736,(R Z5548 u120 120),Z1736,Z1736⟩,⟨Z2344,Z6060,Z2344,Z2344⟩,⟨Z3533,Z7185,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3824,Z7604,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1054,Z5268,Z1054,Z1054⟩,⟨(R Z1918 u117 117),(R Z5686 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2642 116),Z6502,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4315,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z5387 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,(R (R Z5785 u117 117) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z6730,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4594,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1498 u94 94),(R Z5480 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2243,(R (R Z5857 u117 117) u120 120),Z2243,Z2243⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5027,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨Z2404,Z6190,Z2404,Z2404⟩,⟨Z3596,Z7237,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,Z7659,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨Z1952,(R Z5707 u127 127),Z1952,Z1952⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6576,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4360 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5415 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5801 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6795,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R Z4645 u127 127),Z631,Z631⟩,⟨(R Z1601 u127 127),(R Z5500 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u12 Z2261 12),Z5962,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z856 65),Z5196,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R Z5595 u120 120),Z1808,Z1808⟩,⟨Z2449,Z6264,Z2449,Z2449⟩,⟨Z3651,Z7280,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7511,(R u1 Z15 1)⟩,⟨(R u20 Z926 20),Z5229,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u116 Z1847 116),Z5638,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2541 121),Z6384,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z6636,Z2839,Z2839⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4459 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u92 Z1368 92),Z5436,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u74 Z2180 74),(R Z5822 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6832,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z4699 u120 120),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2308,Z6014,Z2308,Z2308⟩,⟨Z3508,Z7008,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7557,(R u65 Z31 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5255 u120 120),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1866,Z5663,Z1866,Z1866⟩,⟨(R u116 Z2599 116),Z6450,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z296,Z4283,Z7811,Z296⟩,⟨Z1177,Z5367,Z1177,Z1177⟩,⟨Z2030,(R Z5771 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6714,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4543 u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5465,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2224,(R Z5842 u127 127),Z2224,Z2224⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6863,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4732 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5553,Z1744,Z1744⟩,⟨(R u126 Z2380 126),Z6076,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,Z7206,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7609,(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R Z5276 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1922 u117 117),Z5691,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2646 116),Z6510,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4323,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5396 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2074,Z5789,Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6755,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),Z4602,(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1560,Z5486,Z1560,Z1560⟩,⟨Z2248,(R Z5862 u127 127),Z2248,Z2248⟩,⟨Z3373,Z6912,Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z5047 u117 117),Z811,Z811⟩,⟨Z1765,(R Z5577 u117 117),Z1765,Z1765⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨Z3611,Z7243,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4063,Z7701,(R u12 Z159 12)⟩,⟨Z1109,(R Z5297 u127 127),Z1109,Z1109⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨Z2735,Z6588,Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4387,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5420,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z6800,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z644,Z4654,Z644,Z644⟩,⟨(R Z1605 u127 127),(R (R Z5505 u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2270,Z5974,Z2270,Z2270⟩,⟨Z3437,Z6965,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z877 20),Z5206,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1816,(R Z5605 u120 120),Z1816,Z1816⟩,⟨(R Z2453 u127 127),Z6280,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3671,Z7308,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7517,(R u65 Z19 65)⟩,⟨Z958,(R Z5234 u127 127),Z958,Z958⟩,⟨Z1851,(R Z5644 u120 120),Z1851,Z1851⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z268,Z4248,Z7779,Z268⟩,⟨(R u7 Z1148 7),(R Z5336 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6652,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),Z4475,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1373 92),(R Z5440 u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2196,(R Z5829 u120 120),Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6848,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4716 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5529 u120 120),Z1706,Z1706⟩,⟨(R (R Z2319 u46 46) u61 61),Z6026,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z7019,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7565,Z35⟩,⟨Z1030,Z5259,Z1030,Z1030⟩,⟨Z1885,(R Z5671 u127 127),Z1885,Z1885⟩,⟨Z2613,Z6468,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4292,Z7820,(R u7 Z305 7)⟩,⟨(R u20 Z1194 20),Z5374,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2044,Z5777,Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6720,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4559,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,(R Z5472 u127 127),Z1461,Z1461⟩,⟨Z2233,(R (R Z5847 u117 117) u120 120),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6869,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4963 u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1752,Z5559,Z1752,Z1752⟩,⟨(R u126 Z2388 126),Z6092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,Z7212,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,Z7623,(R u65 Z71 65)⟩,⟨Z1077,(R Z5281 u117 117),Z1077,Z1077⟩,⟨Z1928,(R Z5698 u117 117),Z1928,Z1928⟩,⟨Z2658,Z6518,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4335,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5402 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),(R Z5793 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2964 121),Z6760,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z606,Z4616,Z606,Z606⟩,⟨Z1577,(R Z5490 u117 117),Z1577,Z1577⟩,⟨(R u12 Z2252 12),(R (R Z5867 u120 120) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3380,Z6918,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z5052 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5581 u117 117) u120 120),Z1788,Z1788⟩,⟨Z2428,Z6216,Z2428,Z2428⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4087,Z7707,(R Z189 u76 76)⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨(R (R Z2743 u54 54) u61 61),Z6604,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4396,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5424,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2131,Z5809,Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z6809,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z650,Z4667,Z650,Z650⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5509,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2276,Z5984,Z2276,Z2276⟩,⟨Z3446,Z6973,Z3446,Z3446⟩⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨Z1820,(R Z5616 u127 127),Z1820,Z1820⟩,⟨(R u80 Z2484 80),Z6352,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3689,Z7344,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,Z7538,(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z5241,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1856 116),(R Z5650 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6416,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z288,Z4264,Z7793,Z288⟩,⟨(R u71 Z1163 71),Z5347,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5758 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6672,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z483 74),Z4488,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2207,(R Z5833 u117 117),Z2207,Z2207⟩,⟨(R u64 Z3220 64),Z6852,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4723 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5538 u117 117),Z1726,Z1726⟩,⟨Z2334,Z6048,Z2334,Z2334⟩,⟨Z3527,Z7026,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7583,(R u1 Z41 1)⟩,⟨Z1047,(R Z5264 u117 117),Z1047,Z1047⟩,⟨Z1895,Z5678,Z1895,Z1895⟩,⟨(R Z2634 u52 52),Z6484,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4308,Z7831,(R u7 Z317 7)⟩,⟨(R u20 Z1200 20),Z5382,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2054,Z5781,Z2054,Z2054⟩,⟨(R u121 Z2952 121),Z6725,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,(R Z4579 u120 120),Z538,Z538⟩,⟨Z1487,Z5476,Z1487,Z1487⟩,⟨Z2239,(R Z5852 u127 127),Z2239,Z2239⟩,⟨Z3320,Z6877,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z799 80),Z5010,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨(R u126 Z2394 126),Z6178,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,Z7637,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5285,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1946 u46 46),(R Z5703 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2700 116),Z6532,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z334,Z4344,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5409 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6772,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R Z4636 u117 117),Z621,Z621⟩,⟨Z1581,(R Z5496 u120 120),Z1581,Z1581⟩,⟨Z2256,(R (R Z5871 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3386,Z6926,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z5056 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R (R Z5585 u120 120) u127 127),Z1796,Z1796⟩,⟨Z2434,Z6244,Z2434,Z2434⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z4116,Z7714,Z194⟩,⟨(R Z1126 u94 94),(R Z5306 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z6612,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4411 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 (R u74 Z1328 74) 92),(R Z5428 u120 120),(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5813 u117 117) u127 127),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z6814,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z4672 u127 127),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5513,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2285,Z5996,Z2285,Z2285⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩,⟨⟨Z910,Z5216,Z910,Z910⟩,⟨Z1827,(R Z5628 u117 117),Z1827,Z1827⟩,⟨(R u80 Z2495 80),Z6366,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3707,Z7492,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z7506,(R u1 Z6 1)⟩,⟨Z915,Z5223,Z915,Z915⟩,⟨(R Z1839 u52 52),(R Z5635 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2512 57),Z6378,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,Z7724,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5312 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6628,Z2830,Z2830⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4448,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2171 74),Z5818,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6828,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4691 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),(R Z5518 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2293 u76 76),Z6008,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3501,Z6991,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7547,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),Z5247,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1862,(R Z5659 u117 117),Z1862,Z1862⟩,⟨(R u116 Z2590 116),Z6436,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z293,Z4278,Z7804,Z293⟩,⟨(R u71 Z1172 71),(R Z5360 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5766,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2898 64),Z6692,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4523,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),(R Z5461 u120 120),(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨Z2220,Z5838,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6859,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4728 u120 120) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1740,Z5549,Z1740,Z1740⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨Z3534,Z7202,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7605,(R u65 Z64 65)⟩,⟨Z1060,Z5271,Z1060,Z1060⟩,⟨Z1919,Z5688,Z1919,Z1919⟩,⟨(R u116 Z2643 116),Z6504,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4316,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5388,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R Z5786 u120 120),Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6750,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,Z4595,Z545,Z545⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨Z2244,(R (R Z5859 u117 117) u127 127),Z2244,Z2244⟩,⟨Z3328,Z6906,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5032 u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1762,(R Z5574 u120 120),Z1762,Z1762⟩,⟨Z2407,Z6192,Z2407,Z2407⟩,⟨Z3608,Z7239,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7662,Z141⟩,⟨Z1105,(R Z5294 u117 117),Z1105,Z1105⟩,⟨Z1953,(R Z5714 u120 120),Z1953,Z1953⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6580,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5416 u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6797,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R Z4646 u127 127),Z632,Z632⟩,⟨(R Z1602 u127 127),Z5501,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2262 12),Z5964,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3427,Z6954,Z3427,Z3427⟩⟩,⟨⟨Z859,Z5197,Z859,Z859⟩,⟨Z1813,(R Z5597 u127 127),Z1813,Z1813⟩,⟨(R Z2450 u127 127),Z6268,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3653,Z7283,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z7513,(R u1 Z16 1)⟩,⟨Z943,(R Z5231 u117 117),Z943,Z943⟩,⟨Z1848,(R Z5640 u120 120),Z1848,Z1848⟩,⟨(R u121 Z2542 121),Z6386,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,(R Z4239 u117 117),Z7771,Z247⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5750 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,Z6640,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),(R Z4466 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1369 92),Z5437,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2183,(R Z5825 u120 120),Z2183,Z2183⟩,⟨(R u126 Z3197 126),Z6834,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R Z4706 u127 127),(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨(R u65 Z1701 65),Z5525,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2310,Z6016,Z2310,Z2310⟩,⟨Z3509,Z7015,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7560,(R u65 Z32 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5256,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u116 Z2602 116),Z6452,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z297,Z4284,Z7812,Z297⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2031,Z5772,Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z6717,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4548,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),Z5468,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨Z2226,(R Z5843 u117 117),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6864,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4926,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5556 u120 120),Z1746,Z1746⟩,⟨(R u126 Z2382 126),Z6080,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,Z7207,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7613,(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),Z5278,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5692 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2647 116),Z6512,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5399 u117 117),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z5790,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28),Z4604,(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z572 u10 10) 12) u16 16) u28 28)⟩,⟨Z1566,(R Z5487 u127 127),Z1566,Z1566⟩,⟨(R u12 Z2249 12),(R (R Z5863 u117 117) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3375,Z6913,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z5048 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5578 u120 120),Z1773,Z1773⟩,⟨Z2425,Z6208,Z2425,Z2425⟩,⟨Z3613,Z7244,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4075,Z7702,(R u20 Z160 20)⟩,⟨Z1112,Z5298,Z1112,Z1112⟩,⟨Z1962,(R Z5722 u120 120),Z1962,Z1962⟩,⟨Z2738,Z6592,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z363 71),Z4390,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5421,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z5806 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6801,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R Z4662 u120 120),Z646,Z646⟩,⟨Z1606,(R Z5506 u120 120),Z1606,Z1606⟩,⟨Z2271,Z5976,Z2271,Z2271⟩,⟨Z3439,Z6967,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z879 20),(R Z5207 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1817,(R Z5607 u127 127),Z1817,Z1817⟩,⟨Z2454,Z6284,Z2454,Z2454⟩,⟨Z3674,Z7309,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7518,(R u65 Z20 65)⟩,⟨Z961,Z5235,Z961,Z961⟩,⟨(R u116 Z1852 116),(R Z5646 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩⟩,⟨⟨Z269,(R Z4251 u127 127),Z7783,Z269⟩,⟨(R u7 Z1149 7),(R Z5339 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5754,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6656,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z472 74),Z4478,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u92 Z1375 92),Z5441,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2198,Z5830,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z6849,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4719 u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5531 u127 127),Z1712,Z1712⟩,⟨(R (R Z2320 u46 46) u61 61),Z6028,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7021,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7577,(R u1 Z36 1)⟩,⟨Z1032,Z5260,Z1032,Z1032⟩,⟨Z1888,Z5672,Z1888,Z1888⟩,⟨Z2625,Z6472,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z306 7),(R Z4300 u117 117),Z7823,(R u7 Z306 7)⟩,⟨(R u20 Z1195 20),Z5375,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2047,(R Z5778 u127 127),Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6722,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z503 12),Z4562,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5473,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2236,(R (R Z5849 u117 117) u127 127),Z2236,Z2236⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z788 80),Z4964,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1753,Z5561,Z1753,Z1753⟩,⟨(R u126 Z2390 126),Z6098,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7214,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7624,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5282 u120 120),Z1079,Z1079⟩,⟨Z1931,(R Z5699 u120 120),Z1931,Z1931⟩,⟨Z2665,Z6520,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z4339,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),(R Z5405 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u120 120),Z5794,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6761,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R Z4618 u127 127),Z609,Z609⟩,⟨Z1578,(R Z5491 u120 120),Z1578,Z1578⟩,⟨Z2253,(R Z5868 u127 127),Z2253,Z2253⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5053 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5582 u117 117),Z1790,Z1790⟩,⟨Z2429,Z6224,Z2429,Z2429⟩,⟨Z3635,Z7261,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4091,Z7708,(R Z190 u84 84)⟩,⟨Z1121,(R Z5302 u127 127),Z1121,Z1121⟩,⟨Z1972,Z5733,Z1972,Z1972⟩,⟨(R (R Z2744 u54 54) u61 61),Z6606,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4402,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1316 92),Z5425,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2136,(R Z5810 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6810,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨(R u80 Z1640 80),Z5510,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2279,Z5986,Z2279,Z2279⟩,⟨Z3447,Z6974,Z3447,Z3447⟩⟩,⟨⟨Z899,Z5212,Z899,Z899⟩,⟨Z1822,(R Z5622 u120 120),Z1822,Z1822⟩,⟨Z2485,Z6356,Z2485,Z2485⟩,⟨Z3690,Z7367,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7539,(R u65 Z24 65)⟩,⟨(R Z968 u84 84),Z5242,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1857,(R (R Z5651 u120 120) u127 127),Z1857,Z1857⟩,⟨(R (R Z2585 u54 54) u58 58),Z6420,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z4267,Z7795,Z289⟩,⟨(R u71 Z1165 71),(R Z5349 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6676,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u74 Z484 74),Z4494,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u92 Z1421 92),(R Z5451 u120 120),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2210,(R (R Z5834 u117 117) u127 127),Z2210,Z2210⟩,⟨(R u64 Z3221 64),Z6855,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4724 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5539 u120 120),Z1729,Z1729⟩,⟨Z2336,Z6052,Z2336,Z2336⟩,⟨Z3528,Z7035,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,Z7584,(R u1 Z42 1)⟩,⟨Z1049,(R Z5265 u120 120),Z1049,Z1049⟩,⟨Z1897,(R Z5679 u127 127),Z1897,Z1897⟩,⟨(R Z2635 u52 52),Z6492,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u127 127),Z7833,(R u71 Z318 71)⟩,⟨Z1206,Z5383,Z1206,Z1206⟩,⟨Z2055,(R Z5782 u127 127),Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z6726,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4584,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1495 u94 94),(R Z5477 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2240,(R Z5853 u117 117),Z2240,Z2240⟩,⟨Z3322,Z6878,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z800 80),Z5019,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1758,(R Z5565 u127 127),Z1758,Z1758⟩,⟨Z2401,Z6180,Z2401,Z2401⟩,⟨Z3593,Z7224,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,Z7638,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5287,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5704 u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2706 116),Z6570,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4346,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z5412 u117 117) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),(R Z5798 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z6774,Z3018,Z3018⟩⟩,⟨⟨Z623,(R Z4639 u120 120),Z623,Z623⟩,⟨Z1582,Z5497,Z1582,Z1582⟩,⟨(R u12 Z2257 12),(R (R Z5872 u120 120) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3388,Z6931,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R Z5586 u127 127),Z1797,Z1797⟩,⟨Z2438,Z6248,Z2438,Z2438⟩,⟨Z3645,Z7268,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),Z7715,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5307 u117 117) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5737 u127 127),Z1976,Z1976⟩,⟨(R (R Z2821 u117 117) u120 120),Z6616,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z387,(R Z4412 u120 120),Z387,Z387⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5814 u120 120),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6818,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4679 u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5514,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2289,Z5998,Z2289,Z2289⟩,⟨Z3455,Z6978,Z3455,Z3455⟩⟩,⟨⟨(R Z911 u84 84),(R Z5219 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,(R Z5629 u120 120),Z1829,Z1829⟩,⟨(R u80 Z2498 80),Z6368,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z7507,(R u1 Z7 1)⟩,⟨(R Z916 u84 84),Z5224,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1845,Z5636,Z1845,Z1845⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4219,Z7727,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5314,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5746 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6632,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4456 u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1364 u28 28),Z5434,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2173,(R Z5819 u117 117),Z2173,Z2173⟩,⟨(R u116 (R u92 Z3117 92) 116),Z6830,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4692 u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2294 u76 76),Z6010,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3503,Z7003,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7548,(R u65 Z29 65)⟩,⟨(R u20 Z982 20),Z5248,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u116 Z1863 116),(R Z5660 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2596,Z6440,Z2596,Z2596⟩⟩,⟨⟨Z294,Z4279,Z7808,Z294⟩,⟨(R u71 Z1174 71),(R Z5362 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6700,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4531,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5462,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2222,(R Z5840 u120 120),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6860,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4730 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R Z5550 u127 127),Z1741,Z1741⟩,⟨Z2346,Z6068,Z2346,Z2346⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7607,(R u65 Z65 65)⟩,⟨Z1070,(R Z5274 u120 120),Z1070,Z1070⟩,⟨(R Z1920 u117 117),(R Z5689 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2644 116),Z6506,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5389 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R Z5787 u120 120) u127 127),Z2069,Z2069⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4598,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1554,(R Z5484 u117 117),Z1554,Z1554⟩,⟨Z2245,(R Z5860 u120 120),Z2245,Z2245⟩,⟨Z3337,Z6909,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5034,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1763,Z5575,Z1763,Z1763⟩,⟨Z2409,Z6200,Z2409,Z2409⟩,⟨Z3609,Z7240,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3881,Z7663,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1106,(R Z5295 u120 120),Z1106,Z1106⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6582,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4367 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z5417 u127 127),Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z5803 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6798,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z635,(R Z4648 u127 127),Z635,Z635⟩,⟨(R Z1603 u127 127),(R Z5502 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2263,Z5966,Z2263,Z2263⟩,⟨Z3428,Z6955,Z3428,Z3428⟩⟩,⟨⟨Z864,Z5199,Z864,Z864⟩,⟨Z1814,Z5602,Z1814,Z1814⟩,⟨(R Z2451 u127 127),Z6272,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,Z7284,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z7514,(R u1 Z17 1)⟩,⟨Z954,(R Z5232 u120 120),Z954,Z954⟩,⟨Z1849,(R Z5642 u127 127),Z1849,Z1849⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z259,(R Z4243 u120 120),Z7772,Z259⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6644,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1370 92),Z5438,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2189,(R Z5827 u127 127),Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z6835,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4707 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1703 65),Z5527,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6018,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,Z7016,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7561,(R u65 Z33 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5257 u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1876,(R Z5669 u120 120),Z1876,Z1876⟩,⟨Z2605,Z6460,Z2605,Z2605⟩⟩,⟨⟨Z298,Z4286,Z7814,Z298⟩,⟨(R u20 Z1183 20),(R Z5372 u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2041,(R Z5773 u127 127),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6718,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4551 u127 127),Z493,Z493⟩,⟨Z1447,(R Z5470 u120 120),Z1447,Z1447⟩,⟨Z2230,(R Z5844 u120 120),Z2230,Z2230⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6865,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,Z5557,Z1749,Z1749⟩,⟨(R u126 Z2384 126),Z6084,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,Z7210,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3837,Z7614,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1075 u117 117),Z5279,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,(R Z5695 u120 120),Z1924,Z1924⟩,⟨(R u116 Z2648 116),Z6514,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4331,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5400 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),Z5791,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4609 u120 120),Z599,Z599⟩,⟨Z1572,Z5488,Z1572,Z1572⟩,⟨Z2250,(R Z5864 u117 117),Z2250,Z2250⟩,⟨Z3376,Z6914,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5579,Z1779,Z1779⟩,⟨Z2426,Z6212,Z2426,Z2426⟩,⟨Z3620,Z7245,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4079,Z7704,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1114,(R Z5299 u117 117),Z1114,Z1114⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z6600,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4391,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5422,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5807 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6802,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R Z4663 u120 120),Z647,Z647⟩,⟨(R u64 Z1615 64),(R (R Z5507 u120 120) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2273,Z5978,Z2273,Z2273⟩,⟨Z3443,Z6968,Z3443,Z3443⟩⟩,⟨⟨Z882,Z5208,Z882,Z882⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨Z2459,Z6292,Z2459,Z2459⟩,⟨Z3675,Z7316,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7521,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z5237,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R (R Z5647 u117 117) u120 120),Z1853,Z1853⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6406,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z270,Z4254,Z7787,Z270⟩,⟨(R u71 Z1158 71),Z5345,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5755,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6660,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z473 74),Z4483,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u92 Z1376 92),(R Z5442 u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2200,(R Z5831 u127 127),Z2200,Z2200⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6850,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4720 u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5534,Z1723,Z1723⟩,⟨Z2325,Z6036,Z2325,Z2325⟩,⟨Z3524,Z7023,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z7581,(R u1 Z38 1)⟩,⟨Z1044,Z5261,Z1044,Z1044⟩,⟨Z1893,Z5673,Z1893,Z1893⟩,⟨Z2630,Z6476,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z310 7),(R Z4303 u120 120),Z7824,(R u7 Z310 7)⟩,⟨Z1197,Z5380,Z1197,Z1197⟩,⟨Z2052,(R Z5779 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6723,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,Z4567,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5474,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2237,(R Z5850 u120 120),Z2237,Z2237⟩,⟨Z3318,Z6874,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z794 80),(R Z4965 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1754,(R Z5562 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2391 126),Z6100,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,Z7216,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,Z7627,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z1937,(R Z5701 u127 127),Z1937,Z1937⟩,⟨(R u116 Z2694 116),Z6524,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z5406,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5795 u127 127),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6765,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,(R Z4619 u127 127),Z615,Z615⟩,⟨Z1579,Z5492,Z1579,Z1579⟩,⟨Z2254,(R (R Z5869 u117 117) u120 120),Z2254,Z2254⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z5054 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5583 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2431,Z6232,Z2431,Z2431⟩,⟨Z3641,Z7262,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4095,Z7709,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5304 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R Z5734 u117 117),Z1973,Z1973⟩,⟨(R u126 Z2815 126),Z6608,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4408 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u92 (R u74 Z1317 74) 92),Z5426,(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5811 u117 117) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6811,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R Z4670 u127 127),Z652,Z652⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5511,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨Z2280,Z5988,Z2280,Z2280⟩,⟨Z3451,Z6975,Z3451,Z3451⟩⟩,⟨⟨Z908,Z5213,Z908,Z908⟩,⟨Z1823,(R Z5624 u127 127),Z1823,Z1823⟩,⟨(R u80 Z2487 80),Z6358,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3691,Z7384,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7541,(R u65 Z25 65)⟩,⟨Z969,(R Z5244 u120 120),Z969,Z969⟩,⟨(R u116 Z1858 116),(R Z5652 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6424,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z290,Z4271,Z7798,Z290⟩,⟨(R u71 Z1167 71),(R Z5351 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5760 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2886 64),Z6680,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4503 u120 120),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u92 Z1424 92),Z5452,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2212,(R Z5835 u120 120),Z2212,Z2212⟩,⟨Z3231,Z6856,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4725 u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3530,Z7174,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,Z7601,(R u1 Z45 1)⟩,⟨Z1050,Z5266,Z1050,Z1050⟩,⟨Z1899,Z5680,Z1899,Z1899⟩,⟨(R Z2637 u52 52),Z6498,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4312 u127 127),Z7834,(R u71 Z319 71)⟩,⟨Z1210,Z5384,Z1210,Z1210⟩,⟨Z2057,(R (R Z5783 u117 117) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2954 121),Z6727,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4587 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5478 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2241,(R Z5854 u120 120),Z2241,Z2241⟩,⟨Z3323,Z6880,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z804 80),Z5023,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1759,(R Z5569 u120 120),Z1759,Z1759⟩,⟨Z2402,Z6184,Z2402,Z2402⟩,⟨Z3594,Z7227,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,Z7639,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5288 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5705 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6572,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4358 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5413 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z5799 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6793,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z625,(R Z4640 u120 120),Z625,Z625⟩,⟨Z1590,(R Z5498 u127 127),Z1590,Z1590⟩,⟨(R u12 Z2258 12),Z5954,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,Z6948,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),Z5194,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨Z2440,Z6252,Z2440,Z2440⟩,⟨Z3647,Z7274,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4190,Z7717,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5308 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R Z5740 u120 120),Z1977,Z1977⟩,⟨Z2825,Z6618,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5430 u127 127),Z1352,Z1352⟩,⟨(R u74 Z2166 74),(R (R Z5815 u120 120) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3069 u127 127),Z6821,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4683 u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5515,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2290 u76 76),Z6000,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3456,Z6983,Z3456,Z3456⟩⟩,⟨⟨(R Z912 u84 84),Z5220,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R Z2501 u128 128),Z6370,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3710,Z7496,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7508,(R u1 Z11 1)⟩,⟨Z917,Z5227,Z917,Z917⟩,⟨Z1846,(R Z5637 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2535 121),Z6382,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4228,Z7729,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5315,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6634,Z2836,Z2836⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4458 u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u74 Z2177 74),(R Z5820 u120 120),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6831,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4698 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1698 65),Z5521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2295,Z6012,Z2295,Z2295⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7551,(R u65 Z30 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5249,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u116 Z1864 116),Z5661,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2598 116),Z6448,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z295,Z4280,Z7809,Z295⟩,⟨(R u71 Z1175 71),Z5364,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z5770 u117 117),Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4539 u117 117),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z5463 u127 127),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨Z2223,Z5841,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6862,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4731 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5551,Z1743,Z1743⟩,⟨(R u126 Z2377 126),Z6074,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3830,Z7608,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1072 u117 117),Z5275,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5690 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2645 116),Z6508,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4322,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5390,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,(R Z5788 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6753,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28),Z4599,(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z569 u10 10) 12) u16 16) u28 28)⟩,⟨Z1557,(R Z5485 u120 120),Z1557,Z1557⟩,⟨(R u12 Z2246 12),(R (R Z5861 u120 120) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5046 u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1764,(R Z5576 u127 127),Z1764,Z1764⟩,⟨Z2413,Z6204,Z2413,Z2413⟩,⟨Z3610,Z7241,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4055,Z7699,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z361 71),Z4383,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5419,Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5804 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),Z6799,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z641,Z4650,Z641,Z641⟩,⟨(R Z1604 u127 127),(R Z5504 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2269,Z5968,Z2269,Z2269⟩,⟨Z3433,Z6958,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z875 20),(R Z5205 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R Z2452 u127 127),Z6276,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3668,Z7307,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7515,(R u1 Z18 1)⟩,⟨Z956,Z5233,Z956,Z956⟩,⟨(R u116 Z1850 116),(R Z5643 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,(R Z4244 u120 120),Z7778,Z267⟩,⟨(R u7 Z1146 7),(R Z5324 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5752 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6650,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1372 92),(R Z5439 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2194,(R Z5828 u117 117),Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6838,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,(R (R Z4711 u117 117) u120 120),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5528 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6020,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3515,Z7018,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7563,(R u65 Z34 65)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1879,Z5670,Z1879,Z1879⟩,⟨Z2611,Z6464,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z304 7),Z4288,Z7818,(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),Z5373,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2042,(R Z5776 u120 120),Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6719,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4555,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1459,Z5471,Z1459,Z1459⟩,⟨Z2232,(R Z5846 u127 127),Z2232,Z2232⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6866,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4953,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5558 u127 127),Z1750,Z1750⟩,⟨(R u126 Z2386 126),Z6088,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,Z7211,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3839,Z7620,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨Z1925,(R Z5697 u127 127),Z1925,Z1925⟩,⟨(R u116 Z2649 116),Z6516,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),(R Z5792 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),Z6759,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z602,(R Z4611 u120 120),Z602,Z602⟩,⟨Z1574,Z5489,Z1574,Z1574⟩,⟨(R u12 Z2251 12),(R Z5866 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3378,Z6916,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R Z5050 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5580 u127 127),Z1787,Z1787⟩,⟨Z2427,Z6214,Z2427,Z2427⟩,⟨Z3632,Z7258,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4083,Z7705,(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z5300 u120 120),Z1115,Z1115⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R (R Z2741 u54 54) u61 61),Z6602,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4392,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5423,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5808 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z6805,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,(R Z4664 u120 120),Z649,Z649⟩,⟨(R u92 Z1637 92),(R Z5508 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2274,Z5980,Z2274,Z2274⟩,⟨Z3445,Z6970,Z3445,Z3445⟩⟩,⟨⟨Z895,Z5209,Z895,Z895⟩,⟨Z1819,(R Z5614 u120 120),Z1819,Z1819⟩,⟨(R u64 Z2462 64),Z6350,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3677,Z7334,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7535,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z5238,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),(R (R Z5649 u117 117) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6408,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z271,Z4260,Z7791,Z271⟩,⟨(R u71 Z1161 71),Z5346,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5756,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6664,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z476 74),Z4486,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨Z2206,(R (R Z5832 u117 117) u120 120),Z2206,Z2206⟩,⟨(R u64 Z3219 64),Z6851,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4722 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5537,Z1724,Z1724⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨Z3525,Z7024,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z7582,(R u1 Z39 1)⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨Z1894,(R Z5677 u120 120),Z1894,Z1894⟩,⟨Z2632,Z6480,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),(R Z4304 u120 120),Z7827,(R u7 Z315 7)⟩,⟨(R u20 Z1199 20),(R Z5381 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2053,(R Z5780 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2950 121),Z6724,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z535,Z4570,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5475,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2238,(R (R Z5851 u120 120) u127 127),Z2238,Z2238⟩,⟨Z3319,Z6875,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z798 80),Z4977,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1755,(R Z5563 u120 120),Z1755,Z1755⟩,⟨(R u126 Z2393 126),Z6172,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,Z7222,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7634,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5284 u127 127),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5702 u117 117) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2695 116),Z6530,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),(R Z5407 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6771,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨Z1580,(R Z5493 u127 127),Z1580,Z1580⟩,⟨(R u12 Z2255 12),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3385,Z6925,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5055 u120 120) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1793,(R Z5584 u120 120),Z1793,Z1793⟩,⟨Z2432,Z6240,Z2432,Z2432⟩,⟨Z3642,Z7266,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4111 u120 120),Z7713,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5305,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R Z5735 u120 120),Z1974,Z1974⟩,⟨(R u126 Z2816 126),Z6610,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4409 u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u74 Z1322 74),(R Z5427 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5812 u117 117),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6813,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),(R Z4671 u127 127),(R (R (R Z674 u10 10) u16 16) u46 46),(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨Z1659,Z5512,Z1659,Z1659⟩,⟨Z2282,Z5994,Z2282,Z2282⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨Z909,Z5214,Z909,Z909⟩,⟨Z1825,Z5626,Z1825,Z1825⟩,⟨(R u80 Z2489 80),Z6360,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3696,Z7489,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,Z7542,(R u65 Z26 65)⟩,⟨(R u20 Z971 20),Z5245,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u116 Z1860 116),Z5653,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2587 116),Z6428,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z291,Z4272,Z7799,Z291⟩,⟨(R u71 Z1169 71),Z5352,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2887 64),Z6686,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u74 Z486 74),Z4515,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u92 Z1427 92),(R Z5453 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2216,(R (R Z5836 u120 120) u127 127),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6857,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4726 u120 120) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1735,(R Z5541 u127 127),Z1735,Z1735⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨Z3531,Z7179,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7602,(R u65 Z62 65)⟩,⟨Z1051,(R Z5267 u127 127),Z1051,Z1051⟩,⟨Z1902,(R Z5683 u117 117),Z1902,Z1902⟩,⟨(R u116 Z2640 116),Z6500,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4313,Z7843,(R u71 Z320 71)⟩,⟨Z1222,Z5385,Z1222,Z1222⟩,⟨Z2058,(R Z5784 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z6728,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4591,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1497 u94 94),Z5479,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨Z3325,Z6903,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5024,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1760,(R Z5571 u127 127),Z1760,Z1760⟩,⟨Z2403,Z6188,Z2403,Z2403⟩,⟨Z3595,Z7234,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,Z7656,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5290,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,(R (R Z5706 u120 120) u127 127),Z1951,Z1951⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6574,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4359 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5414 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5800,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6794,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4644,Z629,Z629⟩,⟨Z1591,(R Z5499 u117 117),Z1591,Z1591⟩,⟨(R u12 Z2260 12),Z5956,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3422,Z6950,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),Z5195,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5589,Z1805,Z1805⟩,⟨(R Z2448 u127 127),Z6260,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,Z7720,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5310 u120 120),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5742 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z6620,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z404 1),(R Z4418 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨Z2167,(R Z5816 u127 127),Z2167,Z2167⟩,⟨Z3071,Z6824,Z3071,Z3071⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z4684 u120 120),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5516,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2291 u76 76),Z6002,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3458,Z6988,Z3458,Z3458⟩⟩,⟨⟨(R Z913 u84 84),(R Z5221 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z5631 u127 127),Z1833,Z1833⟩,⟨Z2507,Z6374,Z2507,Z2507⟩,⟨Z3712,Z7497,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38026 ok38026)
