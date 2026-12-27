import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37314 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 855774095059959844) (lf 90117)) (node (lf 125355869642884) (lf 1026915279751708700) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 126457528238156) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500738601) (lf 828743704692031500) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900799099506311300) (lf 1143997877296545816) (lf 855780690787549232) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 1008900880973791272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1103492969312894996) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 87970862891028) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 139647305891892) (lf 999913472794493008) (lf 1204243)) (node (lf 12752142502) (lf 136350985551916) (lf 12752142502) (lf 12752142502)) (node (lf 121510733439179) (lf 134703462531140) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 111061412429846) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069837) (lf 83566373699608) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445602264933595545776) (lf 8412697184591615311930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345375905) (lf 738665110243147784) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 792723705108496420) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3260783) (lf 7453277330577507614758) (lf 1204359)) (node (lf 57727112241161) (lf 918836583665713180) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221763) (lf 9371972933313251541088) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 738678309214519308) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000834017446539126980612) (lf 125351036682247) (lf 936845485422542896) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 16442982488) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410180968632) (lf 7674593213570546450452) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1946329093) (lf 12886007872) (lf 1946329093) (lf 1946329093)) (node (lf 855787295844221082) (lf 12885426228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869853) (lf 6051162634893771505672) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 114361557975062) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 10200973336) (lf 14966579355) (lf 14966579355)) (node (lf 4899512387) (lf 109964048269376) (lf 4899512387) (lf 4899512387)) (node (lf 1859779) (lf 7010528434717234380808) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 96767761383472) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 936839987327434790) (lf 2483134469)) (node (lf 11611234467) (lf 1008916274136809500) (lf 11611234467) (lf 11611234467)) (node (lf 59928551661581) (lf 630578722877046792) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 7453277316283856453644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 125353654517800) (lf 111063023157322) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 15301640232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241804309) (lf 134701315031078) (lf 6241804309) (lf 6241804309)) (node (lf 1941693) (lf 101165002588180) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 15033491552) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 1035947767908483124) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451407) (lf 7674512142180183867400) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 891800697484918810) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 8265060162915189489688) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 125357211287616) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074085041039229092) (lf 101164197281800) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293511) (lf 936859783905542218) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 112159246352395) (lf 7674755355251759988778) (lf 1122439)) (node (lf 11068262641749675245580) (lf 1035951066443415580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 792714901499068436) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 105557411659787) (lf 936857579513495620) (lf 3288473613)) (node (lf 1466515) (lf 8412580083304722071596) (lf 1466515) (lf 1466515)) (node (lf 8120967257) (lf 1103492971191943216) (lf 8120967257) (lf 8120967257)) (node (lf 17249067257) (lf 8191264177221939052564) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751483038) (lf 17046683700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14967070879) (lf 7674539163777948139528) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 909828290133966874) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 9372062965723380514840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 125357748158536) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 909801897425715208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 765702102512386084) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7674737337554715590692) (lf 155659)) (node (lf 88859811084653856798556166) (lf 102258474123292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557309112518) (lf 9372062994310682837068) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835916005) (lf 7453151215494289850380) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 106507) (lf 9328558108) (lf 909823886718697520) (lf 106507)) (node (lf 8707709976289488437388) (lf 1144008871808172072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1103509461987557396) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 87970863054868) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 918836583665713204) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 134703462678598) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 792723697592205334) (lf 3211529) (lf 3211529))) (node (node (lf 1279072873654419468) (lf 774702702281457688) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9445602263833815416992) (lf 8412724206189379584058) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 738665111585325064) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424565) (lf 1044925284241702948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3482023) (lf 101166210383910) (lf 1335435)) (node (lf 57727649128457) (lf 12482723868) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698504387) (lf 139653010145376) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248810) (lf 936836692819181580) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 774698310208405636) (lf 229387) (lf 909831590682116158) (lf 774698310208405636)) (node (lf 11745452199) (lf 1008918473160097832) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1103478676735262756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007725) (lf 7453250299084138692628) (lf 1007725) (lf 1007725))) (node (node (lf 83572884127876) (lf 1008916276754251848) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559227) (lf 1008916274136809524) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 7305541231908302716936) (lf 761933) (lf 761933)) (node (lf 3326223) (lf 999903577189629974) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954585) (lf 7527109335172172431384) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899512325) (lf 112163071557696) (lf 4899512325) (lf 4899512325)) (node (lf 59930430971973) (lf 828759097586614280) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 12349341784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 909818390100131878) (lf 4630814725)) (node (lf 12550758563) (lf 981896874993221660) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323595) (lf 1103472077786349576) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291535) (lf 1044936278015803404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 1138728) (lf 1044949475108126800) (lf 1302667)) (node (lf 106114751766673) (lf 17046683688) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531274456747098180) (lf 134701315194918) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 69826438225983) (lf 855765298966937620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853262868) (lf 15301927012) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200686117051) (lf 1026943867054456884) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913288357932668928030) (lf 87970057207816) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293467) (lf 6493992588950267789338) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 9150566928849641881624) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 8265060189303468556360) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7674701293364533772296) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 1071967772726902858) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 83571943735320) (lf 8781559999676346351658) (lf 22541666230281)) (node (lf 103915728511147) (lf 1035953265466703900) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 747674512212148236) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 81369766215700) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 119856096297012) (lf 114355115524164) (lf 5436219409)) (node (lf 169328347856932) (lf 8412634126500250615852) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901657) (lf 1103512762401538096) (lf 8120901657) (lf 8120901657)) (node (lf 17249018049) (lf 8781587009179482718228) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 83565568294936) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 8265006138411358617658) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 792721504474628104) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 855768597501820954) (lf 3195179) (lf 3195179))) (node (node (lf 29140078370853) (lf 105557411561500) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 139651399532616) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166999206) (lf 8191291192222633558024) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342681) (lf 7305703376888051138596) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 936838888352776228) (lf 548883)) (node (lf 15503515811) (lf 119852807651356) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249747592) (lf 9150593986731289870426) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 8559955859918876213260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155211) (lf 105557411463179) (lf 7453376415266868084784) (lf 1155211)) (node (lf 4228259887) (lf 123151745187880) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 134701985955862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264484952) (lf 828752501322055700) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 12482723892) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867162) (lf 134704133767248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 101166210138134) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 94568200896536) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 828753600028393480) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 909818394931970086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375481) (lf 101166210547750) (lf 1597603)) (node (lf 1400875) (lf 918839882200645660) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 136354743648356) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 7453223273088327909388) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 9060122664) (lf 114361557975108) (lf 253969)) (node (lf 16040452263) (lf 1144026463994478632) (lf 16040452263) (lf 16040452263)) (node (lf 679955) (lf 1103490771363348516) (lf 679955) (lf 679955)) (node (lf 2105589) (lf 7010555462912068419604) (lf 2105589) (lf 2105589))) (node (node (lf 10000416900) (lf 981896878281670732) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 1144024264971190324) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 720657313366704136) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 936859778536783894) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454617) (lf 9371783742546483036184) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 13134568226422340206628) (lf 7453277314084833198088) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195205) (lf 104464342777918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 7453277332776530870314) (lf 10000375941)) (node (lf 26941055131661) (lf 1117004865827602460) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298815690) (lf 1103486371437723656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114718439) (lf 909804096448970764) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433735) (lf 900814492802809900) (lf 104459510775870) (lf 1433735)) (node (lf 105564995960976) (lf 918828887084269612) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531274456746983444) (lf 1103490771766001706) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 14093884496544365527102) (lf 81369766592532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715631349909) (lf 1144039659006836836) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 1144037459110920244) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 101164196741128) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8265123239698251857992) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365607) (lf 936823494653018120) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 1044957170078908510) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760533807327459983364) (lf 837753097467133963) (lf 1071950177185234986) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 15435874332) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 87970863341588) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7453178241490100633620) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 125353654517812) (lf 127550328864836) (lf 14026940557)) (node (lf 12819308723) (lf 119858310889516) (lf 12819308723) (lf 12819308723)) (node (lf 66526426767385) (lf 134704134553680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 855768595756695574) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 864774695634042904) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 8265042167208377647162) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 936836692550746120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326251) (lf 909811793030365210) (lf 3326251) (lf 3326251))) (node (node (lf 55528894341157) (lf 125351036780572) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 9371927886321861476428) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1071931485487562760) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 828755801064947750) (lf 1138821)) (node (lf 22542605918217) (lf 426012) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 139652607492186) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136355080093896) (lf 6272586616372495335436) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 119852807454731) (lf 909823887658270768) (lf 1155085)) (node (lf 7449468971) (lf 864793387331960872) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 134701181567012) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 8560027921910960783380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3556941843) (lf 981890281211904064) (lf 3556941843) (lf 3556941843)) (node (lf 105015911276699) (lf 918839882200645684) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1103509466953613406) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 96761587040278) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 981868287690702872) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 747672310840082440) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 93469226500138) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 7453340380972290916390) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 1035933474257109020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710733) (lf 9372063008604333998182) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639370194458083372) (lf 747674509863337996) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 647199) (lf 105562176487464) (lf 936857586492899398) (lf 647199)) (node (lf 35737416622121) (lf 1144034160575987752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 1103509463061299236) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 8560081965106489327636) (lf 2007277) (lf 2007277))) (node (node (lf 1252013892092182534) (lf 14630871130) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956063) (lf 13690830900) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408153) (lf 127550328864790) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079192) (lf 8265042148516679974936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 101164197117960) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 10738139204) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3506559) (lf 7453340383171314171946) (lf 73735)) (node (lf 26941055082509) (lf 14630469660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1103496267042521096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 1044912086343942156) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695919) (lf 11543830572) (lf 909831584239665214) (lf 1695919)) (node (lf 3557187619) (lf 1116987273641361452) (lf 3557187619) (lf 3557187619)) (node (lf 1720518) (lf 134702523875376) (lf 1720518) (lf 1720518)) (node (lf 140754603065566) (lf 891794095985967124) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 101165808427156) (lf 1117019160754192486) (lf 101165808427156) (lf 101165808427156)) (node (lf 140200551866543) (lf 15435874356) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 720660611901636616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 828759098794573850) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 9371972893730832941080) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 123158724870216) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 7674737322161552801800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342673) (lf 747687704002871332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187370117) (lf 10201653272) (lf 909828291610361904) (lf 110511187370117)) (node (lf 103915728511117) (lf 1144050653250650140) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 792714906532446228) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 765699907515662356) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 425995) (lf 8191291228506517274698) (lf 11879587985)) (node (lf 104465954128038) (lf 125355869110316) (lf 104465954128038) (lf 104465954128038)) (node (lf 104576584825608357357961290) (lf 1103490773108179006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 90170691190806) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621706) (lf 10200776728) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 112162668904506) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490641) (lf 6272631650169745866760) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 999883785980543002) (lf 3506477) (lf 3506477))) (node (node (lf 94569074278532) (lf 94561490010140) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 9371954907919625748556) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 6051198665889813790732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293535) (lf 936849888569327652) (lf 3293535) (lf 3293535)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 891802890871013412) (lf 155653)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9371981929517390020684) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731139051561) (lf 7010429357724455305228) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 900803497552822404) (lf 94560953008139) (lf 7453340386469849055280) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 1026915279751708712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 1103496267847827476) (lf 16040714439) (lf 16040714439)) (node (lf 134155586912434) (lf 891800697082265620) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1543675923) (lf 864793387331960843) (lf 1044949469739286608) (lf 1543675923)) (node (lf 12953526425) (lf 139649520484396) (lf 12953526425) (lf 12953526425)) (node (lf 121510733439131) (lf 16442392644) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 114359947362326) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873654468628) (lf 837753097467265048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564942032) (lf 7305649318299359805448) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 891802896910827556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3285391) (lf 792724799788285990) (lf 1335431)) (node (lf 26940786647049) (lf 981886979388424220) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 126458870415456) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 87970326020108) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017453136196747268) (lf 125351036682251) (lf 999895880608448560) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 134705744969832) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 747678907909849108) (lf 1040507) (lf 1040507))) (node (node (lf 3557007381) (lf 12885426187) (lf 3557007381) (lf 3557007381)) (node (lf 855787295844155546) (lf 1116998268757737524) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794717) (lf 6124949611188743929864) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 12348751894) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 1116976278525083672) (lf 14966841503) (lf 14966841503)) (node (lf 6778560579) (lf 9150485886046581620800) (lf 6778560579) (lf 6778560579)) (node (lf 1859747) (lf 7305676339897124077576) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 108864000491590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 91265371242534) (lf 4630618117)) (node (lf 12550774955) (lf 1026930672914726940) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 1103463281693196296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 792710506137124876) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 126452897726504) (lf 999910180299456586) (lf 1302673)) (node (lf 11215841098488869093392) (lf 1117018059967332392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241853509) (lf 1103490771497566246) (lf 6241853509) (lf 6241853509)) (node (lf 1810621) (lf 1044936278552674324) (lf 1810621) (lf 1810621))) (node (node (lf 48929945346069) (lf 15033171979) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 14630469684) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451359) (lf 666607517547266056) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 909815095994433562) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 8412634115505134338072) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 126456722931776) (lf 13490512067) (lf 13490512067)) (node (lf 1099005867797004452) (lf 1044936277747367944) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 111061412544586) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 83571943637016) (lf 909820589123387434) (lf 1368199)) (node (lf 11068532857727317475340) (lf 15033171996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 666609718919331852) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 101165002047508) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 105562444922932) (lf 108857557303364) (lf 5435957261)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 6510288921) (lf 1103496269726875696) (lf 6510288921) (lf 6510288921)) (node (lf 17249067233) (lf 936830092259754004) (lf 17249067233) (lf 17249067233))) (node (node (lf 50029859676187) (lf 17046757502) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581121) (lf 1144050653250650164) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 693629115311538184) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 936849887898239002) (lf 3408169) (lf 3408169))) (node (node (lf 1351717) (lf 94560953106460) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 8191264170624869285896) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 828759099465662500) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 891802892078989348) (lf 286731)) (node (lf 10847144907794660253702) (lf 105557411659804) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114362699792520) (lf 8412724223781565628506) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108608659657) (lf 7674512144379207122956) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 221195) (lf 102263641554972) (lf 936845484885573680) (lf 221195)) (node (lf 1433647) (lf 105557411659816) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1044916485665652756) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 1044923084413141012) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1035930178205564986) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261784) (lf 981886979388424244) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 1103503967784779846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 909817289648668694) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 7084324427007554584600) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 8560027915313891016712) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473717) (lf 792724804620124198) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3359091) (lf 891813892429758502) (lf 1597579)) (node (lf 10920940892388331929636) (lf 1116994970222805020) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8043708269824413548682) (lf 9372063005305799114848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723052202) (lf 87970326183948) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 918813498284261508) (lf 139646432673803) (lf 936853188446388286) (lf 918813498284261508)) (node (lf 12819226795) (lf 1026932871938015272) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 792723702625468452) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007709) (lf 7674611227969055965204) (lf 1007709) (lf 1007709))) (node (node (lf 83572884127876) (lf 13422878792) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 1026930672914726964) (lf 12685107373) (lf 12685107373)) (node (lf 761885) (lf 7453115184498247565320) (lf 761885) (lf 761885)) (node (lf 3227925) (lf 111055641018390) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 8264979098121896673304) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778626117) (lf 9150503900445091135552) (lf 6778626117) (lf 6778626117)) (node (lf 57731139018789) (lf 7010555456314998652936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 127555698163816) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 999890383050309670) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 1008918473160097820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1103473177297993736) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 7453340366678639755276) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 136348770959400) (lf 1071971072872398928) (lf 1433739)) (node (lf 864788446912544912) (lf 1144050653250650152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531274456747098132) (lf 1103509463195516966) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 14093884496544902529118) (lf 891794094777991188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056275853262856) (lf 15301640203) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575599) (lf 1035951066443415604) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357382577569822) (lf 738665108095549448) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375389) (lf 7453223280784909303834) (lf 3375389) (lf 3375389))) (node (node (lf 3422871587) (lf 9371927857734559154200) (lf 3422871587) (lf 3422871587)) (node (lf 15503794375) (lf 8412634141893413404744) (lf 15503794375) (lf 15503794375)) (node (lf 61029942616135) (lf 855758701897170952) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 114359947427920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 774702708119928856) (lf 936842186887659562) (lf 40134926016521)) (node (lf 97318390292621) (lf 15301640220) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1103475376589717516) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 720660612706942996) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 123154362794036) (lf 999913472794427460) (lf 9731940489)) (node (lf 169328347856916) (lf 112161729380396) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769417) (lf 16443179076) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 999880487445659668) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 774702701744455704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369008) (lf 8486367067296275890234) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 101165808287752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 8191210137324945391642) (lf 3244331) (lf 3244331))) (node (node (lf 55528357437477) (lf 112155286634524) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 9372062992111659581512) (lf 48933703852101) (lf 48933703852101)) (node (lf 1044962122311188646) (lf 8560226073697495678984) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3359067) (lf 7453277329477995986980) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 999889283538681892) (lf 548899)) (node (lf 15503581351) (lf 123151745187868) (lf 15503581351) (lf 15503581351)) (node (lf 127557309112456) (lf 125358956118106) (lf 127557309112456) (lf 127557309112456)) (node (lf 136355080093924) (lf 8781316788803793485836) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1269899) (lf 105562444922908) (lf 7674737344151785357360) (lf 1269899)) (node (lf 7449485359) (lf 426024) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 16442392598) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 7453223277486374420500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 945853788618653843) (lf 1144016568389681159) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11585104751532957909018) (lf 1116994970222805044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253801626) (lf 1103509466014089296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 909818389160312854) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 9371720692151699734552) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 91270203244582) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 981890277923356700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 139653278580836) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 738667310608580620) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 3489988619) (lf 12348751940) (lf 385041)) (node (lf 16040583343) (lf 1008926169741606952) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1103492970386636836) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 7453277320681902964756) (lf 2105581) (lf 2105581))) (node (node (lf 10201768068) (lf 1008918473160097803) (lf 10201768068) (lf 10201768068)) (node (lf 35738356244527) (lf 1008918473160097844) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 6051198663690790535176) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 111056580591638) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 105563317338136) (lf 123708011454609) (lf 123708011454609)) (node (lf 43435608825923) (lf 9150566950839874437184) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134550210374361710628) (lf 7674638242969750470664) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227973) (lf 108862389141572) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 792726998811541546) (lf 11074117765)) (node (lf 59926672416811) (lf 1144026463994478620) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989769868) (lf 134699301765128) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911055) (lf 8560199054298754662412) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 1008900883859898412) (lf 7674737351848366751806) (lf 1695879)) (node (lf 105564995944592) (lf 1008900880973856812) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005383) (lf 1103492970789290026) (lf 14967005383) (lf 14967005383)) (node (lf 141304358887615) (lf 999880487445495828) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715094446217) (lf 15436144742) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325103) (lf 15301640244) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 74771354271752) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 747682206444732442) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 119860189937736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 74772696825864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 900803497418096664) (lf 855785096081817648) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1144040757645852700) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1103472078591655956) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 693635712381304852) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 126453166161972) (lf 936857580050448454) (lf 10805715081)) (node (lf 12416606375) (lf 8412724198492798189612) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449987383320) (lf 16443179096) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195139) (lf 909811792090447894) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 900803493189877784) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 109963645616186) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098192) (lf 87970057748488) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 8560199061995336056858) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 327708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 8412724216084984234060) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 666609712141336588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 101166076166180) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 7453250308979743342630) (lf 1204357)) (node (lf 57727112241189) (lf 136347495333916) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500821782538) (lf 9372063002007264231514) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136355080077512) (lf 693631312992616460) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217805837) (lf 119856096296988) (lf 8191264192615101841456) (lf 42334217805837)) (node (lf 4228243495) (lf 1008908577555300392) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 134701986873392) (lf 114912724066449) (lf 114912724066449)) (node (lf 140754200461544) (lf 6494001592850987663380) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 29139004497941) (lf 1008911876090232843) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 981890277923356724) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321755) (lf 1103512766159634536) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 909823886718533654) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 1008889885857579032) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 139650460008506) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 8191102041038283653128) (lf 1892579) (lf 1892579)) (node (lf 3211583) (lf 101166882226224) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 855775194571587622) (lf 2483101701)) (node (lf 102816082665643) (lf 12885426204) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 139654620758136) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941733) (lf 7453250294686092181516) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 105562444922920) (lf 108863999901766) (lf 647215)) (node (lf 35737416605737) (lf 1026943867054456872) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1103512761596231716) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 855785094202769428) (lf 2007261) (lf 2007261))) (node (node (lf 1252017190694215686) (lf 1117012563415990362) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11732417495893935505438) (lf 1117004865827602484) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825498701915) (lf 666607516205088776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 130849266401302) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079184) (lf 8412616101106624823320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736542807803314182) (lf 123158187999296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497681061) (lf 891813890416492552) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211591) (lf 909835987118014534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3539327) (lf 855777393594843178) (lf 188423)) (node (lf 59926672416805) (lf 1117012562409111580) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298815628) (lf 134699301928968) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773452495) (lf 1071933684510818316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 11543085067) (lf 936853182003937342) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 1144008871808237612) (lf 3557187603) (lf 3557187603)) (node (lf 1818822) (lf 1103486374122078256) (lf 1818822) (lf 1818822)) (node (lf 140754603065534) (lf 8560181044298291658772) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 101165338624136) (lf 1144040758518464614) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200551866527) (lf 1117019159478976564) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 6051225685288554807304) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 792718201376342042) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 126454038577176) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 891787498916200456) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375445) (lf 8560036937906308562980) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187435657) (lf 10200743947) (lf 936849889374634032) (lf 110511187435657)) (node (lf 130304007577741) (lf 837764092583575592) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 134702523645972) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 792721505279934484) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1138740) (lf 999910174259609674) (lf 14027071633)) (node (lf 12752191666) (lf 9150611975841031946284) (lf 12752191666) (lf 12752191666)) (node (lf 104576584825608357357961242) (lf 1103492972131467326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 91270202834966) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 1116976278524887064) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115288670369) (lf 9150503897146556252218) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 6493992579054663139336) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 1044919782925336602) (lf 3522861) (lf 3522861))) (node (node (lf 125355869642914) (lf 918828887084204060) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 125358016593996) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 6124985642184786214924) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 101166076330020) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 936838887815807012) (lf 286725)) (node (lf 56627600613411) (lf 1116987273641295900) (lf 56627600613411) (lf 56627600613411)) (node (lf 128106595147913) (lf 136353133035596) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 666609715228344332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803498022609030) (lf 9060122652) (lf 855780692129726512) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 11543085096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 134700107235348) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 909815095591780372) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 864793392365174842) (lf 1044957166320730200) (lf 1812111379)) (node (lf 16711688377) (lf 864793387331960884) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 134705744511044) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 10738139158) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873654468620) (lf 1026904284635398168) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9445602264933595480224) (lf 9150566947541339553850) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1013431976714698912) (lf 7453223270889304653832) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375413) (lf 909817295420342308) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3309935) (lf 8560081975002093977638) (lf 1597575)) (node (lf 57727649128485) (lf 1008908577555300380) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698520779) (lf 9371981940512506298464) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 891800696545394700) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552868493) (lf 125353654517788) (lf 1044931877553242160) (lf 112711552868493)) (node (lf 12819243183) (lf 12885426216) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 1103473179177041956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 8560036929110215540756) (lf 1007707) (lf 1007707))) (node (node (lf 3556941829) (lf 1116998270033264704) (lf 3556941829) (lf 3556941829)) (node (lf 846779546229620890) (lf 1144019866924613684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 7010393326728413020168) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 909831583300042774) (lf 3260687) (lf 3260687))) (node (node (lf 999903581619609754) (lf 1143997876691959832) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5167980613) (lf 8265060184905422045248) (lf 5167980613) (lf 5167980613)) (node (lf 1876069) (lf 7453250292487068925960) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 111063023747146) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 999890383050145830) (lf 2483200005)) (node (lf 11745452195) (lf 13422362652) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 134699301388296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 909828289194442764) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 126453166161960) (lf 1044946176573243466) (lf 1433745)) (node (lf 11215908654132681310224) (lf 15435874344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241853461) (lf 1103492970520854566) (lf 6241853461) (lf 6241853461)) (node (lf 1153055660864929980) (lf 1071957876316946452) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 48929945346057) (lf 1117015861950873696) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 1117012562409111604) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 8559955857719852957704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 936836693758705690) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 112160387203096) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 136352327729216) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008066820260004) (lf 7305766411889671651336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408201) (lf 999910178688843850) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1630343) (lf 83564762955787) (lf 8191264189316566958122) (lf 1630343)) (node (lf 11068532859376786243596) (lf 1117015860944044060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 909808493555531796) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 112155286732811) (lf 1044943972181000260) (lf 3288473609)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 134701986283568) (lf 8120901705) (lf 8120901705)) (node (lf 17249067201) (lf 8191291198819703324692) (lf 17249067201) (lf 17249067201))) (node (node (lf 50031738724379) (lf 17046683659) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 7379562422871689527354) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 738678308946083848) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 101165405241370) (lf 3457321) (lf 3457321))) (node (node (lf 29139809902627) (lf 3489988636) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745223) (lf 126457259802696) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 8781559980984648679432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 7010555471708161441828) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7674755351953225105444) (lf 548875)) (node (lf 10847144907794593103878) (lf 109955995041820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 8486511200076538052698) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 666609716570521612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 352267) (lf 102258473926667) (lf 96762929381424) (lf 352267)) (node (lf 3288719403) (lf 112155286732840) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1103512760522489876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 6125057704176870785044) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 12482723851) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1008908577555300404) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1103509465343000646) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 90165859352598) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 8264916047727113371672) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9150593969139103825978) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214430625952) (lf 6272640657369000624136) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506485) (lf 101166211137574) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3391859) (lf 909828290939273254) (lf 1335443)) (node (lf 10920940888539839889416) (lf 1144016568389681180) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 129757540335786) (lf 6493992581253686394892) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 918828891447050372) (lf 139647305891868) (lf 108863999754308) (lf 918828891447050372)) (node (lf 16040452267) (lf 13690830888) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103486373316771876) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 765693306419363860) (lf 893021) (lf 893021))) (node (node (lf 10201768082) (lf 13422911560) (lf 10201768082) (lf 10201768082)) (node (lf 12953559213) (lf 13422362676) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 630578720528236552) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 5906137110) (lf 3162391) (lf 3162391))) (node (node (lf 106113677861009) (lf 8412553050711841521688) (lf 106113677861009) (lf 106113677861009)) (node (lf 6778560517) (lf 9371864829330008408128) (lf 6778560517) (lf 6778560517)) (node (lf 59930162274341) (lf 792708305771692040) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 891817190561988670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 1044926379995103270) (lf 10000343173)) (node (lf 1417261) (lf 1026932871938015260) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1103478674856214536) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648386740299874350) (lf 855760900920426508) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695883) (lf 139647305891880) (lf 127555697705048) (lf 1695883)) (node (lf 105564995961004) (lf 837764092583641132) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257321074708) (lf 1103478677137915946) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 14093884496544902529086) (lf 909808493555908628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261056275853246472) (lf 15301959780) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17114341567) (lf 15033172020) (lf 17114341567) (lf 17114341567)) (node (lf 15101321435) (lf 747672307484508168) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 738675007189975066) (lf 3391773) (lf 3391773))) (node (node (lf 6644097059) (lf 8412724187497681911832) (lf 6644097059) (lf 6644097059)) (node (lf 13893165251) (lf 112163608428616) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616103) (lf 891787497708224520) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 1044949473497514064) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 83571943833624) (lf 999892582073565226) (lf 40134926082057)) (node (lf 103915460059301) (lf 1117018059967332380) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 1103478675124649996) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 6493947549655459119124) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 123154631229492) (lf 1044949469739221060) (lf 10805715085)) (node (lf 1387137825643986964) (lf 9150503889449974857772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 134703463465030) (lf 53332287234073) (lf 53332287234073)) (node (lf 1157564758855778496) (lf 1044916484390453268) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 85232590831888008332066826) (lf 83566373601304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421857) (lf 105565599039546) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 87970057584648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 7453376403172240179226) (lf 3260715) (lf 3260715))) (node (node (lf 55528894308389) (lf 119852807553052) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 8265123241897275113548) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166769830) (lf 999873890375893000) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391835) (lf 7674638258362913259556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 1044925280483475492) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 125351036878876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 909804095509020684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1400971) (lf 112155286536203) (lf 891809489148756016) (lf 1400971)) (node (lf 3154468903) (lf 136347495333928) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 134705744510998) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 7674584206371291693076) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 1144016569262653498) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 1144016568389681204) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 990912328639266970) (lf 134705744511064) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 909820588183601174) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 837753097467363352) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 9371972912422530613306) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 747672309497905160) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 891806195445710890) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1044936279760633894) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1008911876090232860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 136354877866086) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 828753600296828940) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 9328558120) (lf 127555697705028) (lf 647185)) (node (lf 8781505959783715651750) (lf 14630469672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 134701180977188) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 7674638249566820237332) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 13690830859) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 1026932871938015284) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160135155916) (lf 6124985639985762959368) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293463) (lf 999913472794427414) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745617040) (lf 9371810764144247308312) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56629748359235) (lf 9371927879724791709760) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568224772871192612) (lf 792708307113869320) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293509) (lf 111061412429892) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 909828291207708714) (lf 11074183301)) (node (lf 24741897609229) (lf 1008926169741606940) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 1103490769484300296) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 8191291194421656813580) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 891817185730150462) (lf 1433759)) (node (lf 1466419) (lf 1026915279751774252) (lf 1466419) (lf 1466419)) (node (lf 14899888326) (lf 134701583630378) (lf 14899888326) (lf 14899888326)) (node (lf 141304358756543) (lf 1044916484390289428) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 101715631349897) (lf 15435874315) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325087) (lf 1117018059967332404) (lf 12819325087) (lf 12819325087)) (node (lf 17114603743) (lf 909801896485765128) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 7453250302382673575962) (lf 3178789) (lf 3178789))) (node (node (lf 15235063971) (lf 9371954879332323426328) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 999873890375729160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869319544422404) (lf 981868290710913048) (lf 101166881472560) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 16643981340) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1103473178103300116) (lf 14027448519) (lf 14027448519)) (node (lf 13651140118577370775602) (lf 738678309751390228) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456905) (lf 425991) (lf 8560226107782356140102) (lf 11879456905)) (node (lf 12819308711) (lf 123156845821996) (lf 12819308711) (lf 12819308711)) (node (lf 1794139) (lf 134705745166440) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 84668301131798) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 981868287690506264) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 8043699252721969889338) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 1044923083607834632) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440941) (lf 936833390794637338) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565667) (lf 136347495235612) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 891813892295540772) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 765703202024013862) (lf 1335429)) (node (lf 26940786663433) (lf 139646432870428) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 125359358771296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960171) (lf 7453178237092054122508) (lf 16040960171) (lf 16040960171))) (node (node (lf 80999653353768227677749252) (lf 123151744991239) (lf 8560199074089963962416) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 12482723880) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 134703463268422) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200461496) (lf 828753600833699860) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1946361877) (lf 1026926277485690944) (lf 1946361877) (lf 1946361877)) (node (lf 102816351084699) (lf 1008911876090232884) (lf 102816351084699) (lf 102816351084699)) (node (lf 761947) (lf 5460866824533992112136) (lf 761947) (lf 761947)) (node (lf 3326221) (lf 96762929217558) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 1026904284635496472) (lf 14966595743) (lf 14966595743)) (node (lf 1017928978064261315) (lf 9372062984415078187066) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007363) (lf 8560036922513145774088) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 891809493980594224) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 891803990382641190) (lf 4630585349)) (node (lf 11745468587) (lf 1116998268757737500) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 134705744666728) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 765688908372852748) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 1044943977549987910) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 15033172008) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973368901) (lf 1103478676869480486) (lf 5973368901) (lf 5973368901)) (node (lf 2007229) (lf 909828289731313684) (lf 2007229) (lf 2007229))) (node (node (lf 1252017190627065862) (lf 1026943867054456843) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 96114251527134608856825886) (lf 1144026463994478644) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034719) (lf 7305577260705321746440) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490073) (lf 738678310154043418) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624741008) (lf 109961363914776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106405347334) (lf 9150593972437638709312) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307766132901) (lf 909828288926007304) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 936857584882286662) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 83571943604235) (lf 909820588183814186) (lf 319495)) (node (lf 59926672416781) (lf 1144034160575987740) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1103509461182251016) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 87970862514196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 102258474123275) (lf 999903577189843006) (lf 1187857)) (node (lf 1532083) (lf 8412553061706957799468) (lf 1532083) (lf 1532083)) (node (lf 14899888326) (lf 134701986119728) (lf 14899888326) (lf 14899888326)) (node (lf 140754602934462) (lf 7674755343157132083220) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 101165808427144) (lf 16644104312) (lf 101165808427144) (lf 101165808427144)) (node (lf 17114325167) (lf 1144040757645852724) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 6125012661583527231496) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7453277323980437848090) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 8560181037701221892104) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 6494019616045590200356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 684626317392527492) (lf 10201686040) (lf 101166881636400) (lf 684626317392527492)) (node (lf 103915460010125) (lf 864785690750451752) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 101165808386068) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 139646432870407) (lf 1044946171204403274) (lf 14027202705)) (node (lf 12349489318) (lf 9371972904725949218860) (lf 12349489318) (lf 12349489318)) (node (lf 104576584816600607743361050) (lf 134702925807678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 12349341718) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1143997876691763224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 9371864826031473524794) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 828752500516749320) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 1071941381092212762) (lf 3178801) (lf 3178801))) (node (node (lf 125355399856260) (lf 981879282806915100) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 9150611993433217990732) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 6272559594774731063308) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342687) (lf 1044936279626416164) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 90165859614756) (lf 548869)) (node (lf 10846892702916925472774) (lf 1144008871808172060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128107132035209) (lf 139651667968076) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 7305577262904345001996) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3489890315) (lf 891809487940780080) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1116987273641295912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1103503964429336596) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 936836693356052500) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 900822189384204346) (lf 1071984262045827160) (lf 1812127763)) (node (lf 16711622809) (lf 900822184887795764) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 134706147213380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 127554087092246) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 10200875032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933327044768) (lf 9371927876426256826426) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 7674584199774221926408) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391797) (lf 90170691616804) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3342703) (lf 855785095410728998) (lf 1204363)) (node (lf 57727112224777) (lf 1026922976333217820) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698537163) (lf 136354475212896) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248842) (lf 909815095054909452) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112711552835717) (lf 1105948) (lf 1071953475720118320) (lf 112711552835717)) (node (lf 16040468655) (lf 13422362664) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1103475378200330276) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 828755799856988180) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 1144019867797536832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855786745484361882) (lf 981894675969933364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321693) (lf 630578719186059272) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 104459510726678) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910169) (lf 7379535382582227583000) (lf 106113677910169) (lf 106113677910169)) (node (lf 6778593349) (lf 8412634137495366893632) (lf 6778593349) (lf 6778593349)) (node (lf 59930162520101) (lf 765686709349597192) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 114361558630480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 7674755353052736733222) (lf 4630683653)) (node (lf 12550791339) (lf 1117002666804314140) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 134700912934920) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 101164465717260) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 1105960) (lf 114361558040656) (lf 1695889)) (node (lf 106114751783085) (lf 16643981352) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973254165) (lf 1103496269055787046) (lf 5973254165) (lf 5973254165)) (node (lf 2089087) (lf 7453340371076686266388) (lf 2089087) (lf 2089087))) (node (node (lf 48929945329673) (lf 1035953267949748324) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 1144034160575987764) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357932669026334) (lf 8781316786604770230280) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3277083) (lf 87971265708058) (lf 3277083) (lf 3277083))) (node (node (lf 6644080675) (lf 119856968712216) (lf 6644080675) (lf 6644080675)) (node (lf 13893181639) (lf 139650862661696) (lf 13893181639) (lf 13893181639)) (node (lf 1099008067021611172) (lf 7453340364479616499720) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162443) (lf 1044946174962630730) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 83572212072472) (lf 8560199070791429079082) (lf 1122313)) (node (lf 97318390292645) (lf 1144037459110920220) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1103473177566429196) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 936830091722407956) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 119852807651339) (lf 111056580591684) (lf 5435957257)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 1103509463866605616) (lf 5973286937) (lf 5973286937)) (node (lf 17249018081) (lf 8560226080294565445652) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1144050654123114616) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369022) (lf 7527136375461634375738) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 747685508200841224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 7453340374375221149722) (lf 3162411) (lf 3162411))) (node (node (lf 55528088969251) (lf 102258474024988) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166964745) (lf 136352864600136) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166999238) (lf 936823495189987336) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3277145) (lf 792723698934480932) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 909817290588504100) (lf 286739)) (node (lf 11745419427) (lf 112155286732828) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 123159932829786) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 8191020978444014092300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 614411) (lf 102263909990428) (lf 999895880608284720) (lf 614411)) (node (lf 3288719399) (lf 119852807651368) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 134701180551190) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 12483387450) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1026922976333217844) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867210) (lf 1103512763877933126) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 792724797103849494) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 8412490000317058220056) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9371954898024021098554) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 6494001586253917896712) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 891803996422455334) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3252619) (lf 936849888703545382) (lf 1597587)) (node (lf 10920940892388331913224) (lf 900825483422728220) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921925) (lf 9371981942711529554020) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857051963562) (lf 7305649320498383061004) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 139275) (lf 94567328481320) (lf 111063023042628) (lf 139275)) (node (lf 12819226791) (lf 1117004865827602472) (lf 12819226791) (lf 12819226791)) (node (lf 745555) (lf 134701180813348) (lf 745555) (lf 745555)) (node (lf 208915397443676) (lf 828759098391920660) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 83572884127876) (lf 1117002668079775816) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565801365676) (lf 1117002666804314164) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305051) (lf 666607513118081032) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 909835981346619414) (lf 3211543) (lf 3211543))) (node (node (lf 123705863905425) (lf 102264782405656) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568226422340206660) (lf 7305703361494888349704) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3547567) (lf 909831589071503422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 828759099868315690) (lf 11074084997)) (node (lf 26941055131685) (lf 13690830876) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 134702523547656) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538181550126) (lf 7674755338759085572108) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 94561490010123) (lf 130854232637528) (lf 1302663)) (node (lf 97318457409680) (lf 864785690750517292) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531274456344330260) (lf 134701583466538) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 14093884496544902398014) (lf 936830091722784788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520954912905) (lf 1117018061242564708) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117039) (lf 1117015860944044084) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 792708304429301768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 828753601236353050) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 9150503904843137646664) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 909801896486141960) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 127554087092312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212269080) (lf 1044928579018358826) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 1144039658134208540) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103509461450686476) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 828747003763834900) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 125351036878859) (lf 122052099637316) (lf 11879456909)) (node (lf 169328347742228) (lf 9371864818334892130348) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 134703731900490) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 1071938082557329428) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 837753097467166744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 909815094786473992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 7674755346455666966554) (lf 3309867) (lf 3309867))) (node (node (lf 55528088969221) (lf 123151745089564) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120437257) (lf 119860458373196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 1044909887320686600) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 792723700276658212) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1071946878650351652) (lf 1106053)) (node (lf 26940786663461) (lf 126450682724380) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 136354072559706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 76971719704588) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 119855827861532) (lf 7674755358550294872112) (lf 1663115)) (node (lf 4228243499) (lf 139646432870440) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1103509462390210586) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307046488) (lf 738671708655091732) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1946329107) (lf 918839886428602432) (lf 1946329107) (lf 1946329107)) (node (lf 11585104749883086422042) (lf 900825483422728244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 134706147213400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 93464394285078) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 864774695634239512) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 126456320278586) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 909820593955225642) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1071957877524906022) (lf 872488965)) (node (lf 10994520702001000833034) (lf 1026926274868150300) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 139653412798566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 102263909990440) (lf 909835988728627270) (lf 253963)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1103503965503078436) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 792714904183635988) (lf 2105533) (lf 2105533))) (node (node (lf 10256524826167014998022) (lf 14630469643) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 1035940071326974004) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 122052099637270) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821472912) (lf 7527172385566955733016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027628456416746422278) (lf 8412724209487914467392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134568226422339960868) (lf 8560081958509419560968) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342661) (lf 114359947362372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3441023) (lf 936849888971980842) (lf 1105927)) (node (lf 59926403964965) (lf 1026940568519524380) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 1103492968507588616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 999876089399148556) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 7674755366246876266558) (lf 1695903)) (node (lf 3959857203) (lf 11543150636) (lf 3959857203) (lf 3959857203)) (node (lf 1818834) (lf 1103509463463952426) (lf 1818834) (lf 1818834)) (node (lf 140203773386943) (lf 7674737328758622568468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87971199090824) (lf 15436177510) (lf 87971199090824) (lf 87971199090824)) (node (lf 17114325179) (lf 1144039658134208564) (lf 17114325179) (lf 17114325179)) (node (lf 15101321375) (lf 74772696449032) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 765696604954247194) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8412724213885960978504) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 1044909887320522760) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 7453232293481722200100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014209030) (lf 1008889888475185176) (lf 891813893100847152) (lf 79791760605869320014209030)) (node (lf 130304007577765) (lf 17046683676) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1103478675661520916) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 747685509006147604) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 1105972) (lf 1044943972181147718) (lf 14026940553)) (node (lf 12819259559) (lf 9371954890327439704108) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 134706147819630) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 999883785980035094) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 1026904284635299864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 8265060181606887161914) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212065) (lf 6125057697579801018376) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457325) (lf 8191291202118238208026) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565637) (lf 139646432772124) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 9150593979034708475980) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498665) (lf 720657313635139596) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 909828290805055524) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 828759099599880230) (lf 1597573)) (node (lf 57727649128487) (lf 864793387331960860) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 9150612004428334268512) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 693631314334793740) (lf 15906463915) (lf 15906463915))) (node (node (lf 81000833945388945089052676) (lf 123151744991243) (lf 8781560002974881234992) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 918839882200645672) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 134703731703882) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905574121656) (lf 7453232284685629177876) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3556974613) (lf 1035933476740448320) (lf 3556974613) (lf 3556974613)) (node (lf 855787295844221098) (lf 1026926274868150324) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241869901) (lf 720652915320127496) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 111063023042582) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1035911484024455192) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181763) (lf 8265042170506912530496) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 909823892490108976) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 909818389160558630) (lf 1409392645)) (node (lf 102815948431523) (lf 1144019866924613660) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162573) (lf 1103458883646619656) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941677) (lf 792710504794947596) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 123154362794024) (lf 936859785516154954) (lf 1187979)) (node (lf 35737416572945) (lf 1035953265466703912) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973368853) (lf 134702523793446) (lf 5973368853) (lf 5973368853)) (node (lf 1941725) (lf 936849887495585812) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 1026943869671735392) (lf 1253401) (lf 1253401)) (node (lf 11732696719620923834398) (lf 1008926169741606964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701855) (lf 7453151213295266594824) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 87971265544218) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453030032) (lf 9150485864056349065240) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736546106338197510) (lf 9371954901322555981888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008067021611234) (lf 936849886690279432) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260743) (lf 108862389289030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 9060024331) (lf 7453376411968333201450) (lf 581639)) (node (lf 59926403915789) (lf 1026943867054456860) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 1103512759717183496) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712428351662) (lf 747678904554274836) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1140957193) (lf 102263909990452) (lf 1044939574134636606) (lf 1140957193)) (node (lf 1466531) (lf 102266124582956) (lf 1466531) (lf 1466531)) (node (lf 6510288969) (lf 1103490772168654896) (lf 6510288969) (lf 6510288969)) (node (lf 140203706269886) (lf 909808494495481876) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 828750302635262088) (lf 16643981323) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325151) (lf 16643981364) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 7453178234893030866952) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 792718202718519322) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 139648178307096) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486529204579442917448) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 7674755336560062316552) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 7453250307880231714852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7379382255801213173892) (lf 1116976279532273688) (lf 1044936280431722544) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 918828887084204072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 134700107071508) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 855771900063236116) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 139646432870411) (lf 1071967769371279434) (lf 7674638256168252833928)) (node (lf 12752191654) (lf 126455380754476) (lf 12752191654) (lf 12752191654)) (node (lf 122610379350171) (lf 1103509464806129726) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 108862389141526) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 774702701744554008) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 8265123232001670463546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 7010501413119470108680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 747687708834709540) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 1008900880973791260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 9371972922318135263308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 7453340379872779288612) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8e06380d9059d4a8610e91c8a53f00dc050529d818e0b4294dd21b0ed54a46072846725211c8e39180bca5331f4c247529789061372391c723243601ca394c72901794a5612682cea527030c06a82cea52308a41f486f780b21bda947c71f01794a3612682c2a5170c3c1a0420184020822416c847105a19d2944c2070ebe1fec39a813ca50f0cc4180528580b2086401d806ea5070c3c19d5281a4361e0293fc05900e247868f08706a4fb016401e83f500e10cfe0c580c301aa1b2419f836305a149ee1018300a393016490287fb0ebe081c00780052391481602c870f0e6a48123cfc8230f3d49e6061927781aa0b4293ac24d059549ce1bd827505a549c6083818d011a0c3c0b5813524df47f43a2526d871a11848ecc015017a4764379526b8ff61dba3d9c82f0f6549a60e882848f871e8c3e1526786de0b42932c7a10ff61d223abc7570179498e029826f24c307440fc47218e4202f292fd23906d549761b78300a4b7486c38b4135820e04d2119c30f046549661528360a4af02341195255a45608ac3b28838a4a70aec1b5525181f20dec91f524f866e0d92926c8550f27211c3c9524b90461db2924c0f905a1491e3ec87a30e3949163b787fb0e35490e06e82d0a48303bc13a82caa47f0a8c168523d812203bc13a91cca47706c42c65239906a1ea291bc5670902136237dc7fb0df548d613a82cea4671a4c918c6af1066211c422522f8f161d964148764a45b191c2f74703895e13a428e8702a4571a2434951cfa39e1daa3f6c8470fd9466e20084a4906b20dc41a47278e4e02f23eec8470fb945b616b82ea8ecf1d9c8b682c08f23466c3c8522985ae0ba2913c0ed2375214642988512345489623c80da8dff03ac37f521d82aa48728d8c1552361486616b9218a44702f48ec8768a44320fc3b3521f905e1d6a90ec37101e606d290dc82f0e151df602e821d0ef904de02d8136a3f7016c8fd521985d2464c189521790a61e4290ac2e92427468434952018ed248041615163809a458a3bec03900dd1c5642087148e0b1df416146cf8e0a1b3a908c7052345481e046805d0392481c11a920f8eb247d64208768a3e3017490347578e3e20fc38946ff812247c237ec7c3017a1bfc39446f18eae1d7c37886fd0e0e1f048fa47bd8e4602f237bc0bd0e3e1c8c37886f70e0e1ef48fad1f500e5483605e83b90e46482e41787bca4131d7c3fd87c0a40f0724104520580de000c09a5203809e4502900c8410efd47fe04b847301b547f64178730a3f702f439191f98dee1cc409e51f788ee13723c1c6fd0f0547d600383b8a37702448dd51f3907e1cb28f8c04b015147be0f68ad6a3db016c8ea407d827e01f28f5c8230e8d47a620284d8a38b47143ab51e7831a04d28f2c2af05f9478e30581fca3c31bc43968136a3bf20fc3ab51dd80c201f23a1c8410e851ee641f87b8a3b702f439186f70f7a0eda8ecc8410e41475e1ba8360a3ab041c8e9c0bd23a31c8c8e7c6f70e6204da8e6c0530151472e39988230eb9472609a806f238f1cb48e2c83f0e0d470e20184d4a3831bf43af51bf809601f2100c75f017a1bf439341fb83f600741004179812605e28dec1c9040d1df605e877d107e1c7a8ddc0510151020e0308082a3731a24366910f0d2146de1529132a36b007c01881f8a3671b34382c8510e0a210e42186aea36303cc03e417d812605f2888c689222146be06b8360a35b0c0c16f82faa327464c3c851ab83b2076c34151a98d0a183434d470389961f8c34a87031075469e293856ea34b05940c151a38d12465a8c5d18b0f2146864198787908e1e1a380c8350e021ea41b2519f856e0d9234ec6850dd20c1434e519da2a600ca8cdc7050f4946663ee88470ffd465e35186ce8f131e241b387010f514656428919390a61e128c8c2eb22ab1abc8aa8788a31f1d3c3efc8370fbd1cf6381873ca31b1fc440287968fd7214c3f5518b90a620c28c4c74f230f20dc3c451858556092a8c1c63d0a62109422844ab906a20dc40044a18942031c255518183a60744192517f83a209b4125517d89a6044a8bdc06101ea01f28bcc10b025144b61c9912ca2ef2fec8bacc050be630028b9d1731bce0f846ed5173a2ca37ac1f28dd8a2e304a401681fca2df0b0c3ab916d907e1df28b5c32b064945a63729167865a1b128b2c3f707be37728b1c06101e6053c03f51618f7e457e4118732a2bb0f4c2ec8682a2b703340698032a2b316dc8abc6af1016455641b8848a2a7074c0ea8682a2a30544094514f960245361958b98a297121406d51498a66115a8a3c67d09ad4516079806102aa01f28a1c53308b506fe06080cf037506e60df80c303712b96572832b16dd4506030840701011a8634286a0a27f1a1434e513d8af644ee23b84a8a2730b4489bc0d5037544d603080f5010144ce07c913186f60b42897c2a70cbd44b604b847b085544ae2c0857f0d8915e62bc85750d8944a623b84a90186159a893c19d036a06dc37585770d8944960ce857b08ee159a891c06108ea100c1e951218d5e0d9442288470f4d447e27c86af0fd6214c421511d83ae092a88dc6930b6220cc404c8471011446629986c4a22f146c27d5115892e127c06d51138d121a8c2f585ef0be2191c888c6930d9a443e418910d90a62142885c11102ed442630284eb0d2d) (ReplayFast.packedGroup 6 0x473e0e4828f255a1d648fa8239061e3d0a8b9c1c9051e45cc6e3821d255a1d648e091f50e1e08d412692271d8e4bec3be517383920a3c8b9821d1abe3554187818f020e08e43b591bfa3fa04f28b9c1c9051e4ab43ac91c123ea08e411a830f049a357c779922701ca064c90281411ce11cc68b987311f3d46e608287468e6345cc3988faea2e7012c8a282fea2e348241dc472d9ea240e480d9021061e0a5c0c7872d1c6e094411b876b23fa3c4c399c10702791cb67a89039203640843998d970e5a3c4a399d0390e6640828b2c19725cd45760ca91ce8ecf0a343b3476f852e1dba3abc0890ead080602e82008d9f1a8c367513980ca457288bc08f25211bc602f86f08e8f0a5c3a3511180ba4b52119c08d0465214e07392a4909f1a8c908484d8d464442425c5f122e5212602a9170908f03e489c484181ea46fa41fc065257920de044929e905f0a54903482b8d4e4862414c05503f1209e35191b8904b0fe48b2407380b201ca037c05900dd01d602c807480e30164038407780b201da27cc6a509f105ae045816a840f017410340a181120282051c089014508d6046823482db022c0b6416f811605ba1ddc05f07750ee602f83b8813b022404e4419811e10621dbc05f076d0efe02f83be877b017c1de420d80ba0832104c05d0411082e02e820a827b016c09e413980b604e209dc05b0275105e04784168837023c20d409f8112027a11cc08d04711b2e35186ca86231a9c18844fd8d4a13f227dc6a509f520663529116862f1a9c18b43158d4e0c52189c6a706251b3635186cc8da31a8c3684237811a08da39dc8370e75202e41b880a900b211c41547cd908e1f323b9c8470ee51d36423874c8deb20bc37a472b905e1caa3e3c83f251d1bbe41f86ee8f5f20fc3e347ad8f5e1eb23ccc7af0f311e3e3d7878e8ef71ebc3bd47538f5e1d4a39fc7af0e7d200e40288028fe320143f847e3900a1f8a3e8c8050fa11d464028750902b20a440a47cf90521f3a406c829101919d642986748f471e8c41347fd8f4620623fdc7a30ff91fa63d187e88fb31e8c3ec47b78f461eda31cc7fb0c71208e3fd8824902f1fec40b47f790461fda3f3c8230fcd1bce42086f28f6321043d846af909e1aba422c84d0d5d20ae42286ae903b212c357481b90921aba33ac82b0ce918e640e86388df3206c31c40158df2005237ac6f500291bce37980148ddf1bbc00a5303861e063c14b833aa55b017495651e7820e016c8f3515180aa4542980c0eb0096477290ec19b2439461604a9184a2f301548bc517f812a45fa89ec0fb227910ae04b842a815b024405645c18d0e170210ac0630429092e04a824aa23b025488e469b8d0a1a6a1e9c06507a501fe030807e810b018404240ab812202aa054c091015116fe34385be8b8f1a1c2e345c38d0e170a2e2c6870b89020603080808d3f1a1434f510b8126442a0bbc09302ed05d6049817482f7024c0bd52ff809e44d2901c0f724054bf637186c48ecf1d9c11a52fb828e436297ccd3f02fe34aa97bc5a100651c2e385882f0f020b123bbc8290eed4bd675e877d81ca1df2227c44f22554bce0768091015602a40da92f30c8a0cb414052f381da024405580a9036e06d4322827d0dd64462978c46308da4184201905ea5df191414052ed84a239123bfce2702fe3a123b7c08d061e08e43b787fb0e361d1c001809c8ed308d43b488410efe0b041b181b4a51309441278e308e8f02340c7830f0e8e05aa8d8d1b11c964a24975cfff009e4ba68a290a8a5130a3c04581c904a208d43b488410efe038410b82c2a363018402591b1215146f602e81c3042e4a223adc1c9011a017414891f91c3a094411a876b105e1d6c8de821725074a0c0278f4aa3f3064c0e4808d00ba0a4418791f88e631ccc398804b1f2e451482a47318e624b8203ec04b01d6018403e52e19e864abe025928380c246c47b0473183920234148830f04721dac4178731009603ac030807d026a3c7c9618f00826b063c02e81348e673d4402580eb00c201f4789810700b6063c80d830f01d60a448e78732a3c3041c0c691cd81ca01748f0877c8f3b022c9704733811a024411c8237038a09348e68fd68e5b4b8c0c780e500b20c3c0468291026a1cb43998731107e208c4178707255e1db43ce823705764a0a957c059011a48143fd876f255e08e2973d1fb027a150439a87a106814b960288128a5c7051482451f9820e08e48fc876aa5c305bc3a3c74704714b7e8e492dd828a418a96dc567249712cc28a4747a4961d1a96cc0fb09491e863fd87a0a5af1ad43618380a5ab0a6c0c7830f237a0d043ad882f0f390e1e83c821d1b790dfe1c386b706fd45ee0c991c88ebf013c8bd4741907e1d0237dc0150df61d7a969c28725a303bc16852cf82aa0bea966c2a3059d4b2e0e781fc8e4b0f2c26c40bd817a1c9441187f70a89488e9118238a59301840278080a56f03cc95b52c7890217ba962c0ed03694b0e0259144a5831c9405e52bf809e4512938c05d24e14af607e847501b54aee07e92b988ee036a3abc75701414ade0aa81b4a56b0a9c16851d180b202f402c91d0a5671ee438352b1885a1292957c00500dd4ab614a91bca5571eec3e4c8410f914aa604a82a101b51c7e02c80bd0e3e20fc3838073000a0802953c0630546036a952c3ef0919)) (q (ReplayFast.packedGroup 6 0x42fc8578105031a42dc227c0e9008e49b215ec0ed033608740e48371057a113c6c2c15103690af61b8819b051a02c415e82350ed647f496281552649113e1b8821d042e4cd40aa8d851a7e35540828e4f089e377a62bc02303f1113e076819b18ae4c7c029844e9c9f063410b821d1b0a4c7c1b8819b00ba0a340468e4f1bca0acc17891e7064a457c1b092c10dae118c6f151638b7a07fa727c05d051a023423291d28ed3066c0da4767891207248b180e50ece1da490c8e268ed31d9c8b184890ed203ec72780e503924cfc90cc2512401393e072828d23c21c1c0378077006e393c1fc8e50a3c3072498b47698ece458c072848903920a3439691e10ed204fc0a88e4504a200dc94d4769833607243b49219267f38540a28e50a43307240cd8769262638528f0c76722c6122490c813f265e094470491e11c294cbe0e4828d046a1dac90d932ea4331cb40cd876722c612240e487691c124ab48e0870f0efa050470a476981ca0a3404682510ed11d9e3b3916324324cee78081451f8548663b3916301ca3c04083818d1f6a00f484150c1861a05aa7e2cfc108ca118c7e486d71f891d9e8b180e509120724046872d033603b490c813f26764304913824d036a0d8c3b350c19d7a051c860533da38a4ab299dc13f26694bd697a8141028e3cca987d21b00e54bd673281451dbd48660cd80e503920a3490c933b00a64c7c99f92f5244e0934987823506c61dac90d807719df03b467790c1089e0fe485f52f5a4324cfc99e91c10e1e4bd299fc151267a4704387932ea67b07241468206a6774ce47fb933902a23a4c8f08f0aa433066c99a9218a65f03943be806f007a3b3290cc1c9051a33bc90c932f1d794ce6072828d049e4c2a99ac0ed2663066c1b881b4a65f1df4993c707262f477c1035163891207241469163262e4cbc99380e11a5639140e4828d257e4a2498d532783920a34998813f01e64c9c999c04f23b94c5e8b1931700fa35ba996d1f90ed54c5e396819b22c604fc03e8c5724324bb669f8d55028637828b1d2ed01c2458c7138d2b262e4afc7225319871a0ee298bc0e104fe4a2472281551321458e97680e901620374244828d22c635bc7e093171f0a4c648f8875d22be4cb47805319a4063f1c2e79318a62f0724146824f046a1dac7d291fd2602054c74293171e01458e06e848922c64ccc0299335266f093405453358e5a12248b180b103920a3411a876b23fa4c946de444f8156113c0dd532598ae066c95e8d3f020a4c92999c1c9051a3614127931aa64b04dc6aa51638e5a066c07480dd00964c948b1814f015648740db8499217d4c96992848903920a3411a876b23fa02c498081551d7a3c7c98bc105026d4bb624481c9051a4c5c976932fa65e389a141ce270efe0a0c74252ed83920a3497693319a564cbe128931aa65b041c09b52f99a564be41418d3ea5db4c9c95f92ed03920a3498dc23526361daa995c2b32653120c06d532783924a249004283807e027213fc2830d8209fa98bc48903924c5c6b79201264b093437f532383f2075431653199f76100c964531789124c5c98c46d385661b4c1b053218fa6123298fc05301da09f4054531981da4c64126824f1b0a014c054531d8c7a1b1298dd21f040d4c660e49201851a480298bc48925864c4c78f5315805a07fa989d2ad2396479a244c4891f2145e64249179025216e4988c10d0d054c3e146808d05821d9c3c08005243601ba986c3f920914c2e0e2803b253708d494d806ea61318fc14253058082071481fc09d248a08d2244c28d0e5a40fc71b825101c24c146cb8037205a122409f81511e263a7c0c6810702fe027438b9307a3fa04da244c3711c6e00dc02c819b011a3c4c0c69049028a479c397915f0e2a1c3496080a100e212240da80fb208d4c169488e9f02fe00fc04e8713244208d40e28fd7257e40b297dc28d038a48069008234a5e71abc973c7ad06cd40fe396819b25ce3a7c81692c31e26365c0a080e50072479c8af870d00e241241f9903ea5cf331495e902ca5cb01bc96fd1c723cd4b56370913ea57b054490c52a58dc6155436c508380de1d6e38391f3026d1cc6961902c8e5b1cb4398875b1eba41447208f9f210607248b98eb3052e0c3c11c876b243e081c94883871b62054410c8feb253f45e4180529181e648460a791bd809a47728b9c17f23711d6e3ad8f970eb645cc7a151b1880a4b228b9c72d03920a3c39891730ed6487c103821f043a085c3b6879f0eb60bfc6b78e271f5e038412893030ede0d8c3bf8fc71f0a054c02688490616183c0415173846a45cc1288e1c8eb71cb43ad8f550e6246c471d47d18fa221128d8d059031e0bfc78a81072362369410e80e1051e063c08391b125be36928d8c28f257e46f47ef475b8e5a0724147873105fe46c47b38e1d1de609443ad82351abe1dac10e91f9a43e4ab28d8c1c9051e45cc3b591fd243e081c10e91f92362371a8fcc21d042e063c8fc87331aa947e695f91f91e1545ce11c8235061e094472547318e5a1cc48418f5d031e41441878297039208e43b591fd0e663c6a398c7310e5a45cc7aa8da501ca08741479210a51f12a422784a4a43301449795211a0b2063c78a91c9027e050475492e5239f0b8418051738e5a1cc48b98faf239e481e10e8d6ea40b08e43cdd1f50f35) (q (ReplayFast.packedGroup 6 0xcf63a082bd067a1c846af80f5054a1e7c168437181ea0dc23cfc36f1ec11c86390879f20f236f23cfc79f1f6a072414a8ecd1f4941462ca85be9d9b0264152836f06e20b2c3bf824d046a49ac38d809d007e010c766479fa0a20a540e490c31c2a3914152836f0f3d0dc60268370a1874a0c83c8f1f012201841528295039201748ea81a32186457494a8234a3ab0a54046805d01b611748ea515d820e4572941c18d1e0141466f28e150096451478f4de586ea0a9414a81c90f3f479c39782cb23ea093411a433d857a0cf4390c0f501f235ba19ec741067a3d9c6af8f43255e387477981930e424a447384721852a072408181370e5e47d411a825525050cf63a082bd067a1c843b7c29503921db67d7830f04721dac8fe81351e011c8614a81c9011a017493690511b8e0c3c0c7876f047209343b5876d23ea487c3cf8721041a45e41a086491bca0a9c1655051852a36c482892eaa4ff0a9c1675051839245cc9389050a4db0a540e4817f2402486690c8ec7009a4ba290cc29503920c3c11c876b23fa04d4828d2911cc9411e85481c90e8e041475e433d857a1d0414a81c920a2486490082950392473482382950392023402e86ff049a08d48fa872105a2072414a86ff049a08d43b6879f04f6411c1b18faf08ba0a54187833d0d8e4876810862aa4331d0414a81c924021d0414a81c9239a0a540e486ff0096093411a876b23fa451485481351e3d481e0c7818d1e4941463a0829503920af482892019b8e0c3c11c876b23fa04d46aa5051852a072482891cda072392a828c2a70dfe09ec3155047831e3eba798c1351e6140e618782391c2a1dac423d1fd02691d067c882bd0e820dd415292488e833e448288d97203640e414b88471c6e037c8e680371ea21d0438380710e26027c04e824d261a411c1ea842d031e016404582bd01f2480406c845d05964b043cf9178a40303e425251cd9ea2211c71b82bd02fe3e4474f80f9205a0dec0a881b501aa44ca8dbc57b037545e61b19302a2971b9436d509da0723ed61528cc586ea0b42423cf9120a2365c15e902d20363d44662837b0b02411c0738847236e40e2423d23d1fae071414b830f04721dac90d8fb48b0303bc42382d30b0215fc13c827b0d893ed691e8fd7007601c47da930d208d1d0618782970e824884841800f0471425e1ba82a52481420e187818f02d53ed61ea80ef198a0dec16882d301b209e47da50519ea20af482890831f21422616e8324a0f30dbc83c5083a05a4a4474f8e3701ea406c1bd92bf1fae07148b9903920f30a9416850518e623e421a3c34701b539060d18e40a043197c7cfc59b0c593d761c683b6891318fc14342bd89120af483c4f1b8b920f4a15ec489057a4152396c4850e593ace14785cd0c953906159914a99c3165431642bd89120af47b04767a1fe11c487d472d8dae113a244c72d0ece12248108ce11f3d36c612a930499c341447ae8e41243a36c406f803721123acc78d818d19c2420c0a2909899c30544670821904423fac84e805522f1422684481472131422614a81c900ba4734110909d1e3605fc082808b031a426401b80df260e1c5c3de809f08ba10b4900909701f64224252520187f249fa81fc03701be40fa8e6c03701be426a8a0c2d70621431621e809e99a703dc8a0448989121d9c3968cd31eaa38747a181c904a2038490e8d5f043a4802669c4890ece1cb415e8e3b1f2e48746d28cd325ba3c52669d21d1b4a08740708f15193f00dc97244899ea2122480d47678e5a327c3b390211b62334c7cf509f8f4e0d9284dd33d00dd42468ef92aca107041c8414cd39eba022c82882950392017467090c51e363acc0c68107028200e46699313043208847f5909d263e42247da847508f2424484f85d3026e472c106508988024244844838d026e457c00a44a388ea128a7dac0ed251d334e076829500ba024484b80e719a601c438387c71f6a1184032909099a7425c1fc90988ecf327c39687672036334c6d2909b1d5243147cb475b8eb64a12862c19b2579426e7aa81051e2a06340a091cc8ecf426c64f90c501da481c86280ed0ecd1ca63e387290e0e1f0c90c47678ece3d0a862d09b193e49b494490c4a5330fe403b5289827e426c64f87671abe3d0c99c81511e964cbc0299336a18b426c64f90c524db087415e8d5ea43301cc00383b6a18b1cb43b393311e8542fe10487610f860eea84dc4891ea1327e64f930102aa3e7a7dac4631f6a068c84d4fb588ba119406d82b3213d327e64f930102aa3e5a729c7c72531327e02582bd228a3d0a227c2b30cbd0e1e8e0820686e3054c8ee42bd89120724146872d0ece085c10e821f057a0dc464f8e271ade3e147d28fc704a20384027823524d61c6c141815322f10dc610f821d042e0724146837125220e1c22782351aaa1dac727c18d020e46fa1b8c28d06e2391475e825101c205fc01f903e86e30a34227823524d61c6c72780e901c20dc46958e312406394a727d21d25f1113e1289289257e34aa1b8cddf257e403215ec21f043a085c0e4805d051a023415e8d6f1f0a3e947e380eb00964c040408153240610147428f011f823ed47dd8105031a113a15ec19b01da393c1b882bd215f04fc0da4e4f81da087c10b81c900ba0a3404683871fee431402592910102480c75e8f1f080a) (ReplayFast.packedGroup 6 0x3e403e879f06ea1da23adc13f0e610cf60c5819b033a371c19e8de28e8f392c6d88ffe8e831d1c71881051b623822398c0f9108d0e561cb83950d050ece3e183b6816702bc0598d9725c63c4a19ec463067902ce15e80b306e240b219ec08d052e0c3c911413581ea46f2059cf91057a02bc09f875f1fae3a7c7a881c501ea1cc471b9173213902be15e8741067a02cc05783b31b4a039c06f8f9720c238ec7aa8135247a3f7a09ac75b02690ed68e28208826b08640e190591e2a04d48e58206876702bc7cb8741067a037405783b31c76038c830876d057a3ed41da476da0aa4afc0aa8fdf010a086c2039066876b02bc7aa833d01661d0478a9059026a1cd48e0820703863f7c95f82fe876702bc9619054815f0cf405880b30e820af40e483b301be02bc7a18e1d22ba1db41da8e708edb45747798103255a472c09b40af867a0ecc06f80b301ba1d0415e80af1c4e1db47258de51c291db60e490388eb70dd42c0c2a51d2502be19e83b301ce02cc06e8741057a02bc2c0876d0eb601441ba819b244e36148f0827904ea3fdc383803b19de01d22c0c21919f6489c13a8ff7196640341bd85808edb02bc19e8741039202cc3b68e6583920ed6913824d263502be19e83b3057a0ed40574cfba47a3e121dac0e7076a1d6e7e08fa50e430a941b78e92876b03747da40af867a0ecc0738741039202bc059805d057a1c847d78e851f820c3c082803904721dac90d921f0dea48f41c58f85043201d48f883d5076a17244178fba8e430ecc3a0833d01660af4390821921864752390c33d0766039c05780b30e820af4390875b1d7a041401c90a90392017418782390ed6486c90f86f500ea47c41c583d5076a172441790b68dff072418786fe8eb702cc0738721015e1d6c08280391cca0dec67d85809ccb072402e830f04721dac90d91fd243e1bd403a813523e20e2c1ea83b50b923cbc417c47507a51d6e9898e648e43072486b830f04721dac8fe8f3087670cf43a083b31abe03749708e1d01c63dbc7a18f61257e05540428f4b0806101c12a8f6d1ee6173c10d882e87670cf43a082bd07661c847d2872101ba379478f472186de0a9492143b38e820af41d9875b0e423ebc6b7837124e23c7a390c3b3057a1d0419e87210edf4a446de475b8e820cf41d980b3022a1d6c3b7472181660dc4390475ba4da48643ad8dbc87671d040e4833d01660ecc7668f019d0a04143a38fae9d9b1d0419e80b307663b34823479fa15207243cf4ecd8e82072415e833d01660ecc7668dc7237234fa766c0dd02aa211e1bd927703690ece0e4876d24da1d6c0e483b30e411d6e0e4872125864732390c1c924011bfe99682388767391437f824d046a1dac85488471e3d0cf63a082bd067a0ecc390875b20a9327e25784f88eb71d6c7668ea88eb73c543ad82191fbe0dbc15292411c763d540bf8f0123cd1d6e7aa8f150eb6327c71d4ecd86de3e5c07c8d85833636123adcf15020e06341b782a524821d6c7ef4721867a415419e90590e820ecc15e8ecd04323f7c39092831f2d1c867ef923d1c763d54754817f0e423c0601b872f22be1c54386809f00e20e9482e4ecd9eaa41640c7829b23923c52662c17f1d524a447cb4721826a3c521d9c33d057a369482a80f507660b4407a82a70c5618fc16943b386f63e5a19ec741057a072414a833d07660a943908cc51c3a00dc7b0836f1d263c6c038870724423d9a749c0fd05a1331639082a5198a08647a58f6106de4902662c7211ec203bc152836f24823d2c152829524ea4c2a390c2a50e423e9407c8cc48e433b340c68f0106de3b340c6872104323c2c15280f9059609340e48295046a1dac90d8e929e173c2c7fb90971f493c2e1b782a524823c2a766c2950392017439082211d9a3f1407c8fa49f8b0a9416883751f493b36766836f054a0234393926b1ecf3d9c11a4ecd9d9a41e27b3c24d05993b3607e80f9018e0a947e38fc11f8a11942308fc91f76177432f47218e420a548f0870700de4c4c01b8e148e430a94390821925a20dbc91e8ff68e430a5439087070392488411a824d1ece40fc7668ebca07f03bc8dd4f678e421c1c14a81c9244208d412680ef054a0dbc165472181de0a9494292d106de48d47fb43b38e423d9c1d981931de50ece19e8721057a1d0481f83b31e853c6e7b783f91ee10ece84d8f6104323d2c70e8037052a072407c837b25060ecc03887072442481c11a43b39c3a00dc7388ef307aa0a540e4808d00ba040c09b872f0e6a457c37991c125820e2c1d9820d08ba3c6c7b6509ba136387281fc0ef1e8640fc10c8f4b24e63d8281fd0910e0e4a1481f515d843240fe91e8f4a86ef0ddc3624f2b8dc6155436e47218e820af439080f90edd3b1e92d809e8e430cf43a0872104320a540e482bd22ba3cac7ff90a91c963ebc1bd903f1d8e4a0e0a8929ea07f05fc81f9207849a0b4a795c741052a072418782390ed647f409a921b057a0cf4390821922ba3a4e70a803700e23ccc1f98f2a8f3f1e7c7224e319c6245cc749515da2ba475691e8ffea2bb0a54861c1c9061e08e43b591fd026a48f4785509b806e426a390c2bd0e821c8419e4f258c7a18b2766c03921351e7e8b98ebc8e430a540e4879f1e4a0c3c11c876b24364a140378f0b006e1c823cfd207052a4722390d23d1c29)))) (q (q (ReplayFast.packedGroup 6 0x14ec27c53438c6a07ac15d8264a683025c04a8f9ea67f1ba434d533d8b260f2c2f5533b9036461c17443b5876a01ca99cc60b0b7d416682c856ea66f155426b533583620e22998c4990b194cbe04b80910c7a1162996c7e309914c9632f862ea63f191c36652f78a5e4bda98dc8330f0e45b2989c2eb0f1e20f434a530d8a5a1484498530b8122006404a802903fa0a1a983c091012a0a1413f864325294c162d89303901a1e2a97dc52f036d45568aa9228a5f320cc3c3922891e323c40f481f1118123c645a81eb11e14bde04b80930aa2144a779c52309c2211440d87e31de54bc6271886f895e132a433c867023a048c437486790ce047c44452ed89964bae17592e98f1e1f92971c019005207e2970c03700dd4b7637286dca5830b4413f52bd865a024400c8095005245a46628286a573207440685aea55f0a1494fc0cb017e0b4294dc5930d054a5600c802903f94a3e3538804a513180446452839d9205fc72652778aaa161a939c2d7232149c629d84faa4db00dc038925b106d3c2e785881aa48b3dac264524382fe38aa920c2a903ae085291ac2a32401488e3c3880504be0bba90cc1dd03be1a0a903c7ed0ffe15ba902c08d051a1c9a900c1cf0429478607e84a68ddf01740e186eea3ab051409d51d38ad615228e6c19f063605d28e2c0f9237b066c06d51b986f60b328dbc0f922ff067406d517985420b3a8b9c47509494596150826722bb074412550d781e64cca861c5ff17c942de2fc85f317c121464288830a15f12bc27d50a9a0aa036c0498324a13b38340a28df2a13718bc31e842aa12f1fa4388506980ca136a833c4830db1419607d80ed1c1533be67783bca0bf094482f506180aa04ba82fc09d248a495a82ec18d020e05aa82cc8031089415604a82ab01b5411e896903f8c7a18a281cc103020e37d280dc38f0de61c22806c7a706cd3ffe02d91d29fef09440e492569fbf071412a92569faf0b241968645014a0a127e4c28d038a093c11a4fc788de172c1dc4f6d81b2031c10a801d01010b4e23d8f6c859b0b4c06282cc9f8b461c3d44fc186860b7418f4fb596be3ebe549860116a53e962c885b09f2f15bc40188589f231ba43624133821205d2096c133003604b27c2c60f0d353dce156917e9edf03c425343098dd20c2489f4f6d87260f4a7b5c7e310893d9e29d851b0add3d863ee88090b5e19bc2644f558a5211161d584449ea30cdc18a4f4b8dd6160a7a1c67d0b7d1cc621287309e631e54797d18722d93ca6121916a9e3f16543134f1b86620c8278ac531084a143a789c7ef1e171f7c2654f018d121a5277bc2ab06c120063ff88010fba3bce41a84cb0cca1a52778c5990b2e00ca70ac5271c293b3625985109d530cac3624de38a3a378a74fd23906cd3a1609181869ce30cc41b34e65a42e1d2a725c2430c51391635786610d2938ee42182d7242e0c5a71bd2310d2138c6121831e9c4f0b5c18b4e1da4621a5270ac08b011206126f2c7ef106a1a526f1c4af09f9377e02e87c1241647043de800b0411371e04880ed01b536f600d81f89b631b0436184509b4b14c428a4d8580aa07f26aacd85031a35526c2cd851de206547b54d858326063c0cb8ef69adf03ec8db4d558322063c7944cfb877233be959807299c3067407d92b88e2747cc3894cc58d0e07f2659c03d01ca08a41fa80729083166c313479f81c210dc02187568f3b00f41ee83b9256601c23bfc04b01551dbe2ae876d8966143a3b4c64508b1162e284910a8b0b162c35a85848eb7064c09b4731896614bc2a6850e8dff042415ec19902e904d60718043087a0282059c63b19c102be0ba81790222143a03ec24f25f501a615e80af00d2406c78a807d25ba369203ecf97027e0184059906100fa038c4208e3a816704fc7aa90550ebe3f7c82e804901ea1db40e1808b00ba0dc47da8ea9010a4164082840708060a6c833905f0b9e0e3437d820880fb04fc7aa906120aa03d4030808b00ba4b0c8a28e3b1f6a006401a8cc5010a416482e829b031e10f404f87130f8e1174978846520ca41a40ce873080d302bc15e80b300fa04d403480e701be1d6c7e08fa51e861bfc3908fae8dff0a5437f475ba5ea4cfc14a8e64826b1d6c7a1875b00fa02cc05782bd0ed21dbc6de807d01ba04d4057476f86e235ba3b4c1c91ade3e9409f806101ba21043bf90791e011d6e3b4876f015e1d6c15e474781fa0b3a19ec03b00e501f619e80af267601f23a0c5a325ed1cc615380da867b01f4057833d1de605147b8433d857a02bc059833d01f249dc07c90ae867b0a540e4837506f633bc854428381aa06d203ec33d1ade0af4057807d016504d609f91bc80fb01f409f813480fb3d0c09f875f052a0724141807d0efe32ca141c13f0ebe03d403088410efe1d043a382a506de0b2c126823524d61c6c141433d81660a540e480af027e0af407c833d0e624a446af8cfb036a0a540e4805d011a062c0cd819d1b8e35546f1830f020e45943ce4731a5da1e7c09f87311ec11e7e09f80f90e6236140da81b903361e7c02580ab093201fa6c2c37526021e7a19ec2bd01f202cc14a81c900ba02bc09f87692522357c6ef833d036a33ee1ba8dc719df0c3c9029178996739146d88ff6908f15542c14769857a02bc3ad8dbd057a02bc3ad8f61057a02bc059875b027e) (ReplayFast.packedGroup 6 0x3e3c0e4829501be022402b92570ed649ac37a871b106e0e7e1cf8fb28ddf07340328eff0206018c7c7811527ee4edc06780210efa0a3c383922123e61d6c7d686ef10c238947a091cd02ea3e541868ff690c307349fb8065022a4edc0318f8f0efa1c3c3c1828f043a03940608017251a02a2377c0651dfe040c08a93b700c63e3c3be87070e121c54072803900ae3edc7de8fb3074a0e8404f93f91c4a3e549318f830dde023c430844b1f753ede032848707de3eda9fec53108ad315e00b8c56a7ef019403081cd27ee376a9fdc26f01514fe604681c90de54fde0308065098e37329e4c3e127914fd612c80a0a7e715149f8c7fb0e6d351e69a85d31a8d4fbe3ee84cc86fb4ea41bbc37d06ed4fb60e18206a7d719f426e53e98f1e0bba9f3c68109b94f969f28dbb07e642b29f2c3e707b236e29f1c53720d14f8634991a105d5000e072821d051e1f1c7ff8707000601ba9efc3e507e237329eed3dd21c60ff487253dd87e60fd487b53db87ba0fa41f390f0a7b30f9c1f183e922054f5e0ae8128a3e30a548f853d390a248aa6eecddd07b2375a0e6d3d303994f5632886daa7a7008400b8130a7a3034406082ce90df14744374fb79f660f8c7db53cf84323fe29e6c3d50c353b6633382ea9d973b2c1fc83fb21ed3b2e87983fd21e907360308065039a34f476c83f31d9507360e683dd07ce3b420e6c061039a0f6469d41cd80c2350a0e5c1cd039619d29e5c7bf2416457c3de8009026d4f261ed8dd0a78f164c2e053c18cfa13626dbcdb71b394ef630d86190b2617129ddc29b23914ee63c382eea7270f549c94f419e8205fc71253b780ca3bfc0a08e82a7671a2436553b18dfa0efa9d7c33723454e8e1c88416a3db06348f6539790664a063c382e8a2d307b49144d59a6361a5a68fcd311a3e05fc6ac4fcb8f1245b2781c5230add3bee009800519f51ec61d787b10e1123ae38387b9076d21ce321916890d307f432186c48ae31a744398efb0ae221a406780c1037a03449df821d05a23e82434c0cf018206f4010801710d23c140a088ea9df721cc2b880cf0182018434e81bd1ae535c608f8d4291d704bc7444873a0d20c1c9d84571918e1a742b88487019e0304032806300c2005c0118f03037a21cc47584111df607b430781fd1ae23dfa781c061060e06fc0ae48eb90da138c4754efb890e019403084110c1e25226b8c1ed0182034416880611ae235ec7848fe3028a0c1c43c4d71819e0304030821d1afa0c1c494c1bd1ac91e761c6879c8ae34ecc18385709187019426c48bf842e08646da48b9a6060ba243bd281058521ce49488728ae315c443c487390ee137c43948b181a6033c03293ae8ae3033c9dd80c1037a15c445893b91172018401080171ae235249db8143025e4e8a45cc063028a3bec7818221276e3c1a458c065277e22c47e58fbf276e3f3c9cb85cf0442230a458c0611ae515c69dd80cf018206f40308017004607f49de93c11f0e35cc0318219117e22e445885711e0a1ffc40381410f0e1eb417593c586ce0b5494353c1819e03040de93bd002e008c0fe80d100c200849dc93c1025e0b449e18d330286352a9e1c21d028e3a3a9e0c0d10182018401080170432085c09782d11a9f353c0a18d36a77b005c01093bf025e4ef29dfc0631f254ede06980c1276d4ef60318061277a35340a38e5ea77b018c0308145028634d29ddc305276524a627384e312514ee627188bea76f183c25453b58b3617aa9d9d0692763034c0678065227e1b849d7c5670966136277ece7d02823bf29d6c7ad10b536de10b8db6a757087c6bd53a981a2030416853a786924e961948384a6c74d849b153a380c601847458e77044234c29d0ceb91a6e088474d539fa5d245b29cec35727370b741805399843a08647f1539780ca018c9cac5930bd54e4e06980c109514e46031834d05fd4e3e1ca9122a38f471c09d46f18de208229c6c2dd27170cac1905389871a0f641db538783864e1614e820881770ee405d8208a7071234987d30f0fad4e0602580eb00fd4dfe3d987caa3d7456c1e9505f89060f4a3a4c59b0c5d1c662f092008a130a4c07087bc82d714240be400f861e094438c816b0006003c82f47198e9247ac93587190466001404e537d89ee05ba82fc28d20bd1cce0c68732a6f7016c0ca8726a6f303b4054439b896a0e6c34153778a1644b23b7c295041904f60c9813c883b14c420e876ea6eb03ac0404771846a1dc43d1864a92af3a7c34b45898d164a942c4895726e30d5c79549578ca22e5a2c4c68b26e629c479592a505661a2c9b9895706be254c32b80db266e30549b583310aaa1b8c33386650cc2059418987970f321d443f886af09fa18c420a937526e2162460053758d1614cc9b88c00a6e719449524589893a16246e39148a6e310e40c2536f836612742c4536d81f6161a9b5d369266f12cc99b53698a3a14ac52c4fc186523f029b3d3670246047c4bb5367933a047450a536580c206c40ab536390c6048c4365361823a047c442535f80c6085401480daa6bb0ca4362535b8d161a428b3c6eb22cd4d660268082a6af185434d53558ce20bb29a9c6650cce4bb29a8c34d25b94d3e259850f05a613729a6c19b20a94d2e34486909ee716540598f730c4d4d262128458a673164c99c53478b2a08f431453458a36)) (q (ReplayFast.packedGroup 6 0x48ca2c54998a52148c2958a4aa92f014c055548f901e20443c787e3291e0bb2a4ac4e128b1524e2398582a8b34d4ca2c5491896613721b4c7530f5a0cac8b5831f02c20cc40c2836901320adc142548f8ce6133aa46c7e309a146868d08690a917078c1744ecd82c23b32a44c1ed1f49521e2f98692a90b1e343c787e30d5e19ac267548386ae1b72a40d415099d4b9e973885aa11305dc844547f85ba51f61aa831ea8f745aca3cc31f033e05da55fd1570b6117e630285f9157d51dea258694a8eb0b549cb4f91865a3e42a39c6e10db951c607b8080a8df138434b449b8936036aa36c6850dce1b12a35c4b5006551a615b836a8dbf0d5c36f54678dca1b62a32c12328bd45068c99140a8c71a9c939518b866e48ac8c59140a8c31f8c407545fa2da46849154c8d82ca3d9242bcc8d10ad517625b8032a8b713842728bd8a8b31a54a0bc8330f0e1f74a0b54578ce6132aa2ac0fb09514e5e9cb8696a5bb0d2496e54298d4650a2a29c8330d2d3b66402881b1066461c76c8692a8a3048c1774f6b9ed6133aa27c35505f55136091811f12f9512e9dc8832909712dc341482590962092a24c4b709b9511e091811f12e1511633e8112a88712dc08954418a764f4aa1fcfc506d5394e0748e529bcb1a246f2543d823a1c0aa1dc01f03f950e60cc83849f231a147c844ab89561a5aa1bce27232648a2a1ac8510d2950ce0e885c4a8630344019542f8932160aa16c1f70b89323641a922a990f048c53a4c7d990e31f43648c8ca857066406d5429900a20cc9155427866e20aaa12c6a3100a20cc9a54be389be13845f1542390661a42a10c4d125d20bbaa0fc4df283b048c744541b821204c2a0cc4710ead505e26594158ce60baa71dc6a71c75504e35186891c3948c69188696a7f3137c2708b2e9347138427189a2a707039c9c1400f8522003a9fac4b309ad14260448508a3a7118c8e9528b852e4a2a942c0f925093cb60cc8f2c9c4b18fc712404180824fd29eec05d27f14f261f493c8a7b74f6c9ee52f18a3a4bc27b9c6c11ee54df60c8937ca69314c49a450c38be6430a862c0e3218945ce07e9172a38b0a948e252778dc649da119c2970465105e22f84169f0706847c141cd83420732a08c2a722654d1e31f9346a65f14cc99752cd81ea4b32a07c0f1015535be0ce8d6e906f037c41b53d18dca4f4278fc63b1e3d05ae0d0816a9adb176c6b6540d8dc21a6aa05c6e7227d4dd602593748b1706842c554098dc21b6a88ec2a92239501e31d894b11f218fc46d81f1011218c404688db04c61de43a8808b0112061445454058ba61bc2a01c08b011a389aa00c48527ff0ab406d53f783e2098a9f1c6090d354f661a486daa7a30d3436d53b78bee07ac31a8fa4a72717dc0f58635270b08b47d288090ec54bee016801b03f94a360168327235612cc0bb528586f606ea941c395105d426e84d8628a4eb1a0417e4efb871a0eea378cefb0de1490e24281a30dae159a3b7c1c90edd4736259855f09a946962af8ecca2f71b8c36e510f80aa04c2877c51d0a5614a452450b7a5063da24b9c97309ca25ea7fbd2431e8d3ef64eb83ab13893b2e07e80f90b09212e765884a9f7703d416848259d9637ac4128dee96572cac0918a429d974f647654bdf97c642dc5ef416b822205aa7dbd1cb02753ece0e1829b040d1dfe075877e826706840994fad8a4246927d1c59f0065105e1c7842f082d3e762ee905e9f2b0b3415082869f1f01241f685ab075d3e0e23e850b0acd285631e85a10846189a4f1c9e3142a27e40f68a00942b07a40f58a1493c7278c4f881f113c93cb697d81769dff00e4072806e9c4b090c1404d6d8cee19f46a9d1ab054608524a2c3eb087a038c230938924161f5c271848c910306dc8b381b490eb18cc2d7485d8b2217cc3498833101220b435485ae813f174c9c2405780ae027c42e83e707ba3cb242ec0611aae0f646a947db8a3a12bc264444d8d96443c34a439f8e021a5a0e6c50b02ed072e33c84dc80af027c1cf83e707ba0f8c8748945039a0e7c0a0809f07ba00e41f38103022a018c0308057089a055c42e93e31ada15542a6888110ea12bc351851d09921f6c3f584f909f6119c1c8818d026e1cbc39b86f30f860efc34681cb1f2535b604f83e707ba43ba2b8d3e30ae125161ea80d3018212a41cf809f07c60f741f390e8873f027c0308e2507be0f646e88e25013e35b41cf806509b614dc2b884df09ca25126b6c3d900c235b2712c0611ae6027c030844d1bce0f5c6e9486186d615cc40187aa8e371a0418046ef819e03040da436f82061d6a04fc09f27ee01941b7844da7260e7e2bd906886fb0874147917a86df0dbc1fc83f321c10dbe87183ef21e50cee0c993ba84f70fd4680409fa7ee07340328fa30dde3e7404f827b0182005c055427ba7a209ec0328c9d06fa11341b7409f80ca3bfc08180631f1e04549db803900ae389404480df06761c6c38b809d013e093462b8f83250a070c384839f0de51c6e0328eff020604549db91fd0eb63eb4390836f9f660fbc7de433b80ca389406f8eff0206018c7c78115276e00e406880cf018200847a08175061a0dbc7d6819305361d6c8e4873504321e847c1833b06c60b2c12682670e363e521b7c021019e05d418680d1018201941b791cd1f2a49d438dc06300ca) (q (ReplayFast.packedGroup 6 0x24c2007c0e1001d532e28e94ca960f0cdc5835431819650c2afbc67f05f557a60d18360a02f4004af49016abeb16640fa85c096e3462c5b855f3a02a37bc10c904c9dfb3bf46b555f185ae57aaaf7c6a71629234635286a7170d1f8633391968fa3024c04a83248887122c29187e1088619ac3e8486b90d622bc03688d0abdb159c7c18fe183460c8271ecfe1049e096471e4fe19c6609447f055eb866e0c4aaf4c6c92025579e2918572abcb02fc06582caabc756acaa755e1a5b6144aaefc2a1054e18a2862c0432189577633f85beabb7067c0be4dbd805a36f2aecd0491bc2087484c4b7189c213945b855d79d123c140a08d72abab0e6421555d386621e263c482e8aba3370483e821d2061573e17e82fb24cb0abc10a5083820a420c932928aab9b12041e955cb866e0d9a849c4291e3d36ce6d9908b07ba424aae4c3db1bb54e66ad5868284cb18dc1324da99b5235f49cc8fd4ab8f07a491455c58346136aae1c0c501860d82addc3e107f636eaad5c2df2b85441e03180d12b5536a6add8da8a20b441c86f86c92209570e1708032ab830ac410a55bfa0de437c1878f7a889b1a24226400380ba000aadec525091615caaddc223042e3642ad6cce109b541fe6e1907f043a40d25f5c4b72b592f765ee8beaab73135c26d84b507a52ef616b9396974756e45d184df177956e627284e1173d2fae5f584df18552f7627284e117b956de19b8310ab6b047c7444da9a03e4e646d4531182164c42ad9c19b06c156a6ad4901f044236a2ad8c4b5073956be914833722814be697c922aab5b0b8434155ab819e0d8417f53f98d2648ac9fc55a9843e08a46c848579672122c596434790ae4eca1a2c345068d569e57384e713214c160f89304ab4b1124362559b8be62d62a83c1f12a0d2bb6acd8aec8beb17d461a55a38bfe180455355a18d123062acfc601154956761a48f2aab3707ac55748478dc6211aacccb0103e22d7aacbc77304c556569d686ccab271f243ea55918dce46a2ac7c6e72661549e1ac9527063d125624e849501b522e645c85b09f471a0c2cec59d1f45563633984faab1712bc78dc83310621fb48868f1b09f550d63449434ab13105427c558787961022ac2d2470919560e074848eab03158c36c470581d20a4c382557fa5d2133aaabd5570f0955f61d583a7179955ee3f684faa97b07c4a5e55798be21a6a7cbcf97232d4c5602a9314a97b52f456d557789c6047ca2bc81b23221f7ca2b5575860e44faab9c1eb130155c61569408aadf0d9cab6cfc505d555ae3709409090a1b72ab4c01d005a04baab3c563078e136a24dc49309354ca60329328aacb17c4a06556381e6021291bd23709ad5586307940caabf0ab48a5492b80ae24aaaaec4b507860e72aadd4b70d5d556625a8682aaaf1fac27d52eb823e4bac9785555860e1a7aa45c2d52915554e17a831eaaa3138482c554f89661a0aaa6c4870a6e15b2aa5c11f25e155261e58410a98b13a4a62554786060beaaa2c3cb0bcd550e27d95418a6e1b72a99d53309f11f8626f83a50916132422187cf0fc120662578818aa7f1994922529b8d0e4a6a938c4af24e12f6e33682e8937f2f6c4df49b989c2139427489b8aa7b1f6c5a14bdb89c6139c5ed53f98d162d725a7c2bb06c92cbe2578c1093a7274c59784df169d274e9fc84e5165126fe4e984df137d54eea97831eaa732a4c3028b2caa6f17ec5ac553586420c8c04a952eaa6714dc96e553181260254191552f85c60b94019552d8b320782a95c3490705391641e8e44aa53116407884a8aa4f0ab436d5525863e188c34155238d0e0b8c2cc8682aa43199427e5415a82a13eaa8fc6090d3d547616a82e8aa3707a417455198c824ce2a8bc12329fd545616e83570641544e16e8357063d532e35294caaa232014a87c7a706d55436a818188aa17096417755098dc21b62a83d22b2a0b446c4198671250122e633388b8aa071d3c3a991870d5e19b41755501a6063e92a7fc52703052a060f881ed15014d568c39354a9fb167c34154fb83e207b454354f9a9f230442908a64a9f3146c2938a5aa9ef01b40a654f18cfa53c2a61d4c302120c92a7ad4f51426148459f54f58a36149c50854f39466146c51a54f1842217baa77c3f707e20f9487054eda5f64222a75c67f063d53a670e868b14e5300e344868b1805539e0f48abaa60b4c1417754e585ba0d4c18f54e3a9c629442928a64a9c714b42938bf6a9bf537c29285271499538629689eea9bf2fcc2968a5ea9bb5374599852d142553762928527141d3c6e8d181611e351c063808692a9b70b7419354d98c6a2012996d32d101d535e3618177064929f60f881ed14f9533e29594cea9ab208c3e04ef382463bcaa69c11f0995531e3c794c6a9a3137c1d384c8a99f14742918a549017202c3d454cd8d163872a65c4af248953261d58f60a98f199c17454c5823e5162a61c2dd064a51fc0bb54a38a56528aa60c11d134952fe97584d0902f205c3e0548da91a203aa5ec1ed1511467e198919ea9774c0c17754b985ba0bf2a5bc7ad24a552d63d4873b029952ce2868682a9633f1417754afa8ae0bb2a56c099031152ae0b08182a9530f2c26a54878d16521aa53c4e11c3952960d88586a7d34fa435754a3a93a3082a50c47f01b5527e19482dd06860c82a4ec4e12937) (ReplayFast.packedGroup 6 0x217642e8a45079629c2583d6d712ea06bc0d481b116aa19e426b85550a9a19e426b85370cf61af43428b0716462c945058b1b097e13149158f1b106655ec5824b078d0a2d7c33c84d70a6e136424084bf098a139458383cb27f220f43d686770cf61ae41b38331060249049af82b10c512c1e33d86bd16622c9c91593d31e362c1a569ca91169207ac5694a819502539c5794a6d82461a1453681ed13e95b7e33882e8adbb1a1c3428612adb7100430d56d792ea0454b6b8156adb319e48f496ceadaf2d5434386850cf2328c26c84050c355b3e34386850c355ae6343804f03fa07440fd86bd0d724dd497f828492eb5b3c4ba561d8796184a4bac9750d0a27724bac9a109ca26f427089d12d72048c26284bf098e5b644338b550cf61af4b0e96d70a6e15344b4897d12ea58649158f1b12dd5b663439366adaf1aec358867909aa5b142c156a98c6a5aa2b0ec6bb1e564a94423927705665afcb0e56d584863f02b69c6790ac2135a42ec5910d161a4c42e883305ce20242d956d19e564a944239277069e0d44b0e56cf8d0a13a4b66c11f023a286ab65c1c32d930a3c10456c782462902b62c4011a0929b6343868514d95b0e073950ead8306a4b2ec5570b0d307eb5f96b90cf2597406d4be397c6307a5ebcbe317ad5afe33c819d09ad273e27084e9139d5af627084e913a15ae633c88c296ab2d54343868513e6048c7da4b5596aa180430196b92d771a1c34286790e4a5a32b5cc68517cd2d5634386852d7213946184a6d96aa048c53656b9ad6e5ae41e596b4ad731a1c59556b78cf21362b5ac6870d0a5a32b59c1af0b195ac61e884daad5f18fcb56c59b0c5158660f692f8aa570d24ab5947328120ca4372952aaa4b0c742c59524aa575864a9551218d4e4482b55cda50266143ab54c1f111713d867b09422ad4f08fc8b5482b82ca20aab52c1ed1171585e32893d0ac07580c0195025890a585a7f0c5650db93f6e242847d108136de0d08fe09b173f6c6db8d8a9fb73f6c10e82191fe13f6e7ed82232049367611282171b395a8e0e78d84aa0f1a2431a9506a76714ec9d956a18a5e05da9bfc6bf0d860a1256ec38f08324dfc1d74acd95ba2b340f68a7aad3f0c1c0ad54b3a9660c92b4ec63f04860c8c18f867f021e0734316516f84b203848b7569b8c82171ab4cc095055a5872105c29b041550162379404ad2f0dec95a47b1807a0e3c21b87b12d2b037c03956938dca585436e536da6da160a79fc52b1009388e79f817f1c455a3e00f8080a2e30f641c681c908de45c2b46d68f2d1a2b1a54acac3152a07c4543569183d207ac5aa568fad1e2b042f98ac4ad1f17ec3008c2cad1b30c42fb8c34ad17180c618567b807659eab44c22900ed1d7610e875cad0f46ac10a5685a2a63612122c655048a18a2b41d219049502be0cf831b015d5a0627a8176acff48648c2567d8d1e186ab3dc22300dd59e601b8070acef2b5c8b68adeaceb06840ba5673a3260c4a70cc08d011638623dbc7b70e3959c602781fd03f259be32185be9f2b1a6c35986b71f2a0b42b36c0f7080e12a49ba84a108e6116291fc6e70b191ff607a923e840317349c387610ffa181a009c00d00260802b35c2a7253a44baa6ad4d50c95593e31d964eacd310946d255058a5e154428854938a9e524c28748b9aa0a198c45c5505aa0a1a4ab33c1230a56516243bc0e510ee01cab32c45f091d598e34084d6931b13a4270898cacc312dc26c4f6f88963dbab2fc6e70d35358607280e91ac15976670847509a900561c780490029475e0cd91d68e470164391565b812a024413f88ae9f1f10bc7c7565988c24e22b2bc0f30b19595604a82a901b5594e2338391076d077e12581df0c4d59460788473089602ac00f842aac9f16543145641ac821e9aaa0c3312a8159360728072ac97190c99c56498b36392ab23c523292946568ca916ca75b4eb4ae5564581d20daab21c4150c4d59063c9963f85ae0c4a8abd15710e9473603291ccac7b14ac268563b8cfe0bf2b1cc6a705ae19d2b1bc67f060138c61958e30ac6b392c12194ea9c9718fc7255633860258c634084d8ac5f1794ae046fb83861bec7d9542f8a6650ba945c18f251554ae372952aab1f14ccac7562d8c8a50b2712c32b1c4901060708040a69318f49a45173880245cab12c6e12c4957d632195f491a31a8c46853cb8dce55d219fc29f067d4a36171928ca787016c9e5445584324f0a229c4550d7e114ab15d209041545c62e99171013d543e1f7803d00e11d763ae870d00de001410451ed811647b2a85c04f23390b26a8582c8a87f50fc8b6550b8d520974911950e8593201440d87a7230e542c1b542c785920b1c06d56298a3e206ab13c5550b09589636c82b30db9588e026807eac43197436d561f824645b2b0ec0fb244955ee0b2957aac373eb48c4d18922d9549e36d82ad2a4e0c8c08781769d3f3a7c349518f8a4212bc08e84cb231e3eb2b0cc3812c2f0a9c8db561586a20d3c06d552b865254aaab6d56d2b95584e7608dc102823c8a428c851269558467e0834304ce0e12b07c629223a17bab06d5df059d582e048809708b1582604980970a2957269ed8dd32b9237bab03c2d3105e1142b02c4d92b9a135ab01d5ab1095580626b95ff8d020beaafec2d72bf70cdc3c455f99c9e1d12498c51d0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x362e06f926c9aff01440984d7d8faa1f2420c4d79885e59926aec29d04421c7a4b4c981024625a26adc2e71a2935169209235050d34a618582fa90c3149c4304d259ffe4f0c00883b69a47348c7fe90350432370a691cd230442086c6be4d239faa089c6c84aa3a2d6067c18f495b8352161a4acd5a920fd25460d084ff02f1253ea2694c1143924beaee81fa925312bc78984f8922b159c0ff80da8bdb4e842f68d45043a3a92485c10f02e917b62f6821f1a69232e6c589151196242c6c58915119635ea48fc0f72c4524765458a7d154524566c58225044e086c6c7490b843e35da131c63704c5241e1f690f2919b03d4042407fac8201fa435c8450ea2060a433cff71d1101fe4a6928900fe25820ffc0cd0192025c04995e080ff03340658097012a17c403f869b281a1acc32f862a80ff17c4aaa88cd017e032c16888cd12160064013812b10ce24740ff80bf019206ec01485f100fe07e448393068bdb08841148e9a80ff006405f807f0122025413f8d3110d624542f6491d819202fc0dd80951cf107fe1e581fe922b09541288e8e921717c4b2f896092130ca43e848d5869a3caa464c63f26811d268c684fc8dfb025c04a874885970b5cab641ff83fe032c05f8961119a242416582d1260d0b2e46488cd017e032c16582270452016404b8091010e006404a8029012607e446a8fe31fd63d247f48e2d1fba085417a846707220fa406f85c91e123f941dc818d052e1bf2484c6b72af123ce08d8e7a91e3388479e817f1ce9235e08d8e7491ab032c05f801900520b2c0fc88ca919b17c499f48cb844208a41138fd291770b743e848b7812a024c16e916a83ff59040ff48afa45e48a23cdcf411d0517b604880951bfa37e41278dfe8a9737e42d58e0483ff07fc2f88961017e0064aaa91dc83ff025404981ff0a960d5ca6d454b83fe17b469488af0b96173c36380cb0122006404a8029012608540fe8d771b1a35746918d9f038a09542a58d9325161e6c119454b8d8e1b5c6a6854b1b3522be0658019012a00a404985f1128e2564485933f123e085446281fd11e607b49148d5b1af235dc3c3830f043e427a0ffc5ed019603242f881ff115e25644ad890b267e0d8448f8337019600640148215118a07f46c9821b1afd22be0ff85ed1a5217c42e788af0bee232c06580c900524cfc1b08215119a22dc45d8d92915f032c0648029129e2544484933f06c2247419b82151b2507fe2f68d290196006404a802901260b748b581ff11ae173c45788d511e208546bb48af9a52173c00c802903fe17b42fb80cb0052085445a88af03e235da46bc0190052025404982dd22d607fc7e080cb017e251c47988d703e2085446282cb275635da2a5c0931aba063404b8d970722119c27b854b0fea482c1db83db1b29237e06680cb012e025499245ed8bda24542f888df27d6179a46fc5f12aca4ed449488de8bdb025c04996e92aca237c69285f11a52033406580c9017e025c04a809325b61afc35a85311b46129c81093c90bda24bc17a86a09a4b025c04985f10a5e145433e85e70bd624a617a80cd0196025c04a85f120421acc3508960922b55942f8891512c1237eab288df12c1245606680c92cbe159a483c6b70d35237e2f888df0d421acc9a048df81260254a6d85f1267e032405f801900520c1c0fe8d25122a22ec48488b711be180c0f689072b2224a245dc019005207f404a8093066e24744718da11175245600c802903fa02540498951122a23344808da183da5baa692c019005207f404a80911a4a36846bf82552cb635fc06580bf044a0b446d5565b819602fc168965aadd7356c1878d78abcb0254049832906455596ab289609b47033405f852f0a62129c2064d2992c2024406580bf0032025401485f1267e07f46c192c1012234a404a8da304aa579445782251b5d5ba62598516a89718040f6944b24555b9e169882f08ad5b9632085beadc700bc25c8da52cea143ab70c32b04d60a94192819f01b529962918a64adaf1ab4b52c6012d49288e28e852b14452dfeb6b8b7f0a4e288ab6bc5210a362892a79d4f30a4e14845d742e58b2a00bc12182e51c9602cc8b5847f02e610aab20c095012e02caa16c64328595876121832b1c4a565614380ef015555ee18e8682a9cf157c36c53cd866e5654ae54d6da48235b43145285866e5904ae54b5588fe113a583d25b106d25d61f78d04898b066c17d42e792ea2d5408a8679160e0b9c0ad91e919e90b9e17396d7098a5afc9425281a50219c42d944c5898a2c1c97cc6870d0a19e4b0e84d8898b5b5c4ba8155098a04fc5aa8c5d192a339c01c810301ca3c6a583d6d712ea2d5442e81552d9e317401c8b5512ea5b5c17384c5027e32540818b071a26039c78dc0710e0e47cc09c4b078cf2135c26c848128a9131617396d712ea2d5433c83d509b2135c240885d02aa131462e83f928aa344a536c1030271217634386850b4f186c67a44c58d0e1a149e642e78cf2135c2aa8b072dae25d40d88b550d0e12fc262812310ba0b9c4f18a6d1692169c9154b4994de07b44fb45a7907a1eb441985370d0e1af4351868927a650a441683310b4e28dcb4e95cb144d21763428b07024629d433c84d70aaa2c1c09184c5097e131c2a6853709b22d54343867b0d7a139442e8a6f14ae48ac78d92f9144d) (ReplayFast.packedGroup 6 0x3946fc8dfd1bfe1d1e13387468003088414e800090431c1c3fbd09d00ed122607283e59bee070468e433f85260b1212bc0e52cf50036008800c83b3178410a400d9be6347484e8df70336380c0ce8e0f033237d400683e51c26479c238829f0e6a1fdc3d080e5067d00366fb819b1c0606646fa800d18c607640e781d71bf237f4193830f130606a40d38a9b13ce2a6429381890ea61d4435787ab04ae29eca34827e801b004468e909d001901ae02781fd0b2659c2008c1c11bed00360c580d51a3a00349008215248237e42448dfd0446384c04682991bfe37cc0088e931c1637dcb2c80e7033240e47ff400d9be6208470885df1c261784703846f001a3472008cd1d1c02088c6ff837b1bed00367038e130b92062c09d87370f860ef41df806b001a00447ff829f0c0d208668e80c301aa08a47008dff226237da1f2c0d5042a177c708962f1c0e17240c58e0d07ca37cc09d87370f863bec70244899bf2089c1118e11091237fa19fc33f1bfd122606180d50bbe49fc1689241065a12223fcc267059d1fde083808b031647423ebc06500fe036c82a828b055e0a946fe8dfb1bfe072499582090ec21e8c759453f853a088422e848108ea11ec3278e0f1c1638241fd80e70e3e14fc248464d8a0e426a2a5c07f0a96181e9448e028a970a4414f8dff1c2603f423c92a68a93117c1c78418894711843eb920b2711070625181c11c0e08049a08e1100fe01849da8e0b1c0a0e3470092bf228a00742a495c10c0e384a2a4c2132b59128e70081c11c0e08049a08e1100fe018495f8df9044a4f246ff8e0b054656b20e0d3411c2203cc0e08e0102aa4afc6fc82251bfe0dec7ca830a838338049a08e110402018407981c11c1e067403f8481254e37fcb2a8dfd257e53020e0cdf30382128c2e482012512380c70986c9032603cc70685490ff2474c70584032d1e448a2a4c8230402070470984712512380c364829f0c9907061008483038258ba251ce1308e208049448e030d920a7c29b8df30326383485f84a308ea3f7470544a388e208049448e030d920a7c9a08e1100fe03cc03092a72caa193c41087f723a6152470585690806128c964854b2d36559285fc201251203cc06a80d7038208541e59663259e021210dc7610f863bea100cdfb2682384407990bf1c26435c6ff93a10ebe02146fc83d50436080286bd3a12682384410f80f3010a435c1ea8df90403152c10050bf9bf64d0470893ab1bfe087c85f8e0724de37f49d090d7298337e413f824f150942fe9d093411c22087c7068e05071a0f942e7828f21ae37e40e190bea7570a9c079944d05a14d069d58e072982384c9a096e8a75710149d556ed872a0f4ab75c3f51c093e3e1c78f8ea4df120c0798061012a4d341568e0301b60a6c0cc8df31bea1ccc39a91c124de070c10382172dd33804a088dfea75703cc9d5532b80fe173c2e68e072656384a937d26f1bf159960e4820d23961ccab2dce1301b20314232846f08e2382c7038e0f079e0f2c2cd909b0a9a12a2161c28d049e0b0ab2ccc6108c2118c7038edd1c1d178e2f18682ac474a246fd55e19fa63812ad4c7bf22be04eaabcc4050bc23db41e9556d80c203d406d52cd811a0a5c3de4755807a38121c3c21703860a3c23f8e09264a0e1cb2941f39bfe088c074829324820b0c1278dfc838300a40e78df92ada075c00e8081080a38440ed85c30a9655949538e05009237f40e092cd049a07cc3aa92211bee066c0cc8e03046637d2966c1cf03ae0074ab68081080a38440ed85c30a964b34ab2cdfd1bf237fc13f824f2ac955b60798df6aacb08945415341a68237ec14780f31c1a38147008155257e02146fc84070386085c7059659070f0e1c3e05341a982384c15885df042a00749a054c1a98237fc9d09564a9834e84702846f1c1a4e243e091c10ebe37e4ab682a3298155b66fd829d0ba6070c106556581e647740798e0508de01840278df92aca37ec0428e0d07aa101c9c48e0b0f76482c07491f50fae123c2488d9b0ad6383c0ce847d2caa3f246fe5565842e3f4c2e987c123824e1aa6ac40701095306924944d86f638029e4c227276a34729e1c0e700e54ed62f880f30762121c20493ab810a4e860aa8e00a6834514700533f81d21242992c3df1c1948168b58dfb01d2207c905882308de017c94585c9248248046fe82af240a4c3e70192db832637ca945c3e3102f11bc1de46078b9638142a583db1f8e205c303477185321dc2944c2f51c0149be95f8e00a4db087c10b821d1c2237e468e916b2406382a8b5cd5d1a3a380495f8df69abb03a414e821d07c65012000c5cd0002357284fce0f076b06546f940018002002c1da471f811e117c38f507f9be6417684e91c89fef0a4c2e583e108c253541de4feba4160ef27f2c3e71c193f7632791d30fee20827e9c5d3071a11bc1df4f499e6258fa369c6d31c82160a7a0c73324de417279ecf3d1ba60f8c8744f3d87ae0f746f349bf937226fa577c6350c662bba789c2290446405276ec4d323553a960a281471cb92a8e1958aa29c43138458e8dab89c2048c51a4da3947a048c5914da1ab560bea6cfcd9f023a047c4fc4d9f92d6048c4c44d9b9b363b7421b8e0a9b3710f42178e089af3039c9878d789b2f047c59a4d938d0e4b2a6c7c01f07a5363639791f50465)) (q (ReplayFast.packedGroup 6 0x1c1c38f454b8fee01fc00692a708ba0f4470387c31c1611cc23b854b1c12383c0088d1d011e0fa41da80b10ded1f0e0088d1d07d238140e0803d0f861c449e147f780fe004468e800d0fee37ec8e582a3246a37e47e38cef1c0e20fc2488e0a9f8f00440588d1c99df004468e83e90076117467747f79f66384c03f8011001a082495480db1bfa082c8f891df0e0e004468e871fadd600443fb8d1c84130a7403f80111a3a003406c845d1f8e47ec703883f090211ec7058e0f1c120fec38f82090322065c0e48df51c0637f418d9165038637e28fdc3e90de13f1e0088d1d2c563f1a8f5c0111a3a08841138dfb246a37e27b6c0811eda363a8dfcdff1bf21fe615087f8a2d70b3c1268fb6870f0bcc1ca41c188c20f5c98c409f9c0e37ec0e08df9070e027c70941c1851e0f948b58e1308fe38249928df703823474b2987c10f86470438891bea3b7384c23f8e09090a383c9928391011e017c1f2845d03ae37f414683b523b501f66ff8489042a073c0eb8df91bfa089403e44919dba383c23183e5246a37e401d91eb090614fc70883fb044e01cc38887d9092215ac706453f8a7e07628f5d171001a4d7a76ec00d09023b74151917126bd3b766308dff1dba37cc84e92090e0e47cc10a82af0276064c70151cb801a45c495350bf87e63832848c28f2436487c8e54d799c0a00f41fc821d1af2382438887d90e0e47cc1fc821d05a6381485f8e0f1be6475405c818d041a37d283fcdf3032641fa54dc46f1c1a0a4c24483e7153637f40468d251bf649b4a024d259c1a0f9c17a8e031be642740c98d2495370a4c2448a9b248249b46fd4fc98b2a17127cac03b05261224a0280731bf61c1c0319221001a0a4c7e494051bfa59546fd4a9b87ce50147ca43bd9536383202bce111f6637fc6fb8479001a070407d8d1d00ae08746fd82b10bbe4d7a02bce0d01f6122423c805723d637f43839221212237ec15883bca3d7070468e87f715370fcc702405783823474006969900ca015c703909d00ee4accb298a9a877b003403185df2caa48046fe8fc91bf102d62528533095102c684e8df300fe12246ff83e51c160034033820b107e381c1f480b5016256a47e383bd00c6173c6fd5039a89a37da105cd1d1be642742448dff054637ec1528e0304420a9c70985cd0162082a7e3c00d01ba0f94705807f091237fc81c8e13107e036c70384731f8e0e4470451d38c7e0a228e8c7b92ca546e60be8df49f8f0fa47e3514581fa40e26efc00500520064015809700fe382470884671c0e177420091ea8ebb0bcc70040138ba649b46ef8013077d001600296608eb711d47054607821e04442f1420d807a0f946bc848f1c1210b49bb413d863637f2002cdf30c0e0404002845d090211ec23a8e0f1c12382c0ca808f07ca47ea002c01b23720014705813d28e2347209ec13d1bfe122401791b907a617243038e0d213a1d6c8af870d0eba37ec2f08e1107fa5a2209ec0051c1600bc8dc83d30042009c006813d01fa20fc81c92a92cb5001601791b907a6172430383e51c1a004468e91d10eb642741fc8dff0e6a457c8a291c10e1a37ec0388005041947463ad915f213a1c3490451b9a372457c38680111a3a47446fd91451bfe12248e98e0b213a48262448200a3a7100484e8e1124fa38128a2c02d001a04f41519144a3a3004468e91b922be1c3439a91c107aa181c8e591d11bfe02d409e51d187aa181c8df82211c22100484e82011c1546fe8df8072a397087486b91bf800a081a8dccdf7038234743adcdf30202427409c413d9be6016c3038101005e46e415382a3054a0a847098dfb1c0637f40c9808d237e1ef41f28e0b027a100470885cd0ede470420187351a3a42743ad413d87a6172409e91cb0edd46e60108027001a036c8b8c0f91bed45168a28e130bca0852390c7550e45188e3908e008c0f45c430382e118c20a7c14b8e131bfa188c42551719bf60a546fe829d1c2631843118beaa17f0f542b584630fb24cfa6bec0590ad6118c1f287c70fa6214c85f842d225a13d405e453f98c23b7470781db1c1a15ac70981d7006214fc1e983d51c0a1e8c82384b323551e8e23284871c12366c85f838f1af914fe23d862e8413173414e822104121d843ec87a30a7d4516232846f08d6382c7038e09012e20fa898c465053e1ef2891c05d1bfa0234383930f0f8d1d1e1508746a1af0874b2650bf87ca121c7048d9b08be123204fcdfb0386381c04f87610f86578281cc2a724493f4e6fb90391bf63f4c9368dfea07300f41c6846f07b217241dc87c30e223f746ff80e5213a01c27eed2511bed3f4e2e481c11a3a37ec14e8fdd043238046fc91b904ce37f40e48e05041a48247e94fdd9bf6380489982a11bfa45c47024fb7853208d26a2c5c91f6e37ec15182d1059e0cb46a286430c260c147004fb78ba6384c7d9ce01282237da7cad2411bf5082e7db820a9d6747043b74c639c1a0fac702482387f23832100d50f1c0900364118e0b001a118c707819d1bed00366fb88231c160f940068dfb031608040cc819b1a3a37cc6fa90391c06022c14d909d1ffd0f9607383e4953718947044a9987ae3d72411c3e51046380c0cd8df6904737cc84e818b027600346fd80d50e6a4704411821d1bfe29ee70091331bed208e0068dfb031603549dd8fb3255a) (q (ReplayFast.packedGroup 6 0x87483f8e0320aa596a04fc0131c1e02c403e8dfb051e12240088d1d043a41fc70180071c0e01946ef8e40802702c403e8dfb051e12240088d1d043a41fc70180071c0e0194006846308e211a47058e131c120acc8ff4007800e02e4009400780fa37ec0038e0b013e02c414780111a3a08742448fe50de1027e2e985cf00ae384a009c0b100fa37ec1478489013e384c2378012813f001c70580b100fa37ec14780111a3a087424480570b9e0fa488b8e090c4a37f48f891df1041001e1d880b100fa37ec14780111a3a0874244800d1aba027c1f184611c261bc42e480071bfa025415680db1be6081c42f81f2840f064c70181950e5a383a0f9c0590e51001e03e8dfb039211840088d1d07c602c403e8dfb051e0874103876123be1c1c86b8007076501f60088d1d0162122403e828b0562384c1548dfd03e6382c1048e0708ca02346928e00841308240f98e0b00fa0ac470980111a3a0a6c2f08e0505a61c7c704429b841202c40f98e0b00223474708822907f62a9a104c07d0562384c05881f31c160aa46fe808d055e380c145829b07aa119424480111a3a082400887551a390a6e0088d1d016201f414582a91bfa07cc705808d0452384414d83bf1c0d0a6e0088d1d0bc20a6c76e8e0e877f00440f983b1081507ce03e82b11c2602c40088d1d03e60efc1148e111c0210047038e0d1c0a3f4c54d43bf85160ac470982a91bfa0abc70180111a3a12241ea808d00b2381401e80730e0e1c3c3c182c51bee0d8c6f981930f8e11c46b78e0e858700ec11180730e1e1e0c16143b5a4360ed20f9c0b103e638440088d1d045238141fa8aa6876b32cc70241f398c207cc70385e1105e0e5c3ae955883e7004468e81f300fa0ac470980b115363802104d2db0e4507ce03e82b11c2611bc0588489002234742e48e05007a0e341ee8cfb002234747008e051fa6383203ec063016212240088d1d00b2003403e8e0b23fe382404782091c0e07cc23383910452088c02b8df91c02384c90082f5052617247018df303264ec2104c07d1c16018c006847501b600ac03f8e110bc2100441741f380fa382c03180b10022347400681f31c1e11dc06d807f00ae384c10483d51f2a37e437e92008413004468e8fe5117907ce0088d1d1fca119c047807d1c16018c0588489002234740f980571c260a4c1da86f70e46172401d92011bf107ce05880111a3a003403f80db08f2384c2e58293076a445a03ec06301620adc00681f31c2201fc06d807d0022347470883fb016208a41048e0707922a9a104c0b11fee194c70941f38162004468e82091c0e11840f985c90bbe384c14983bf07ca088c6fc92050c950f960088d1d0eaa152a1dfc0111a3a1c1c3dc928a83e7082470380b1056e004468e800d240237e401d82230a961c3c3c181f3042a476c9af42098bc214fc2f0800d09064d7a058c0111a3a37fc0588e11077e112470582091bf60a8c2f08490841311247058dff077e0194006862f0412119422f8e131c120a9c04b80da84131d6c3118dfd052a02340088d1d0892382c1f28dff041201643e187bc8eb738046ff9079261d18be3118dfd03920a540088d1d0892382c1f28dff077e016406c845d0902120c7078e13076a0234393926b22d5188e0088d1d0c4608648df46238892382c1f28dff077e0194104800d0c5e4aa4311845d090211ec2418df91c1e3824709808f270e0a748e087a28c5f112470583e51bfe0efc0328209016238440068dfd011a0a548f8921f23821d6c31780db08ba120470787a3a6f637ca317c0970c5e23123adcdfd011a0f940088d1d00b20a9c1528e131c064c3c898462f8bb2177431746238ff237fa224cdff001a02c470883bf08ea188c6fd844900ca4aa46fe81c900ae384c10482cd049a1dbc3ac91f51f6d188e15185e126bd11260588e11077e11d420080571c26003403292a91bfa02d48b9842d04121d6c2248e091c0a11ac1c784190f861f2a1dfce0701621e8c02b8e1308de08240088d1d0c46380c7068e051be60e340c983bf22c247523d1ce071c1611840088d1d07c60f943d1820900b240e43fb8dfd05a20a94701930f1fd64b323fbc00d27524aa23e1d21f0edd1e8e06c8a7a8eb731841bb8e008a970f8c9e14209841237ec2e480b11c2240e495a8e130ba6381c2a582d30eb6382c8b98475059a02d43b4475b8162384481c92b51c2608246fd85d31c0e17242a582d31c12004468e8e050e3f121c235803d07de366c56e85a50c29152e1ea82091bf602c47089039256a384c14e84011c1638142a5800d00ca4aa40088d1d007a382c1f282091bf6119438f809701b60a9484e912300e11c7e705846507ca004468e800d1c12366c3d1838f0ad210646fb87cb037a486c09f950e8a97120423d8e0f1c12023c14dce051c1a0f540088d1d076a35f2105c06501b600ac1e942098b9202c4708800d05464d7c1058d451c0d02c60088d1d00fe02c42e491eb041237ec8e592351f8e37e401d820b1c0e172c1f48e1300e611fc38391d11c11082e15180111a3a12443ad4209816201fc00685cd0b9e384c70382a7265102c670082090162034493340b1802234740318dfb044202c4701829b20fd08260088d1d041208846fd8fdd1c0108267d98e1300fe004468e800d0a9637ec10492a901b637f410591f123be) (ReplayFast.packedGroup 6 0x1b84aba4c6185f60bf4157968687070e0c36e4bdf882a327a54dc34305ba0bea53dc34907064b72532c63b1f9123160f6881e917b07448c2446b866211aa42fc55f27e920fe2af882389663c5240fc81d0d5e20343c7881e904318d40f888090f0e207eb6f85b08ff3163c331931f0c511fde780883d0faf1eb4ae547cb90b6465a3e4c523294d1f0e29195768f4713ac7804781823e0bba3b0c595016e19047e480b1a692014c13780b08cb7156432d86d88ebb17cc345921487071b941c18381204a1b6a3add1a310aa1e4c3f6958d06251d660ba817b0342143a141c0c505051d56896872108151ca636186b70b0d1c86239842a8e3f02fc06481ba8e33206c33485ae8e170434a3546fd8656090c172947a8def18fc7c846f180a2503a2ffc109033205da2fcc051015517d628d853b240e13ea006c00d0bea17fc2fc45f58bea30c2327c03104960ab450a445d83da1174177464b8b4602da317c62f0c9635a410c8f8a8c97088c10b8d668c5f3e046b2821d1efd188e02780828bb718fc121832b050d173e7e083430b9b490418045cb85ba513a2a5c3ab10e914fe334911a8923164c30585c289131ad422d446b84620c4222ed3030b65112625a83cf09b1106e35b86c32d81106602a804f02b50ece1d995a087cb155c26d43bf835e16121dac52b07690ef61e584da876b047478543b38b12303a19fc11d023e284a19cc11d023e286217cc11d023e2842162c09700c60ac4a50429b812e11f48bf426b8932450a11ccbef0c66304a106c329070508260d0817c840f584c1038e63028e3542103c145028634e2100d5c10c5107ce79e83ef1bb504f62958123273e134209bc6430b8902e631f82430c5902de2128f24816302a40789182813f14ac532407d81e202a203bc67f05f1015e15991bc802704fc0968efc802304240bb400d97be430c5f3400b8cbe11fc316400981de09ac8bc4007883e001631e8840800737dc00280f91bfe000c1488e03051e588a001c00522e2000c0038dfb017237cc00280dd002234746ff821d20b9001e0028013000e381c0088d1d08c611947078e130bca3b72003c00508c2004a001c0031bf64a2400340038022347484e8009000a03740058dff00060d8c385800900ed000e0058dff0012001c6f98005018a004468e800d00ae000c0c681951bea383c6fb906500ee1c1c38891df0fb201f47038d5d1c261b5c1b092ad027901f60028df31bee41940ca8e0f031a37d400480111a3a01f41068e0480fb00146fb8c6320c901de0028df720ca03740088d1d104601da001c00b1bfe37cc00880031a39015e6f9800501ba004468e80b72391002600280111a3a087402b40079c06001c6fd8e05000a002402bd1711bfd002603e808b1bea023c704808d1bfa00246f98193000a004c15b8df3000a03740088d1d090e0fbc07f80b10f7247cc09b813f00ae1c3c38887830fb2027c7088229267e0b142b483630371027e0eb8005018a49040ec809e80af001406280111a3a015c65982231c2249046fc8719013d02c60088d1d07de00140638c610e0e1f4c6598e11248238042ed82f30d06560c286842d2ba901f66f98193000a037406280111a3a01643e387bd0e0e482c03e800b1bfe381402b8cb3044638446fc87192402027e70385c9038101f60028013a0ca37da005d1710009001e6f98e030326001406e80111a3a016400393bb043a37fc07e8e0b00161f1c38382008017001407e8e0b1be603740088d1d001204dc8af8e050e1a543a003c011213a3472002c0071c0e002c0028481213d00160028e0b000e381c03280111a3a02c403e8dfb043a122400680131c0641546fe809f0b9247c48ef87071c1a427494c409f800a382c0038e0700223474058807d1bf608742448e0d213a0fe46bc807680274b6c005c0051c16004c058807d1bf60a3c0088d1d043a1224702803d07de015c391870700164c5a02bc03d07de4f0a002c013000e381c03280b100fa37ec14780111a3a122402c800d08ea001402b807f01b60ab46fe808d013e0ed43de409f800a001c703806508ea003402b807f01b60acc9874005800e381c23a806500223474058807d1bf608740068207261e41546fe800523f21f2a002c1f3000e381c23a80050b920f4c1c5809f1c12004c9588418800b027c70480071c0e11d4006806503e6081c98790551bfa01f46fd81c9002602c414780111a3a087400291f10eb247d43e48239061a1294216841b09ea059c8dc4207816201f46fd828f0912027c704808f00223474009821d077a1c820f9c09f1c12023c70980071c0e11d400980b100fa37ec14780111a3a0874244800d07aa100484887211c221e0440f85cd0fae0cfc32783391c05027e70980b100fa37ec14780111a3a0874244809f20fe380a04fc0071c0e11d4009806500223474058807d1bf6087400690550fae37f4708840105a617248f88e0523be00f438390bf21ad004e0038e0700ca02c403e8dfb051e004468e821d0912003422e907f213a380c82a8dfd0026382c04f81f31c2611ac7028e09007a0b4c03784010e0e38448ef85cd23e1004e0098e0f016201f46fd828f0912004468e821d20fe380c0038e0700ca119422f8e131c12025c72041f3801a001c7038065013e384c2358e0923fe1174058807d1bf60a3c24480111a3a)))) (q (q (ReplayFast.packedGroup 6 0x2dc6b0492fb1fee104a099c6bd065a0cac9fa856123f212cc5c496691ade04cc4858b710616055c9c784d897131af419593f50ac247e425986c32c121b04b348425121605d49fe802d004209c4052862b1c822deeae08300937f12cc21289bf09b12dc64858c609677138c61349c196be29d45e28c3b17262e624dfc6c30d82100422846078d8209a4897862a827b12cc30384d90d860cb419593f5137e492c169813d0bba17c429b854d13820b5435b95750c42079435e86c12cd25abc1188b7116f6214459d91eb23952dc65d189d317ba2dc45fb84df179d04f6259860709b20cb419593f5137e1adcaba86210a9a14dc0f2966922f204f45e58b8917fa2fcc5ff8ba709be46e209ec13d17ea138460249c185a61af42cd954e937f158435e890b2a9e0e542cd95cc8c0f4fd42b084b306560cb435e86b7137e242c0ba84d92a9e0e54ae686070bb20bf434d830a937f4fd42a684b3065a1b0c35b924b138226fc34d860917930b4c26c49c1896659a49fa854d03ca37ec4e08bc909c626da4e0c4df09ce27026fdc32b03ca37ea4dfc1b9061626fc7d44a51944228c45078a5314a20b5c8ed51f98966166cb34890b2a9d37ee09e8bfa96772ff45fb8a5116762f3c1d38dfb234d47ae5d591db8d1246e498981231441475658491b9167944c68988b5697f3599c5a84b7b96f61f5e5288b3b02461f5a5bdd1cb16f647545844b7b8a9a14dc5bd859318061a54418883b221a200c9d78bf9234e294a5bdc5372a9e16fc2f8885116f6475e0f185c4a3ab599c5104bab97f23e04529485196322c2459e8b3b066e21425bdc2d528ea30245bd95fb1755472e58c9667146146f635e85e3060146760f69426827b55f459c8b79027a293a8cac6ad138a2ce419c94591809188625986c30d7a1adc2af94e70c4246728c4d1891bf145be5168f811739448e091811f12dd42fe514812316213b362a693f49aa314dc76647d796762dec5d582cb18111dc62ca8bea83cb448c35b81e51f0a10b4356832b065a1b0c35e90bf0ee235445908b2d169a165426f919d2b7a1f5c5b04d51865a0cac89181e50d5a42fc6a886b70d861af47c2842d094244fc8de919517b245bc53151bd974245bc51d5195a32a1654259919d0d060bc486d833714ee45bc5f451958876122c09e8a449aa31adc36186bd1f0a35445d08a450b2a048c8ce82cb17d1354626f84e71aa11dc625986c30d6e1dc26a8c4b32aea35444e850bf8d6e3e1425986bd162228a45b9859502460e9434182d505d61e343f184d109ce55d44d741e589660cac0f29195217e2e642708d51171546562598b5f09c235445a650bf83ca448c195832d0d861af435b90bf14ea2f142ca8123233a0b2c61d50bf865a13849fa85370a9a157c5dd8a631852048c8ca93ae904f0cdc29b92e7275d1dc62a690bf1bfd07968de86ad065607945cc949b145107968e591bd03ca2f9c8b78a7483cb472c8de912306560cb412682d70d861af435b96670b2a45e44f98a3b233a17c430c8a77272e172419b918b03ca50d441384710ee11886310850ea3a3599c50f51cba396416489151cba246182c25986c32c120cac35e86b70b2a29948ce81f704da3dccb2784270852197c06895e2a37f4ba417651bd96be448c35b86bd0d860cac2ca919d065a4fd429b8b1116422d848dcc33728694676259855f234a1b74341819f121545fe5868b1d275e2d428bcc5950d8216fa8b9c123146d37ee8cc8dfaa2e329ac5a9949b186145be1d2813ca2d74ebc898d4a314dd448e196832b0c664fd42af8a6b17222f045a98c3317270cdc16b81232add2e265878b89144e3e045c950678ac6419a3acc7590a29446e087817a9c1318cc7044e0581f638122e7c2e10b9d445e29194d092531474494442188425b8a879c32b2d39438630096189b3b088c6ce50c381f65a5a85fc52f2925428623295829d0b14ac742509f8a4e0612007c18f001d427623393a28a9310bc2a4509181fa37d21dfc49f077d2a662308a98848b167c122508381be59e283fc0372d2941e615291d69edf11cc7b7506580c659527bfc5331efd4176373942e8cb71b8c32d50598c76414270cc0891c3140e61ac95269fef0184a854feb88fa57b2382c4650e093f960eb928c9fbb063c8414fd3865a58427e4c63527ed3f1e1a7955e9f6f14bca6b4fb38a664cc27cac51d24e13e2e16f94fc9f0314aca4e4f7f8dd64dba7b0c6270c5a120c9ff4f3d83f607f40e8937e9e1701548ce4dd9854646da48fc153123d37360cf905483e707cc79e83e707be0f646e841f383e637341f983eb1bb1373687083f91b9907ce0f990e29dfb1b9c2c14edd8a4a0eac2708f60900f13bc25591a68faf1f5c4034e63823a3a22709c5a50c250e0e37283829c23490418f480ba76e202c9294e0f89c63c0a706c21103c1382e29992fc9c1314a4a644e078c8a3aa2702c47900ad380e7958057254907ce0f990f29c03183434f4dffa6da12942c14dfd83aa16e46c24dfb824658f26fcc1230a56060a6fbcc1902ca29da6fac479095137ce16e810f0579377e10b916e9b3705540424d7d9f4235bc8504d79824628fa6b4c1e903d62d4a6b3c62d0c4e3576156865e9aa3153426b4d459b7a443a0dec0f9037934963d3924e9a3b09240f04cfb85ae0bb2677c52720b132cea5d8fa498c7) (q (ReplayFast.packedGroup 6 0x13dc7778edf0c4a44b421196511d5a1264b7382970b921794b328ea282c722142b4813306560cb436186b70d82222c0b184d10b06161c512818b03363f8426d9663076a046c0968e731cd23bac2a38b87144613dca2c8edf173a44b421196512cbe4174b7389138bc20c022a3c1650e664fc42a343b593962e3c4d841639226058c19581330aae05e42aa888b110a3d1c0b283b51395244e0b1832b0aaa222c44289b1076b046c0c0c12d1d11058e099832b0aaa23442ab81790a6e222c442832d0d861af4360824d050615ec440836101ba03cc07680f90302244c4d88b870236223c0b1812d1dc6350c85b80031d6e00dc14884af076a24a421f875788be1d5a447c52103061d3c3a591870fd650520c0c5570aaa15ec468817905ae04b44a78ee3000639ccb0d8181232210fc8a18bf091172214099832b111e1554445488f910a04cc195832d0d861adc2c38a2503363f84445cb47134a463c58a488582660cac19686c30d6e222c4448885111e2c4c50e488f8d6e1b0c35e86c1025a282450583370d8e284435288850a3a223c2c1858d0aae154c1418dc706c24bcc72690db087e116c5074a25a6da06d42c3488f9412282c447857b01f61fdc26d9663036a286c44dc475072a066cb2f8301080217841e9488f92da161caeb853701ee46e450d94d52cbd222e099832b065a1b0c35b897911161b1c51985370aae223c19895c3036a163444d9435145604b45d3489b8d861adc5198557065a0cac099888b0d8e223cae181b50b1a14dc4bc889b237204b45128ba7acbe5354aeb489b865a04cc44d8978911f25e44478ba6979f0a8c1804ba7825a56d25d2c0f729a9223e19581331466155c0bc85370d6e1af4361832d111625e4360824d0af6220407980f9025a223c44d82d72b960cdc94282cb0f4a1e2486d8dcb210a022c17c910d044601640b387050da128ce35b86c3065a0cac099888b12f21344096888f112e226e519811f0d9d225e08f82ca911f448c7348f411ce5222e44b8ba5111e28b44458b12912f226c44b8b1314b92e965d28555171d2e969b68587036a066c7f08b8f929e1b3a589c5550db22ade36e8a73908e381493b4a2594b62dc43678a2a93831f74437484f829a01b455b47c9968e463c4d246cfa73e21ba310c11f12f1181e16b816522da0cc4b3944d18d861af435b86c126da161c0cc888083cb14ac09195031bf104ce76681e5065a0cac310813309661b0c36785110a6e13445d386210d82181c5a88a1d162a149c35395508c0f181c5338ba5171d181e8b786a71de628b451f86a70a4613843e4880522aa48c4a66866510aa078c2f88a73248a4f1c5fb44d189a20cb419581e50c422702268c6a3065a04cc360884f0c0e206c8c387df144a509452885f1164228ec09184d119f6078c2d585c7178128962708a2494a30cac1968b6c944b0cb45dd884f909e148c36184b30d9e144429b8a25275a4eba512c32b1715213e36184b30d9e144429b832b0266213c19b8b8b02661a8c34487c88d9f0cac099816127ea14dc5898bcf144a2944367941316d313845c54a5182662c4c196832b0c422f3c351816127ea14dc512880510aa2fcc5b4917f09c229425f9cbf314692da6196832b02664fd45898bcf02c214dc5128b6917e71a8c34494a696d31a8c3eb8b68944b0cb4195852b0a46284c5128a35275e4934af84bcf865618845e7852b0a46299a5e7c32b03ca18845e78b1522de2e3a5e7c32b02c20cb431081330d4e2fcc5928bcf147d2fce0998b130656188435388050ffe4fd429b8bf316a2287427091a697ef16ac8b54bf38d4e04cc1958621162645540f18843242e0584b1f83311c7608c49fa8561121612cc26c8bf314ce13848de94e897e721143a881852a22026415b827e96270cac0b081e50c4204cc5898a7918562d8c5ce85270d4e2f3e42287511bf12c4e19593f50a6e05840f2832d02662c4a367c3370d46210c36792170cce57aa589c6a3013e201440d8843108a21548c392170ea22f2c5c68a2b2a2e2c4a5e5cbcb066e1f863f095ea9797368c8b68b22974f29e45b18b9d174b1a9c3eb4b899dee09fa5b8d6cd13b91c4e38980a094a3504c2938a090fee282a0f2c32b1d9a1884196832b0d6e07924dfce8b1a6208a473d48518cfe31823ebc52b024649ca303c52b0a4628d20f2d57503ca26cc4d789df12f22e4c4d041e5837204b419c81e50abb138c74441e598522d345dd813d85962e2a099c32d0d6e07949fa854d027a04ccaba869b137e06e409689c517ea293c59c84e3283904ce09e93f50a9a14dc195862103ca12cc19681330aba181c3eb87251806294442884e1174921462f886931062443442893af175529462708b7690a32c249d78b3c8c0f1f5c4288ba50c0e2dda428c5f110a23e04528455d8d7a1b042ae95dd0b2a553a48ac6c12671181e8ea91b917551576099813d27ea15742a681e509660cb43038d6f094e478407880f70d7a13641e5917716e2055cb42891515592dc60969195138a3a946ba4607827a12cc26c83cb0966136409e84b30d861af41e18b710c0e104a48ac27f2482232a303c13d0786019409981e522ee4fd42b0855d0a9a0cac31084b30d86582419686bd0efe2e24af195ab0b463184019830b02a645f403d850b122a181c11e827e971301e40dc830b1f55) (ReplayFast.packedGroup 6 0x4cc0bc827302b600ac025827d89b209e6aff82af24e9012e025801f07860202025c32b065a09e420c80790096573410982ff20f22e22015c1af06c2036caff82ff012a00ac03f84d92af256fa0c5c0450d6e1b0c007858d035e160c2a98847083609cc0c54279819656ac2684273865a0cac0a8910704e641e41b08ef7055e0bf41708d7f221e09fa139c1510d7a57dc17f8beb20ca04c46bf910f0032376413f418b808a1adc099832b0d86003c2c6841b02f2062c12bc32b217d062e09f8e731cd23b8c8f3915f027e062c6a181551d81062e38696c31da104ee58a8123145901a619b95cb1ed2436c7938dcb0f4e1e9404581050316039c3c9910d0da2465c23286671ffe0a641884015976a2c946bc86ce801f0cac0998045083605e40078f6500d20cac0998045083605e40078f47002a430c9529078802b003c022832b0266106c0bc806904d23d5c7b4829704f2386470f80fd027e0cb46b7815102aa41a47bc8e731dea136c8a38d551ac60dbc02d816d01be47f400a8f70814704c40ad4069865604cc022841b02f2003c7af8f6500d20a441478f6905ea3d4a034c32b0266011420d8179001e01a46b181551e8d01a61958133008a106c0bc800f1dea3d7c09f832d01ca01a47b482f51ea608747a391c91ade06547bc4069865604cc022841b02f2003c77a805b027e0cb419881931e8e04ec0d78d6f23fa41a47bc84db2cc6451c23a830102da41947b88f5708d24b3200ac4690f79003e12b800f008a1adc361801512b641a49b6813f0ad204cc196824d09b6451c23a816d00d209a413c827305a20a2c13e80a308061da46ff427d86fa4362051c1611aaa09f43a181c50146479c79b8e171aae037c16240a38e5e1cdc8fa87fb0466028c86e4257801e011435b86c3002a256c834936d027e15a4099832d09b6451c0b6858100d3428c84c82571e39003e02286b70d8600544ad90690b0e4db40b0813306560cb435e800f2cc6136c8a3833b08ea05b49a695590eae0d8415780688eaf11d49528e0300fe43f437dc4011f390cee83484db08ea4d343609147082a18b213ed06d1e2e095e0c886fa801f011436186b7002a161c09f856902660934007965104e209f419d818f06fa1d0c12b906d0df63c5a3a1d0131e1a1bee27b846927e6479a12bc13f038a08cc3b5921b23fa095c8f38d5702aa3c8a1bed063201e3ccc0e28d8d23cd0cee86e90d9032213dc23485450fea47f48f38f26801f011435b86c3002a256c834936d027e15a4099800f21ba064479384db228e479c0b6873721b21fec051c4f708d21512007c0450d6e1b0c00a895b0b0e4db4051800f2c0105b635b86c106f9003e0708291031e0adc02286b70d8600544ad90690b0e4db409f856902661b040a8815509b6451c23a800f02da0b1419d837da3fe0e4c896942f047a18a432a882e867757647998de1067641220b6cf371bda0df4825400f81c20a440c782b720ca09fc0e7962f208e05b41628eeb20da05fc00742c5811613dc23480bd23da01646ab416d9e661d9c8f640a3852204fc72b8e4702a205540018e171a5a479c072915f23da1c3423484710efa394472d82c51c71005605180151c8e01142bd80150d6e05b40ae4015814615ec0458045027e04cc00a80590df638ac744965104e209f413c8d7f1f863e647c38fa102023ee40e2803b2036095a37dc067022a055a00ac0450af6028c00a8115014615ec02286b702ae38ac0b6c77f1f664dd200ac13f026605b48f3915f002a1bec0a98d2d04e209f46d381c51b111bee001827104fa3ab40e28e96802b05b4083805b011600540a98e88802b34b4b28827d1bc2362400a8dd2814715ec0228133065609340518fa882db39a40a98d5681471554468857b0a6e04fc78291e70e5e457c3a187150e1a028c0a98d73106e420c2168fb9086e0f747e1912d1f7d028e782818d020e02640b088671d1205b401f8fb90a3a12bc0518441086e447a268d1e51b410be606f92e08317063c0c68f2682c70be40918998808b0cac099818b0aae05e409681630d8e221419686c30d6e1b0402295c306c23bdc0da82b30b1a219cb28862a808b0cac099818b0aae05e42a9812d02c61b1c442832d0d861af435b86c1049a01142c6888101e603b485b84d10a8e0cdc0918b1b231e265a2a3c11d22462652268ce731cd23b8c6a1800309a220dc727871689a310f476843b588661d5a022c32b026605e409686c1224a219c048965104e209f413c80f1076a036c02282b10c5501167448f47011604147828fb11f863e1c7d08fb91f26016c1c78045042e1bea1dac12d26c63a220c5c12d02c62214099832d0d861adc26885830b0e289414180d70336062c2a3808b076a3c9c85b805b020e479cb28827104fa457c86c905b200243440e28014876b0cb40b184d10d6e1b0c2c185870506289406b819b026622140c58547228e598c26d812d0d8e1b0418083b511163bac0bf8e572ca2189a445c1330d923bbc79d817f020629b472d872f2ca209c43a190ff20e20c3c9be4547acc6136c3638f791ed21b247be8301076b179432f418b825a062c08e8e7283171b0c35b8587144a598c26d819b0316160c09686c1076a059417c8ec91dd60c3c3648ead1dde0c040eb962e876b04747648e69076a05be08395f902dd0ed67758e690d92))) (q (ReplayFast.packedGroup 6 0x1adc1968001001e136c2a985572aea597c09686f1036a030419682831b8e1d52378c6c30d6e16345d286f08eab0cb436186c11ade116a382d65f02660cb435b86c100ca11ec896870520ba3ecc13585570506371a382c39305a63e74b574273801e1adcaba832b135d08de007965f0d6e55d4195832d0d861b04126823704e51bc67528d30886335bcb3184db11362892139c6c10c5508de36382370b0616342a98283204108de3638479204203141458283054e0ac4a6a812d135e23cc6988e791cee08740e492ad241e495a025c32b121d003e195890f049a453c218832d065608dc139855500561b0c35b800f0b1a154c025815701ee036c36186b70b1a03dc09986c1047a1bc4aef862d2ca20a6413f8fb325911bc635e867f2782166c9c7404b8d7a1b0c35b800f0b1a0cb4195823704e6155401584310aa6012c382815302661b04369875b005a12dc5f582e125f613642cd83d3093244543aa86f1047a1d9c315475b8d860cac1398555001e012c21886bd0d6e163419682370056154c3828b9b0da6054c09986c1026235fc887801d0eb619fc9e0859b0ece0f4c24c91150eaa08f4315475b8aa614dc09986c10eb60114323968d068d01163138045092a0a623b3c32b065a4514ae0827f1dee0c023adc5530a6e04cc19586c10eb6125488a82991082191c1a395a317211d6e32a80448e0b16545f5910f14c91b4e017801f026110c6196830b0095003e1398555046e0cac196802b065a012c00781af06150e5e33f9444802b2de43198b90801f08dc19682730aa6036c6b7832b02661b0c00a84d927821a0425a800f008b08f484d400f8da6003a00ac32b04e608dc19681b50aa6036c02581511ade04cc0bc86c30d8210c41cb823d008a44b431586d300291b4630988ca886309cc2698237065a154c6b781330d7a1b0434184311ec1131609d82ee88630a641c995ab014e450a139c133046e1b0c35b86c10b064db4834914709b605b47b0423780960cb436186b70aae256c185404b8d861adc02585570b0e598c262404b8d6e1b0c196804b000228942aa832b026605e435e86c1049a04b421885471cde022c1398d3900b21b442c68ebf1102039c1fc95c301da03e475d80031d5e063c1488037076a3af4382826d1d4e08dc3b5921b040e01c2382ceaf00b20934748827f044618943828ec48da30cac2188547025a15ec73e4273825a0cac2a382731cf910c64b784e9145509ce36186bd0d8203cc440404b86560cb4361841b0da2028c218868105c2598c26c87570aaa154c13980db0096056a051c01700420184051475782b205743a1c04d02611b4636186b7035e163407b815c88630bec17e82af06c229cc952433b87664f82089c1130d861adc2c38583065a1af419d8a250336136cb318d292cbe0e542008913105d0cee35b9575065a0cac099800117620934218833b0da22b945918da32c351b462728b65162e178e0b285bf82464622218c41b0266044c35b942f0861160632a884089a310042df44318d6e1b0c2c1849720d24db436084db228e0f2c896843108d31b7482a862c88631b046b343878236223a0c5c1650315044e196813302262ec21bec21305fd044e28e84af14a20cb429b8112867728f42728a2e822728ec590816502250b162908165095e062eaab916c822713ec0918f2f0fdd01a60b285210eb5011633e867f2782166c2d1811307a600cc053826a802b18b4315867f001f0ac4180400186560cb436186b7049a011420d800f108e55d40158001002a2b948e88b04802b1b04196832b0266011420d800f0d6e1b0c2c1858d108e154c0d7957500560004034853702f200540c59435089a0cc43239347047a5abc1624299a25a575426c418b96462ecc6d186ce80d305e46e380db053601fc4498905123224944939149261a0594a1289171eea10c47b8402b80c6019406884d906c21c6a000c04508361adc361800f0b0616344238553035e0cb4195813302f2062c13995750a6e04fc360802b02aa00041b08dc701b60a6c8a4893105320cdc0348ec88533259c480949b1159000611e8045027e106c00786c3108e1adc2c185370aa616340d7957503160cb4195813304e600ac0aa829909a60cec360800120f20a9c180867f0c51000614580cb0d861adc2c68155083605e40d7813f00021b4c1be833508d213441878ead1e2e369c83583872039134677a8d631ea6358495044699ebe0c3c829437d9ed2436c7648f27210a372c1c3903a80031adc361858309a616340aa9575108e04fc35e82b506620bc41b386830f4e1ea43c38793106a0df400084690fee1a543338df7062500066be8f5f1e3a429c6da902308ca063407383fb000111a62f88b5f05ae0ba46ce8ac686fb0df46f7904d1ef63ce47769103214a0e1e0738039043a4b921bec5d92c9e184a19dc0cb02660cac0bc86bd05e60abc832820f070e178c151811300660f4c1ea82c503ee104c2f8833b1d92255c0348c3a86770cdc6fb8f751ebe3d5c7a68d6301d20b0a14cc0cb008a062c35b95750d86003c2c681af0b06154c1958133083605e435e93c109b22fac34084b505320c04832820f042600cca1682c5ad1a184cadf4299808a4f04361800f108e106c195832d0d823bdc15986288057011420d86b70d86003c2c1858d108e154c0d7832d0656) (q (ReplayFast.packedGroup 6 0x4cc09294f5065a095c35b8117024201a42708a13152212fc0b283350c722d2c48a83cb1f5e136c34985370cce13ec8c6846a866b20cc41c87930fda205427d853709b61b7436c83b107960cc43238b4b06261a2c2fd82378ce21752090c4e1167d01a62708b1d14262a445a8833700d214dc26d83cb169617ec11b4117865a000409282570266048458e8a13167e045c3fb8bf88243049412b8133065a1bc40908b1b0fee2d1a090c32d04ae04940908a0b164a05946f28f94824304cc12b8125000253d412684d1143a23f454b812102ca1be434b8957106620ec41e8333066a1d343f688030f5a06146f1857306d603841da46f9824a18042fd8b57122a2d72378c6f1000204cc09294f5065a2c6c54784691f5e17ec48a8b408de30004099812529ea0cb408b8a0b0cbb11a409289e51f5e17ec48a8a16822f559c0008133024a53d412b832b0d6e1b04090811702ca13742f88faf2bea2454aee865d16f61b6a32ec13f07aa0d741af80db02f2037403d8ef51e36358a26ec4af0d2e20cc3c987ed09f6378c29b84150dba451c1988315046218b2188d11b02f2035c0d084dd033e46f41e941258cba09cc1968133024a048c0008e210cba1694a7982570d1e48a43c7883d0d2e1a54378868b062228e232ec12504ae00041968e21024645cc4f4860103da2ef2092c123024918e634585fb0d2510c619b8236824b00040928a62838f1ffc3d3843106cd0496270868f000204940e342999ff641f410b9030838f0cb40dc8270824b27cc0e38299024a1adc19886db1fc21b7408a86390be217ec03f8563065a19740ab8d6f2a9229c232ec06100f6036c32e8a708c7313842918468824b27cc0998a5909c2148c0e3825705ae1a3c09293970c0217ec53883118d824ce48b84125895e049427085230532071c1ea8257049a07b418886f9044a44841b287a70f561f743f688030fb613e42b6843b1f1e18e43da46f9895e138429186a70d2e48c4419883b0fba1fb440187db09f215b421d845f15b90c4629b81e309c2148c36084db228e0f2c23485f10bf61704534429980020a6418884e114cd0c46270868904ae0cdc00081c705ae1b0425f89ef21c2297c188922b0bf6245453043118d4e20cc4188793105a4434188858f84621fe214cc25700020a643fb8a668533095c099829909a229da14cc7f714b9071e09181c7026629620e3c123024a046414c81330002533c12b82d70d4e1a3c25786f10d2e4e5c918883303c61e4c3ee94030fb616b438283a1074a071c3aa91710b2604da235c6b70ca21b6c23596ae838f1a5c0f18833049a1a2c416858f038e04dc45086f50df11d565328a688e0b299459546f1948a151e30289f289a314ec8dc44698d2e20ec40186b712ae10c6aa0856e883718144f7438784620b1620a80b28533138400084e52d8d09ce0f18a6484e30c2c7d4416d83da27ba089ce710db9012e51d8b21023626ca022c47f085500ae3f987f10f3221643f0400f812209fa000c00108361b0c35b86c1001e155436e92a5108e49dc1ae936d20d2451cb4c91ff0c59003e02280010d6e55d4007811302660cb4025802b0a6e572c3d387a50f0e1e4c88693af179629d40b282728057003c089804b066e0cb41958001083600ac35b9575008a04cc361858326da135c26d9147096a11d4138816d04e605949428b5e84e7048c5a242718d6e55d453a86b70d86160c26d847509ae12d48a3936d066e106c0b6c68902da20bc9e682370c8e01fc06d85f1042617a211bc367247248aa0b6c6b72aea1b041e584d12d1a3a7a025ca7716c2048c022c133001e011429b8555009629dc60c852102ca05b48b68b6082db1e143f590ae8097003c0898001008a1adcaba853702660cdc16583670f4e1e943a6910d2346012a022c1330002106c35b9575001e044c36186c10b064db483484db228e11d40b68469008a0cdc16583670f4e1ea43a68835009648aca9c84d11f69012e5a28fad1435011653b8b6105ae0bac3c6875100950006007800102660cb436186b7008a08dc13982710a6e155414c897d09d229e214cc29913960b144d2429989d2306c2f18b6284e709cc2aa894e846f044c0078045046e2dc44138273865a1b0c35b8270846f003c089832d0266000402286c30d6e08dc29b82718b0e28940cd96631a5108de19b82cb046e13a44b68069133108de5a28a1b066e05947d6874b221a485c3f0404b9f5a3062022c1330d6e1af4361832d0096155429b800f008a277c6fb8a7716c20e1c60c4045826600040078113008a08dc19c82cb04d3139c59642379342271c4bc82d702ca587c8c995ea808b1adc7c280451342271c4c3897913ae05948ce4045912e2864ae587a70e9a04747d68b42801f0cac514832b0d6e1af4361832d001e55d4025855517360cac58886a306561adc00795750d7a1b0c000965f0a8e04cc196804b0aa6288c2f886c1046e09b41348271008a0a6422b8a9d135e2de41398f85172218cc46242998d6e55d435e86c30a8e04b4b2f8431174a2a744d788d711e6088c698404b8b0610c42c340458266189413886c300961b042ab82990de21a0433f84d900ca0e4c022845a8de3003c363832d0656155c77b80010d6e55d4b2f8301248218344d7827389ce2dca11bc6b7001e55d4099823704e61c1426d85530532) (ReplayFast.packedGroup 6 0x392a3aac05303f90a5629294e0846b2e445e093af186507260e4829504691cfe31f85a3048218a21b9c3732b851c4e195824326111c16295812327d11be6307869e8de31014abc85e100623db406282148cbb0254a004319833e0c6448545f58186035c25441bf8b2207b40df4573a306553478a454786520c7a276cfcd0ad63f3a26ed4bd152e07ac0f68ada89a30ce44bc8123134111962328e52897f138c615446b8db6409436e4459a2c2479a21cc0fd0951106e84e92ab2ca50ed6917822e8623090cb2742718a520eaca46854a84af18d43198aea83c307b48b485f72a0106fe2fb85b28267078c3c440698482168c0f0400180d206fc53a800100d204cc0df83b506220cac1388b8d29f230440b286b70246587c3c2878d0fd6485c3a8825684e301a409981bf182e09c40b28069037e4532138c31102460ed40008069026606fca7c832b0d6e37e43a7874b0ea61d448c387df0fd61eac1b3833108361a9440c8f950d5e14dc13886dd22dd09c61388cfa8837587c5c241bf8d6e0cb4195813300020c441da86c3083610e422c824d299e1b042f18123095e06fc352846b0f1a1e3c3c387510fc61abc3d381891bf221bc267836b0132038426f8043088244fc34d80a11b161c5c8fe91e7097e06e40a881551a5d12fe25f8e5d02a6352225fc12d135234c45d2845a88d7048c1779575037204b44c181ed135a3e14a0f89a6837f1a9408d87c32a96138c3f287dd0e7e1d4c3c787ff037e1e02234c11b2c35116635b95750622106c000832d037204b44bc84e32b6910e60998a59083604cc00086b706220cb4aba8123037204b421c443f89be3a2221cce8909c6271a20dc13300020cac1888c0f1716178c53143b5876a04cc1968bb0876b0cb4188832b16da178c51d43118d6e0cac1888001026628645888b4d168655d44d0831389c6463a188c06916bd09c6257886f1032378c26784df0a7210d42d6804915b9095eb1f95f129fe0cc46158c11165e550a089c4ed29ed01a6000832d00d2044c12b827106220c4c51a841b13d10c4e18882710226095c034831309d60ed46ac441ba63644221dac605065a2a92189c31104e2095c0898069000204cc1968baf02ca0c4c3028aa086272ebca7983d50d1e0ed45d182d70d6e45b420d87850cca1fac90b84fb2a820c4a20dd1a122d90ed6a2f8bbe866b2704419431184e2044c12b82d700d2000409986b70d8245b43c287eb242e0c4419a83b528be4f84332868b076614840b283131c4e13ec27e8331046214dc20a86dd1f3e30921dac6b7026601a4089825704e20c4419a80010c0a2af219ad16d0f0e1e9c3c7883d0f1a200c3a884eb0f4653fc1b391a7066214dc36e8df68623044c034825722da1e3c41e8271000204cca6794950836139434b427180d2044c13881330002533ca4a42bf82b21d5c01684b702161c94ae7427180020cb413882bf173e0cb40008257022601a448a8bb90d160b5c19693e10bf62a8215fc2710002044c12b8069026645b43c7883d057e0c440b28bd1122a303431c8ab28623044c034825722da1e3c41e82710002290448a8a610c7227ba15fc11300d2095c8b68785242e1fac16b800102661adc18995f106620cd41888a670dba533c15f4335800204cc6074311822601a412b916d0f0a0b5c3c687510fd609c435385212322061c04c83110872378a188c11300d2095c8b68785242e0b5c18983312be21fac00086b7066a0c445d543358d861b0482887690be21054a9093e084e3044c12b82d700d20004099832d0d6e09c45db8a5f181614840b2916d0f0a1fac90b83132be20cc461083118dba0afe29b90ae84e300041968bbb0226095c0348001026645b43c6878f0ea220f4a43827114c23eb46064271822601a412b916d0f0a485c000813314c609c40b28c0e84e30b5caf8846b1851095e1958001171604cc195800116fe044c0349494837f05340a48183031215cc073803b0e6610fc38941258c662de2089c069000204cc195832d0d6e53d450c8125161a2c140898b0a82731b744018537234d044e27081211002469c7b387e50a6e2c543d68112824b00045a68133168601a450c8fad0e9e1f7c090c4e110dd045e32888408207066c7f0406f81e64b22034c00102660494a7a832d04ae1a9c36186c100d201fc47688e311d22224270816508d2045a034c001024a1a3c196806913a601bc0dc868f065a09c2037c069065604cc08180010d1e04944e9832d04ae06fca7a86c30d6e1b04090806f1919040e0bd8111005e0c42037c165027e3d1c77a8155020604e46b1915f00721c34257806f057e2c7458b85f50c0a137459242bf82ca1fdc15f8b2916a2181426e42bf82ca1a9c15f80710c0a137408b42bf81ce0afc430406f80722a2c5488eff00de039c43041bf824a000434789d3026653d412b832d141628345098a1109a228742a38468824353d458d8b3f164e2a3c30287f708d22d1a08bd2310d2e20cc3a687dd0fda1f6c6f18f95086a105459e909f01321162034c11500020cb40348061037e055c9b14069824a04cc034811702c6284208bc001024a01a408b813329ea095c347832d134604844cb896d09a21f2423489811f5e17ec48a899e82430494347800100d2045c4d1813329ea095c196811d1416134432e8a1c822f0cfc4cd40698002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125600b8494935b005cad5449b802e126a4d4c0172a5d269e00b9534934b005c9a649a3802e4aa24cfc017236d266e00b90549333005c8544995802e47124c1c0171b8d25f600b8ce09283005c720492b802e4aea06dc01701b523de00b91148067005c01947c3974224ec370868510c6250447b8be1148a2f6459681230f861cb248cc32b12551f0e05187c309c6245448c81c7065603043ee92f117a525762998513802e155428949538b4255624a4c3ab136d24ee5f3893b12834dc4431493b948a2f647c08b2c9257090ca8949198c662f3248ac63515cd244608d8fca90c7217c43148f78a56148c52048f18662018a436d2f710d9231e2af9350918719147c8486d8a5e21b243ac529075624643318665265a21d2458ce0928451b4627486d0914f1474257811f237e534a43fc4d32d0521e62cd960e90db005cb68486390c62dca434c63d022d218e5e98b2d0e83178c522472daaea26f2368ce0928a51b3e0b2809b030d0e2619683888ae30b5434145138eb64a921bcc24329d602e21bbc0ad00a62992103c207063659a2103c63d084a02dc315859b0e5902be78a867d015d028e35180a317d102be2988425016e02bc28940a390be028a069c68301a3005c3a040c18a624c72051c6a517a5019632886d880c7157ca3940618c7e1b12012c6412285008e10885e8802f005c01186d1060a502a011c571002f231c00b802306061b4200bc87911ee00940318061002e14644a084e3023e525448886cf1275018e01291cd11620192030c6d100c623c2011c207004a005c28c8941014621b443f84e12936218a010c2171895005e83480250da2034406080630042005c069812b26c60de445886e5069a008c18080610cf60ddc31f82ce86f31b449c888b081a71b44031830324ea230a032c0652921008e00b802301a607e2094c63f0c5101860318061125604a469a82171a6d04a610c82231d35009601288a681a71b4419680170046331443440cf89d204741384025922a1b441818879004a24543688303019e005c010812926c2034c495837b1ce9034e00b86d10606008409480c100c601840698379015619148b38c43043231d21bcc0170da20c0c010812901a618fc1bc48f185ba23661a1830086f31b44196806322ce0a2433d925c81a71b4419680c100c6018400b86bf0a6602ac144837b1cee086469840cf802e24543688303004a008c66281fd0c86459c28c887912ba23dc274949a804b0344060806300c20b3c62b8da918ae00944ae806300c2034406082cf119617c446c89492d5223da012c06300c2034406082cf18ae23c436886eb0d0e009436283790c5d009606886d101a6033c0128021004614bcb5085330856527c12580b291e3034406082cf0da2008400b802303f223c40d8812912a64d8c495495391ee07a446c492b80c601847468d33043a3a3a478c0d101820b3c011801703f224ac36080a90da21bac1c2895306061b44067806300c2008400b8129068605d46988e77043223c24a9c11526c64d94368492b80c6018400b80231b52458c4ac49299d3634dc10c8e8e921f14d436246d192521b4446380611256362448793a91b6924ae49588c7043a4ea44c1492b8da2231c0688063277e3f64924890f20451bbe6a682171a951b4636886ef12a524a6011892b002e07f449486d1132a24524a9c92b125225f436889150046266c4cc895293374ea4463806300c218ba4cccd85132b183c185498392fa231c0318983028a3fbc10c90229307018c78482191e1d25f6368887892df183cb2f496da3be1c1c86b496389ea10aa4a9c06112433a946a481431a611b4636888c6921f018c0308223042e3662368c023002e245449081fd121e0c1c06880c100c6018416886d092432454183895d121e254c49088c700c618e4419883d0f0e1eb447b896303c64f141744963918e24844b682bb11b2258c09b496d9242231c92f8638925324a449549638cfa230a487c91512da0c1c032806312ba243c2cd911312c525b6031833106021a0446149678d4a58a2494c06500c2103a493c59108b9249696f9082923318cc76e49178c6616448ab491580ca018c489d27509b1081e09f80610042005c0978206921f0194031890b8b3619442f7490784463662482c24906490c76341831d2d05240619483492a6229ea476c6270c5a0ab4b4148e9a90a0bac33686731ed5238e2cc81cf0b81235e00091d291a3013404048ad95022b4a450ce2902fe3a1a44dc0932855225e35886bb0b05224e3028cf491171bac2c346059116568c5f086051581222e5f3968b158d222604d8002910b0b9c650485980020a223dac04f039e1ed404080c524022164378806a91030f6c4834861a1e243dc1eb910290b3073c02787b5010202fc6c98061103120de38a81348a0f141c23e95d4905b2c0c15d8bc6904f0cac18f481989b24f0434087f08f6b1ed402781cf03fa5704920964e90030aec58047fb88be10cc246924701411f961c687e48fe35564b0147b5839e013c8f187b48fcb017c237920c8fc31b8cb1047c989761f223efc725096a51723e4c4b900651ed60e7806a8f4b136c25985668f47191413547819782567c5e2477dabfe13623b4c04f03f90436086910e8ecf16340ce85828b0316542c08d668eb71b8c55b4757a21e171223fc0b908fe) (ReplayFast.packedGroup 6 0x43d21cec42907390f061c983c11acd37ee3198c049bf356541404df78c7a3c9448386269bdb126431e91429bd7271431989d69bcf436c6e583e321a92fb6290852717d9077e1e9905f05a603640ef4de58bbe18a26efc6572b012e064c88a0315be2bd41898af088431a943538b8083ff108429881ff006537762708c289bb313845fa48df91be1fc26ebc4231e49278623e862a93ab13a44ea47218e4244b420444bf897e278259dcb3b13b92e563538b949b9b095c57c863717f5369e6d389909b8f18d46184da78c6a275a6d1c04d2269368621180b29b0b526471b43fb8342136a132c09b04c90fde6c283fb07fa0fc41fb8dd09aab57249ed93df1aa9212e2cd884a94270fcc68f484b9096284c0194d9d85a6417c78f4d8d87de0f8c8434d359a66085c69a4d8587f636141f983eb1bd536166eb83f921d935f655e848b15590fee1fd8d7d07da0fbc6f74d7d9bce0fd48814d73a06205147884d49a7ca3522005c00b0c51359607c960c920f0ab412543fba1e243a41fd8dd2917f241c45f8d89043a3fba483d023120e3f626b1cfd51c6a095480c4d61818a03540db4039807200dc0014d599b5a0f5c6d74d55a7b637725d3cba71aa9355e07b80849aab370c86483e32179353633f839c9a9335248594d4b8a56147452d4d499b820f7485d4d39a4ca0bf2698c763045d2956292851f0a5a2952697c767258934a6295851d142133ee217843d1ca133863199428868305941a04c8d8d261c66419883510121c62630c09501224aba62bd375051130ae33784ce984b02540488286983f19049de969a959f08747cd4877843a21da53eca7d123a07ac5674a358aca28d2524c16129fd146e28d8a4890eb138443a453f8cc214fa1ccc47d0731306e305933c8047167c011437986560de2210c5310841286e3718a1a9823165cb72431b86365492605c28f1bbd0da6293836888cb0a4c2324a0d81222832326c0d52071110e1d284428a7f1aa429f439987321932601c3fb12e92ff631f961c97f314c4b554bf781f6307a5f9c6a722a92706a9889c097e30f3cad845518d021544a82499986b60d644cc49b7a296158c4db4bef8d661adc1404bd18dd648ea5e5c4b30a9a52a2525c6eb03623eca28dc51b14952efe2958529141d2ef6291852b14c52ee62708b4c90ef0a3c43b4bb787961c943408db709b52ed62708c24939b13a44e64aa98a5614a452949eb8a5614a45184295852a2aa429389ea976714ac2948a4c96f714ac5bd4b3f967e0a025d7c0ed05092eae296852117dd15462a8831922f52e9eadd8dbf07d242e25d1c6870c82382a5cfcf2b0aaa3dfc4db4b9d8a5614a45274b8f8cd613225c6d64f0166195c2154b65a4822d9207fc0ff27292e2616381b3065a0e125c3d53715252e1625b96048edb157c3b64a418d6629025bfc64322cd170e83085c296f714a44f54b4789c2308a4adcb4712b52d9610a82a305012d763458c3696a3031406c84a69697164cb3747718d0e1dc20d1c1a30acd08069208200968f17c482c4b41842a57049a34b3fa92e0a12597c15b00de0562595c0c701ae06ea50dc35f143503fe3da840e815b02b407f49cd89c2273256ac2dd15a92bce29786c495ab384418049cf95aa3e0457945fbabfe5a1a2f9c9cf0bf617cc274898483bf077c3154b2982b205740269470964f19f42874b238186031c2b34b1d8a1e1aec3414b1797562cf2586c35d01b52bae1a9835501b52b7614087550509290635f858c945b14aca62495b8d1e5a34520860112b61a3c3028aeb15921a2456e898709d22c5c7da45e789b64f0425995ff2486179a4adc68f148218044f98b0d15791f8647b8a2d01b5196e32d87e112b51b3697386cc962f047c34a9477262620cc2d5867327dd2c4e9a8848527a12c367c08fb496171a9ca6c4a418d1e2904b464b05835e015a520c68f0c0a2a5c1e58a4115d62b944eb8c3318261a24a1e8a6a95d70f2c2aa84da95cb1534a484add8c0a290603f85f10e4a0f2c33e84db0bd6155c2a9821301b623dc03d9548831714840c5495b8dc6256c47b8a40841b0d0c1064ad38a56147452b4ab785c20bf2559d2291f8a493a3adc6e30eb50e0e1a683828e9f53fc3a787510e761eac0a6822906d52a5e5598a9718392ace291852b14bd2a5e3478a8f89c245c2545c32b2c69284e25a8a12825704240954a7b8a3a12bcabf916c94ef14cc2c64a738dd64cd248ac91517c129b6329865501b5299e14291530ea9298631a955a94bb0d24194935127a254947e0495b8ab6256a1c1c3030705294648c8ae694835acc06d4a3d85ae4f823adc75b0db128e60629136836b031c06b81b4946b158c06d4a339aca3e1c0a28ef89437156c36e47e186ba1f8249dc75b2a1121a6212886890c74b4c14047c390c61f0c1a4893b2bca0c1450d4a2f8c0a3452516c1b30b19197623181970522394a00bc0170cb9226e00b889a9033005c40c47c9802e1f22480c01712011d6e00b875a8fe3005c3f847df802e1f7a512c0171e1511ae00b846a9447005c7b04a1b802e54aa50bc0171b990e0e00b83828537005c14d470b802e1c2a2cec0170b39284e00b8fa280af005c02b4a0d802e5b82504c017273127be00b8ef093a7005cb4949cb802e5a624e0c0172a750b1e00b82c6936f005cb0a49b1802e578a1a2c0170689)) (q (ReplayFast.packedGroup 6 0x198c51e8981167a3cbc419948726e62cda51eca21141e1a9c46084c7246128c64ad8a4f13f22de46038589024628f24fdc8bb12b60a545328689285248ac31a883d0f5a2d9c12bc2dd13f628c454f825714fe2b4254fce31233e38922d6c12305de16b4a404a319632048ca258a9e93f70a5451889fb1c62389419882b70e012d9e4ad922b107a1eb445d829515222e3c594cb1928ca2d9a548d22b107a1eb451895cb144122ee29488ba94e7166c504458fa3160cdc2c748bb8c66256c45d49f18c6622ee1d586628c03180456889f11175297611895b68cc732343318661257129369118188941b5aa44fd49f99e4e2d4a4e1c1b11dea2ca46d18bd10d8629ca3bfc77f081526ee4e183a5137525261d3894893e318d43198ad09303048c460494d8a5214ac4fd48c19db2198433693e0819f2d4c50c8b39019e268245ac6852ab1201e2d18d1c8a37295428d475d805e2e12277c63b09dd167e2cf8e0c873319f41cc460b8b42375a2d7c51d2b15160605f8b8881ff182c07f420794ba527a057c207015d13be06c858085870394161431b81de283214ac95b13f2299418d832d09de2dd452682950eba201cb6a8f33103a48cc9188ed9101a198c26385ae900f4d4429b8a9113ca22d4403838313011d769a8853711820e0c4f844ef93f24f4418d8a6509de5b543ae96a513f20c6c526832d26a214dc5a688fb14320e0c40389a08ebb3c9c00a865103da0b5c3ae8e4089df27e418d832d14ca2354a6f96d51e6e3cec3309231129a30741c184ef13ad3cee91986a717213cde57e93510a6e25345358383100e37aa799c6a715391c66a6e88331e5e21d4a6e8b3307561c625bdcb7b18393cbe9478b089e4f18cc59c4e1f89ca3af2544d0f30db90c6e532831b149a373454496a517e75aa45424a89a9ba2a4c6e68ad7117707ac59a431b93f22994526831b158229946e694df16a62e445f981e915f10c6e9a893d1065222ec7e0949f07060c6c4e6812d26ce3212526c8d513f3256c54489f9149a3764b528ac89bb318cc6034a8993f2299461949f9949a299454496d513f13386a4c86331bb23af45274b7b9f0229aa555d4c51bd52a265778aab151243845bc4aefa45620cc3c38bb328520054b0f8a6a95132dd45444aab8c662a26b528b7b285129365268b60841b0c0c1064a4d94ca1a3c7da8a4d177e338459c4a4d94ca2d4a4fcca65149a27e45558aef12b65aa4b528a88966b14fc70f923295572d844fcca4d14ca256c79989f92a0e3c9c53fc6332896048c4fd49f99e5e256c91588330d46536456889f90c663cfa526ca651866299457c895b14fe48ac41987870d121a8c5d992330c6e2cd452681e928a129fe555852914fd3cce5bd8a7e9e5f5b5c5df4f27ad4a50a44fc852d15a13c6e75e8b569e2f4d9c6cf94d910650ace15983849e2b1baca524f0f842617ba6becd7d154d1a4629484e5074a1a4225bc4b7246d3a6e74d8b648ff7038c3fd4f0b8c8e590a5c7d5cb16f11a465c788330d221984a9f4b8f8fba2e3a6bccd7916492e5e19b8b968a0f141c3134f0581b246ba77fc2110601214633e885096bb1a4c9158b5c9df3085c8884ef5860606c415f4edfa35a0bfcaff962f09b11d5e98887569b4706c476f8da302b92a6e1818a9a9de70dd417f4e0d85be3832778cb6506013bae1818a729dbf06c40ac4edd8606056a107c20f00150fee1fd817c9da31bac1a693d11626286c5c48e4c9acb359496b49679d8a2d0c4b38b389d9348c4762cad70c6e2ce275ec12326a6505c3484ebb83621612758c0f505113ab632182889d4b21bc5a1493192623a92583c1a7035a395a17ccb0705f13a9e36182889d4b14642894b8f971e20124eac4e113a93a6e920820f10c53a462ee912d1e3d39ce27489de95e74904aa94a838dd62bca458c4e50fb5033e06784e90cc622c212bc257150529fe34486a3245648cc4198a8329b218cc53f4a83950618dc5554e479c8e2b7a206c825081a1f0a400c801158d39be24d845a9cd3371c2708d8c8bb317649e04e5d812a024405f80cb2581396e328964e9caf59047264e5386be2c32728d3010ebe0a1255dd20f03912abe169905f0c552a1e88584d693eb27d4557809b150d27c64f88985100e2aea400c8011789393e55181769c9b196432b80da9c8f18dc5bc4b7596ea2b021a7c6e5069e58824d5c4e9135539066008633185938ee18b83871bc538e60f58abe9c07126c22949178756245a5bac633155919a6542863715590dc682690152be6085c1b890a488431a4c91988330d4a19a435384211012152c5ba4bf597ea2c026d9cfc722b936367018c1c9ab336cc6c68d589c6f090ca614e2b8a664cbc2894e2981b628d41af81a4908b211440e87e3101a30ac2da4e238c5a189c32c915c9c43388c740417982f2067c0d086dc97eb18dc6024afd983a18cc5fa439d8f920e72577caef15f9387e3318abe9c3312146b349fd8a5627f270bcb910c6a2b7a4fec51d13f92b8e571863517812ffe31986ae95fb2ffc31b8afc883b10742128d669c2342042638eb09c0b029c0194dc79b8e2c024a4c9491375380e31a8af49a9b1a046a64be39bf630c2327c5a10c9e375a5ebc6632365220606280c70cbd21865eb84e517c50f861f094ef1c0643b41ef90e487c3218444090e907c2438a701c3eb07b2) (q (ReplayFast.packedGroup 6 0x2b9c7ab81e9296118de1828ba1060e26f45538b2d0c6e2b9c15d81e91ed2291246fc2dd0e5a2fa4342954f17a6047c3a0c4e3148518de3968685125a29942ca864303ee07d446f8819161a598a1e2c0a30a464bac3578bd30c6e16541e28bcc8e5b2cb43a08b7312022e849b8872c92030c14480472d8dc21cb45ec8a4902362912524c74116e62a9c52882ef0f1a1e1c3a887a71c822c9c5248a4494a307a452841c78a46047c27181c71edb1e1c3ee8f6c9f0b1824b2f474198c626f4522874117b2149c37084e306262f4c596961f0f0e231c0e38ba08e83502c3a0830517413df67bc8be88e832cb47be8be9266e1d045e94f7d965a4f2c4de8f79866e24445224f758fba1e1c79f85ad8a5616b27b8c1e305293db6175867329a53dae1988b169ed3046ca58836a9ecf30e45e04eff8d023bfa7b0caf105762ad27abce41154d3d4e19582432111384e0fb81f50065275601c8070897f275425f432793520c9a147c28f042e4fb23d9c3d70e2e1ecc905838d03820ebc2e48e129e9b256c10f8ac689131acc2444c0b8be2597a53ec1c31816085cb64491d94fa247458f81e915c12c8e26c84db09662c8a7a2c28705120a861508fba9e77024404b84569e6f256c59a4d75828a35d26aac4d3227120be1fb882f1aa929763388a5d0ff13cce05984ef22b93cbe53285952a3219046b380b3018e124c229805327f535463438dfa99df149c357875319de35440c14f0bad7a222e2a6852f11153ac67589593082d3bd613381fa9dbf20cc41887ed221a0de2107d241041e080273ec12d1cf93b6698890609d63117c21788529c9b03dc07584529c93111cad2498b9c9239344c54e5f83360674a394455828e11540a28e5e92432484aeb4e4d85762642724c2bb1365372611e82869b8b37141ef8dc89c83494c57340d981b24a7271cc085174a03cc91f4e19837a03549244e0da6023ac40424e03810a03dcb2b4dfb8c8244626f2c2a52811375e23c95089b8711e432f4da38c762e1268ec485258d3386815846d206532364ad884c98732b0415d8af897fb1254052914297db000416f95f503ea190c3048e9b05f92cbe5978a64914322847a24bd193060a225dfd24124ca0c7a5d9d5f5006607dcb4d459f83ea167a5d7c6430b3207d42e24b9f975e2cfa3bfc4830efd230e29888c294872e7c7b3427984f2290a5cfd19910dd2e5623c8d66971f1b8c2c74b8985c2510a584c4b316112e162ca800a96131a1c2ca8b0896f71a347cb4b77a34e29d25b3c60f2aa92d6e23d8a2296af073c1004b378b3644746f24b33ad1a184c7f84b2982c22c9e195951496330b3458c45b7a91e16da58cc6050c363fc2565c5f12d1a179c30248bb959617dc61c402b866e14ec45d8165005528160918a04955718d45554ad185762b5a0f8c1f123de2a120f8c1eb03e22a4a4c4c635150917ee34285fb05fd25fe568897f03da26224fdc1652c7d2116acc8dfb13f621141d59174922f14a448b4b1785ba38c2586c2d314412c2621288ec95df0eac6044a55865638da28dca550a3527ee40e880d1f4a27ec5ad4aab8d462aaa568c1f12ae52ae69e8834d1dbd2aae0f889fa8a372fb428d4a7d8b4a29f2554ca6d207d09be305842304de08f470142778c8a09dc00a4285812a02441424a9fa6ea4b2454bc0f708b52a4625a80328bcf0f2c2f38724951b067491b4a7f814e1e8a537d2fb221d167e2cf82df03ae01a2521c3612bfd28f634087f0801f02540074a3194da001a510ce190c4d28562118032941f496c83f42f99b860be47244a0d896615ca4fdc81b26aa2afa20ec42317e10f1631e841c87830f141e043c98c36184c1e4840a93d7285481f8249006526ae30d8d14933300c4a1d494d89c226aa4a3c1fb0529230631a8e38917705947ca48a58a562862403c63d0656090c2ed80a7014a182c04889a9138251f44cc8e4d083e18aa38cc1e3153d1b6e3758ddf173d1aae31a8ad68d231ebc9904663814e4d221bcd3b31e164d12057c42501720de433e80ae8983533c5a18b4d09c214ec2b74421874e22c212bc6a30d4a2ae200ac257002a29945fd431b85c6201a067c6a31729005600a8a6504ae2a5a00ac01514ca095c0678bb312b63b34a14831b0db64dc4952855526e61b8c21086572b720efc34589470b1d0c6e4ad88a514de1a442aa86e30b1e0efc52140158d56256c53282570cc613046e6831b0246005457782d7186616249f046dba85226045ab46ab84ae29945bd89f88cc7095c5328a6a819f256c532825717664d9c33188c1019d198e532825717662aac5a9460180020cba19ac3352695163e50d8e4d0db21b6c2ac8b0c8a9f0eac26744c194ca27e212bc4c1293222ec4ad8a6504ae2c5c2c782dd06ae38c42a7458f8982526445d895b0b1e198c51e898116661c64a37458f8982256c5328ce113f1095e26094991176256c14a8a650d1248aca14883d0c6a1eb412b922b107a1eb45488b290b1e572c7c08b768b1f572c58444c19176256c14a8601177e27acb54894d0c7e0c6c2608aa9266e43ba18dc2dd06351306295922b1062443434486ab14420b5ca2f858f098219d2300c8bb12b629944fd8a3105ba0c6c2a7cdcd0a9e26043008a8c8a9f2834507431b8bb62ff47948e311c4a0c6c00d819f02ee5a8423f854f084e2c9a518c95b1462) (ReplayFast.packedGroup 6 0x260c71a885b205e04d481443af87163a7406180c5018e260c71a80f31b22236490d9083028e40c21c5c0c3018a031c4c18e3501e6364401b82fd0d02236442d902f017e32fc085891511be074c512838b03fa07e42d2824d205210f409a87b7075d237e06180c5018e260c71a80f31b2200dc07c901f10b640bc46c80dd1b523f5483f82590e121c5446f80a0922b03e480f80c3018a031c4c18e3501e6364446c885b205e01546d48fd5205241fc12c925b0269142e21e958521890c7617e867f0d02031465f824d04a20c721b7c85b205e40a4496892b1b225b0c38391f30f5e3c4448a91e7204e3d3c1b78e9d1f1a105e2ff84f50a16105c816492d920224ae0798f8c863b0c7480c49159f1a0bf446c80c7018603144c18e3521061c1c8f98f1123ce0c647a749019ae6364246fc43d2051236642d902f20620fac814485b81f63e32422cc890d891cb64ad93d2837b06740de435186a23f82350cac9130e2af43a08ab48cbf321c5af461f9cae197a1c3d61f0f0a1fac90b8de3070e389a2e7d5df167d16de9218feb0c5514165eb92b889fb0bb4a47878d0b6a13763f18c2a858b08c416284fc897f2204042445781e6366a213d40d084e136a167cde7059e3712219c5df05624802215c1230b6d109e7ce84b509ad0b3e1fc83e721a5091e5028ad8841b2fac0bb417188562a5203bc3291f82092416e8077177e236203bc2dd0686551c03b8fc1048e0b7448496d5293e0d0c194869d041a05c416786b90d621a1c420872d03f6194c5368295084e14141c24427801203f422b42cfadaa166c0b8820d084e07ec14a800505ba1a0c167949e884f0b741a18f1f20b2177c1804171a93e0b742cd81710d621a0c10686b310820b3e1a1858b0602179426d41718b3601dc7e0869d02e217c482c8605059e4d7430e9544859f1a74b6a81710be241647da82cf03f604b45b88c72859f53ec350417186520d0ca4f96d50e5a08340b8859b05ba1a74008910b06021a0c35c8b711082177c644420d82e2585c03b8fc1048e0b7448496d5293e0d0c194869d0c3e189421382cf08661b1439683850d0e036c2ff829b03f628c414a820c886705c416e859b0d621a0ca4f96170dd6058434e843318762d7c5b88a75182e309c29d888e886712b44ad94cf09a25af434b88330fba132a215c6a12d2253ec56c44279f82585c30f81710b3601dc12382dd2daa527c06184270d62442c3414427818e030c7e0862505ba2424a4f834306521a743628177084e00bc2b3842b036612541c280092285109e34381fb018e030c0bb8011005e10ac7bf94cf041a256c2138cbb196e32b463986c9129d109e106868713c6109c351922b1e2e31f2213c4dd097e3c6a106c68703f62dc42e74171ac2e166c7e0824705ba2424b6a949f06861a740b981710866109431281cd084e143406d929b0d0607ec3588015041a2dc409685cf98e631f426e86a0886712cca4f817105ba166c03b8fc1048e2424b6a834306521a74287929b0d061ae435881fb10823f6c536820d025a14141c280091256115c00a8b7118e6320464180030d4210cc5764505825a1ae407c89cb130603cc22b801516e231cc63b8c430006088c4fa420d835a083203bd49f05ba173c27f85030a0a01dc2cd8b1c80ef216c35d96d50b9e0ca435a80c10686146435f8fc104920b7434e8bbf108a0c0c10680771ac92116309968d03f604b400a8b711d32322c42286a090b71aecb6a85cf040e527c28281730a061ad435f834306520b742ca929b1e3e359c44092a307020e141818f2c8b9f0ca41a1949f2daa1ad439686bb05ba24240bb910b003600bc53985ce8e5b4a4ca1c46a195865a4457d45259cca3a12051ca4501462cb2182c6af298e48ca051c30517ce256c1828be7014600540f1812305de1e3c41e8f8117b248ac5f485890d25028e1828be7125a028c5f081231f022f6429986a10a262fa491588330f0e149417746a1860a256c5f34637a28245b2292c1e3183d0f162ca962d0d0e0cac05782431c9602e46d089c113522d547948aa3221629ca051c30517ce028c2d287c312b62fa49158f7510650c16292885b137a1cb45f483c517b20c1405184e3148a04745218bd30a6218dc461891519dd18de5228637060a2f840518ba10d422cb2292c69d179a0f145ec8ba10a4a0c145f086330c6e028c979485b948a2cb431b830517c2028c1848ba10d433dd480643c5878a291431b830517c24f2c4de8b2d02362a9c1b381ed296118de198863716e62c5c34e8b2d0d4226f45d08a4502362402350c2dd060e0bea31bc72d17d20cdc1e2c69d17410c1631b8331078a26f4182872d17d20bec18482dd17420cdc5b946378e5a2fa41e289bd060a1a84aba83092a3e2e845538be50c6e1a348cb885510b61e1c3d68b4f15ce2fb45969265165e52e408a916d16e51a861e289bd060a1cb4aba82fb05fe1acc33f951f041d18de29b872d17d21ad43738bd90a764d3c5e943c5965a0f145b9863717b2165446f4637860a502a1e2c30528160b5c182872d01462f6431b8ba10dd21a8408f84e30a461824a5f92eb22da46445e9878d0f1e1d441e28a4515ce230c0c48441179918de3968f7c860b1cb45f48b2d060a0c1c5d089bd0c6e3de45b946378c6e164c18389bd165a292446f8bd894933e1431b4901954e)))) (q (q (ReplayFast.packedGroup 6 0x1a2c214852303ee26c2291cb110d4e2ee4762895b1b09043e22c8b110d4e256c5dc8595094e2ce42948a650d0e23ec8d2876d2a9e10a40878e131d91129e3b0845996a611645a68faf0a46028c2538b59290e23ec5a98459169a3ebc29180a3094e2d642c888331012152c59c85330a262d843518499107a1eb43f688310d161cc45a184af0a3a19d416a863d08a210546f184f902c214dc7a58b212b9653645888f2915ad148e27283a70d2e20cc3ee8e092a7a1cc459c44a7879611645a684a715ca2d0a253c68f08b22d347d783cb094e0dbc0008b2109b6136429b85550d022d8491593d30b5e13b619b8b10894f2b945a184a709830c0c4e144a791aa2d8434489a109a21c0a22cc4a709da2d4cacd887516722d64a43883b100620cc3ee852309c201dc31e8b1116162b5c2608b6108b2231c4d083391d4913b65a98b59290e20ec401959b10ea2ce42768b610983148c2708569141a1302276cb212b3621d459c84e1030a04e450c44a7894e256c2708b530d2e20ec40188330fba21d459c852309da445c1d384ad0ae654f2276c4e116a61a5c41e87ad1076200c43a8b2111ea23e450c91a72bce255c32e836a894f13845a9895b10ea1a5c59c883b1006148c270863d2c2e166c5b084a3141a2d0a251c4af1dbd12360b08331271912164ad94288683256c34b41858d8e1acc35a86e50dc62d345de8bb910be2c8450c88f511f22d0c4ad869712ae20cc41d883d0e9a200c3d695e7234e0dac243846301d214f4148845b0e4e02643d083410309119e5688a928273255c34b8331027220ea230c63b1cb621fc43c4459865a4c2c1c1444b8a66292c2d39166883714cca3643af8c4638321cbc33719190e2e4c7899d03d226121b7c36f013e07ec16683971ece2be45e08ac116a607a45998cab1fde2be40f4838b0e0a29aa1c5c38b186619449528e6887172be40f4868915664954380838b1c2d0e5e1b7809f03e20e5c56b88b9075e20cc9dc812314050ebe91586930d2e2c0c2c48e68872f027c1b7839703e207ec1668635075e2c8447d8ad1166a3f8c5998b190a320c2c20d922b16c2196c5de441ba96e20f21d7c09f06de5aa21cbcbf315250dbe4ad809f96020b3440081fb02e2027c6558dc70f020dbc2958a7486df556c563409f859a07ec400817119562c645998dc7013e30c41b78b010a3220041668fe3061625845af8bc5158e196c4108c3b0ec61e9c559822b169e2e641c5c20306624e6a04fc09f18620b340fd880102e232ac6e3836f903e2d7a145c6e527b106de0e982fc83430004756419589da3f420a7c9b728cd04ae241847908110426013802d103104162688ec28193555426840bd89a217b202dc0c903420e5c0194011a052004474e84c720610046788801102160bf2008d0292062041400883d507e62342008cf8d00223d3c1b7810523ce457c386805b2422364202dc36f0f6d004602d9029002240cc0ca8f8d025a053c6c880bd205e118c0db40bd8dfe17fc096814f1b220c3427a81092056041423a889b02620a2c095856906de014402a8e351faa022484180df0e0e02f491084711fbe0e2c81b401183420734008902d09ea04b47c69029025615a42bd814f205e3ac46c841099e22042408283af1c6a46ec32283b1205204ac1b78cbf09b615342ab8001002215e47a78459205d0ebe1d8812b075e40bc20d84da821304142fc8e35075e40bc1d8812b1e220424670841b8af63e32084d03120520f64095856906de3d743df915f0fce479c2798f4f002a042488743afa06240a41ec812b0ad2118446f80e3094612320dbc12b0ad20dbc0db439188ea466a0ccd08301be3b1a095c12b033204141c8844b0bf10e461c88d91020a1d140cc8403080e40d40958473094e1a7c9e096e515950e4671a839102123d3c3a283d506de420c38391f30e2d0e460cc812b08e61d1488783d51c6a0dbc84187090e2a04147ea84a7085a362c020824d1ac6407c94989a2825740b40cc874507aa0dbc0828f1102561004203902b1b220e44b298e350f7e17e48af842d23ce106c7a783af1f1904ae81690290e8a0f5481a812b00a2013402a8e351b223f5469185ab0f6104ae788902d090a0dbc3a283d50332100c81596530f7e457c8f38f4f08ce04aa242cf1120521d141ea836f1b2200f4242870723e6479c42d44859b220dbc03a908312b2348c91e8e34833306648144417890a036a1d7c4f50bfd06660cc8f8c836f5b0c38887d911be214a0ccd02f075e40cc23190310ad60dbc0828f11082e06547a785ff033213d40db8545029e1fd46c8921b2d85105e1d79033206240bc788856b0e8a0f541b791e708b21cdc8af902b0fd21c3427996c31b22053c20290352b0e41642f943af9f1a4a447c68f11205e0dbc6c896c30e0e47cc3d78417075d116622c8a9891bf0414216843d0bf238d23a2c745205240c46c888d987e6028a468c8d11b21216ea0d8f4e8f6f420c6bf8e348e8b04144684717a3ce3c42233c14f1f190ebe8f38f4e87230e4423388eb21050dbe4808f8d06de4a4474e438b855a40621b7d03102863c4218ec06d01450776b5e8b3a83231ce40a641059f1a0dbc81982fd018e030c062898301f238d480f838b1d3a0ebc3a28717049a094418e90191e9e06440ee824b02fe04148604717875e1c5c06180c5018e) (q (ReplayFast.packedGroup 6 0x20cc3f683470c8e16bc31889f30a42096c000836f0b2a2f7c3134551a796261c54989f304b62a94234c11b04ad096e12d8a9288970c0c866425b88d21a3c4f985510a56261c0d8888b156a27cc225825b024615b42b58ac88adb5674795860715390e961d280a2889718c435685730ada2b045ba89890dee2b1c4ad94c5130e0c0c225456d8ae60804334856d0e622ad22b6c5730c621bac343935d0ada2a722b9c5330a5e27cc5ba8ab50cd20ae4b6a8a9c8adb0ae44f9456b900a20cc2a384698d3a2b1a12dc6a30d4a2b244368ab484af11a44f98257153a0b2c2f18ac9266e2ad212bc9f308d215b43d38367066214ac12d82ef0f1a3b34795875104ae060c0c482dd0ad515b64f9852b0aa21e1c3ee82eb0cda19cc7ba84cb2cbe2b04273860f0145096e4f9852b08d20dac1b383311d9a3cac12b82dd04b6540c0f281890ad70584164938b1509096e15b81e304b615b2234c9f3157a149c09f8363037211a454e82dd0ad60bbc3c687870ea21e9ca7f818906ce0584198938b150a0b240968c708ad70b74293856b06d61e9c3a6878729fe062417581610cda0b247948a848ad7078c15b856b0adb3894542446993e61544165846912222b244788ab48ad7149c12c825b2a1915464f98a93145a2b1a2a5c33714b9148e16e85230df90a3e01d896d051d151e4ad922a8a8b2ef470f453d82ca1d247a8428b95d62c5a032c6510516019229cc68710e514362c5957a8a17148c53240b18b2a02c405b44fb905a2b22277c98b130d128e6088bb2890b4e0454b8084876b0ed4914446183da0aec4108d30888730ec19b8bc48877511c4cb443598ba34341ee8d04877f0c2c69c439f81c6142a1c5d44714150e1e196806086b71b949d343598c1e41621a7c5331c0d0d16aef92d08683136cb3185dd25050cce09188e885db0bb42748972863f27242738bd485db25ec2738a46857305941c3425f95d6536a105c97f071506161a2854682d31b1433d831e82cf14ac75e414b85ce32d2093c25f05d9043e286910a808f23d447c810f16861a94257851d02722c441058b21069e2d345dc8341106620ec41e874d0fba1fb4402873d10061eb4a9e8ea504ba061415c8333008e14e427c845f0ad9011e0b48167008e1ef43e3872b23fa1f4c09395e70e6610ec24783ef02950cceb2295e685730d3c5dc820b12b604e45908b1106660e7c15c8a92830b1164087834f17720d044198a650fda20d409c85950c7606145888b430d0e23ec1ac8de305aa10544a987711c26388a12ec165234e427c6f185390a7a0d9c1b5833304ba1e7a1a7c18511f60d6c4d0843509ca0d3c05183bf171d10d60c285890dc604e422c85950c762c440878b430a3a1a9447d86951c3a20cc3ee87ed2a7a299450c81651bc6105421a858f1436388c59c80c517f90d6e0c28589021e2d0ca1e8a1886b31fbc3ca8e3a869f06142aa8bb88417116409c8185041601942ca863b021e2d0c28e84af170e2994711841526a20d3429b84f90fde20d434b8f2b1771019637286870ca20d3c23080648417061447d8ed1065a061409c8b11021e2d0c47d8b4d14320c4c1c189a0830b04e41058b610d122c440878b430a3a12bc352818506b20cdc590895b246648ac50c8ec510660594a1e85330fda13ec4d085371e290d665b08459191a191c1ac8f1e84172d8409c8b1108b21a1c47d859506b23c7c05984ef0c8e09040c2895b14ca21340fb91651ee60cc419b8b210ee21fc437583851c2635340d581b32aba0f341e7820a86b310545b0868902722c440878b43143205946f187ef106a0ca64ad86928273043c22c88fb0b2a04e405c847f1c96191c1948b61078a5754896895b068e14dc26a4329923204e20c2c4590b2a18ec0878b43169a2ee42518f00827304e422c88fb030a139427480a31342299419486e31e5615546ef835b06b20efc06d432996c21a240c284e5014604e422c8595021e2d0c28e86a511f6256c9198ec52a3237b46de8053015222044f5418592b62b5c22c8697107220f43b287ad14ca0614590832906622d3c54943299642078c5498ad105ba49ec115418588b2043c09c8b430a3a1a9434386eb065237ec7644139943211642ca863b021e2d0c28e84af169a2ee41a08833106a128c3ee87ed12ce2d84090818509a2256c532813916420ca41a49533082a3c7c0598b07070a498c3a3845284031a1c5bf410f88b21a1c31d84850a8a0cb45418bb911f629940fb810f16c21654221853704021132221c45914ca151447d84428a8b129c59c8529021e2d842428ec528262ee4274852f0a9a3c544d04485821e2d842538b390a52151476284848a8b043c5b08459094e299447d8523162215145908537237215345dc454591f61164532844383ea07dc3e484d68403191c84989b0821f1164343810f0b2a1544aa7410f88b218ec2538a6503c62ce447d8bb9021e148c7628ad7040202cc08b823116b2256c9ad8a191066026cacb420191f611642538a65021e148c56b8ec517722d342ca863b03c62ce429484150a8a0074027805312b62a4c50c809b246239142218c410ef6028c1329339043a08046344545885223ec22c810f0b2a1a1c4d4954e8a47165405c81f503ee0b942148032821f11642ca84a714ca1a1c47d810f0d6a12cc2af954f0dba019418c8b590a2e) (ReplayFast.packedGroup 6 0x2852022c629008a18b21afc35f1fc10ec641780a286bb07c457c426f9f9e35d478342378b2e56c20c7c2192009056eb20810d94ca41642f8818f069a056cab082df039e0bf4185835d06be559c06d807b027e0d5c0168687003a075401889b12bb6306c5d782cd03a2454c19881e307aa04340ab964f01da03ec323840b077e0ec411b415b831e0d34ab0835f06ba0d5c19881e307aa1a1c2dd85950c761dc482c93390be2217caed826f027e559c06d807b02b6055c17880f901da03ec4a987f10816384c38583b1049640fc32383bf046f15cc11b86d50f122f0a36ac66705ae3a7c5b542378d161a4c41988390f0e205411b82e8877f200432f874684df063c343885f0c764ce41ae92010ee20d7c1ab834d2ac20c2c3009275077e1b5c36a964f0d8a59fc29a826f1c250efe1a69663077d0dc61b88b4c8e17007c0fb824b171916ee0c7835f06ba0d5c1a6868700aa1c2c39584d709b2217c51a83c300f626b434185b90826126c36a85bb0c02243a395c6870b2a3b620c7c595031d08260c48a74831f1cac00e804f00aa063c9e89351118e3b7429b956103c61a1c07f95c10e361a0c16a82090ae607744ee88a7182d082616a8bbd12b65af43a4418f83ee1a1c5f581e32ac20f5407f818f12b6082418582fb2d7a1d02104c3d52ac21a1c5f581f700aa03fc0c7895b177a013c0f1885f02ae082418082d505ba598c29b8d6f082616f471184150e8a1d2634b883310761e1c40182e90ade2d323a2c95b177a011c17487850f1e1fac41e86930cca1a2c27c84e1181900de0bf8036831f0b3402a804f00a620043a2885f02ae063c1808209947248020c7c13f0d020b7426b8209031e36d47218f1d124a3d7a0c7c7471c22131c0c747478006398473689251a6d063e7ad8dad1c7e3c640c791c721051d16185907d20ea131c75747418d2e20cc3c3873385aa1cd2395c7330e551cde17485728e6b0ba4023473387861cbe25a84d88e571a1c5f589ad0066073c18047279d360c0207fc3cb01fd1c5e2c885f71181053e58989d3029e196451a4711878e598454884d88e1b31ec3624417833a105a381c1cf0ea91c066ea9045043a423a0e9c1d303a2393c8c046ff83da1bde2fb8cb28ddf17dc9c246e983da07a457446a1934218dc4d7431386262d32334c4b32215197605480ab00024bba32dce211426219a1fcc3f90145194e1f380a28c0f021404180c71b1d13f629481ed0c660eac27e412b825635722ffd30126660a222fcc1ed297511ae4ca846a8bdb45b45c54455974a03ec49041438be611542f681430ddd17ce4948d350446087474645ed88aa353a2e7c2a71bc916be465809a8b4f4f3c6df438fa0ce5bb21b8d22917150a5e2ca8129170a22042e740279e72024472c809520de024c7bd8027219a1ccc39791f5071e3bb41b882f521be56fc14b8fdf202a45447e7437181263dec399873523821cbc8fa809520de00a482692ad06e220a412681c8871f024c7bd87330e5e041c04b90fd0122396404a906f219a05fc01f8f412b7e0bd482693dd071e43c22d0c6670651142e4c886850a661b9c000806089bb14ac091846983da0bbc22e84dd0f1910fe19189a0878b24641e2432383da026a184c595116a3672164c80903da4a02138c11d023e279212bcda9013505667b583668217095c549409b81362a4c0ac811504b62af4184812c81370b2404d86311526056408a825b157a591c5638685064609c456486e1087e0cac7548e370a6a042c403443f813605646a2898914ca2b02138c323156a096c55e8a9302b204544f99647158e0b2404d8aa504e2261c29d8a43111e137c16e816101463ca45b3898915810c8e12d8abd1526056408a9647158e1a14164809b0c620c8c4c48ac10b2a1d5a191c0af03322dd2164ca93154a096c55e89f302b2045454e82cb2c3645b45648ab50f0e1e9c1b383312c8e018c563409b84b62af454989f30a4e056408a809b28c62a7204dca9313e6056408a825b157a2a94293950303120264a7f816101362a1419582431e52176c19182d503c6574a04dc15915262a9404c825b157a27cc293811501360b2455686a526922ad2184d64706122b1a138c9f308d22a4a0acca9302b2095e563825b157a3e044f9415982b20c2421f81590dd2142c564825b177a2a4c55e8987023e138c1ac869b23522b042f88ac50b2209c45558aad150a230c350415984b6142c5648a93154a27cc09182cb04ae2a744c383070b965a7c0ac80f30375142e549825b157a1b8434e8aa5038e318c4c3443f952610fc12d8abd0146137c4f98123060e3b0221fc25b014610fc34e81b8887f261c549811f04b610fc55e4199ac82142a01bc0370331061648481848213006c084458f823a1d020acc30702b1162e31f8dc88a9f14a42a744918dd612422c0c51d193d042e085910e8ae7011c5af40078ca6001a2b6c6eb0fc115aeb058e6e873b00c41ce45518cee2142179c2f315e50f062d083c08923030c2c040ff81fe124212dcecd1526096c56486e313e62ad40c593711539062e09184af02ca062caa08f4884b727cc55a825b154a154454e8165066e2a4c4f981231e9115464f98ab50a421544563895b0a8e50a441986310f0e1f74549856b0a6e451c2d681231582475c177456b956a27cc29082dd0aa22b1c2a3895b2852))) (q (ReplayFast.packedGroup 6 0xcc10880688ccf29fc00a4661810e191400a4553810e232431f85528bcf0f2cb5b4553808e179c0f1895b245603fc7668c190a3a0f2c04383290cca1a3c08596a509b613640458dd90a6e154c3f78a7f09f21f7c20a81d129e2091481045e78792256c9158c328793592c04340ff92b61a5c9158ddc810f256c34b83290d1648ac34787530bce1d4c4ad922b010e3b3428e8c18810f1d4c194868b12b648ac61b80870792256c34b868f0cc218c427280a326720dba043c7530792256c34b922b0d1e1d5404380ff06dd198619486611036461c3a9895b0652199c915868f1606546c085475592b64fe23a9c3290b120f244ad86970d1e516c0ad836e8e93162419445e797ba2ed407f84e10e450f263a983030e92256c34b83290d1648ac347864d17ba2ed41e585e70e4a03fc26d9661096612d4aff92750346084423b915b00f20f223a9c74912b65af434b47498982256c91588d51ce61a5a3a3c2dd06a6084c180472398421c2c57b46fd91a61c2c49f408ba30e20d40454305860a198433692148cff1a1c3ab41378cfe04da031c0630fc9119603184648deb018c8ec46f380c61c8a338c0630de516d603186f48b43028c2d08a650c3516862f087b51a9115c608f93b88a9f3d64827830f20e51486a18821489fb0eac0f6863309fa19c433985b528c2153a162c521242e1fac0b282c51c4d156e25a83c309a90dfea2a837e8a4f108c79744a581ee12949648c1e871f1b84342838e8a4b397c2ad8584875f38e436183ae8a471554213c4272549129e5a18523138e078455a806d094e139c0c8c11f06d20642291cc631831129e49c8c1921de25745de433b9ec22ec20f0cc190676305c0f080a287f70bbc356878b101a02a20f0c3fb1686564460a956118262ad449c9371170607844ae823887f71a746078bb10dc22d0c89f81c7060e271a19dc3fb16862e0c16b895b14b23e04091833a87f724641ef895b07f50f7e5a18a5912b629940f183de87f72d0c57896a918250f7e0918f8105de0ecc9094369823e3db212ac0010a590946128825504b23332128cca704a232a218bd31520c1013602680f31f550c561ef80a284c70f64051404d8102013476190b5098e4332130c3d701450666395876881df102c30c40a98bee5222047ce3104860cc41b487ca811b35844be407da6f201f40548db101de0e12043c4e51661018e0468063010e20cc194868b12aa4dcc03180871066256c34b84e112850236031808710660fea045c5a105d102260cc86fc810f021c04687ed0e9a022c04780891bc6098c13083151d0a2262131c08b0e9a02244728e85112909860578527094e018a046c31714ca098c0f187730e8e018c3478089011a098415d810a862f252c3b98747011202341318fc9268622ca131c8cf01161d340448524810f1d24043826314ca252a131c08b0ee61d3404481e304c614944674087885a021c00a8062810f10b43a987ed0f26021c045808d11de0c54343859503ee07d429187c911ba15c418b4753811610b43c9874d0112500c74288a3010e148c48642638112023413147498f9a1d222a3c1e300290fee2a38964821304241fd47478e8e018c347894b11f21d4c0f6810a8ea7248c47c808b011a50dc03b890c8e8f1d4c3a380630a8e0ca42c489648ea7026c3a380631286442431c80a301fe25523a3c74712451d2604780890c663d52293c7930e9a022c04494030a4d1d1e03b890d10661e4ca01804700c50c56045808f062914b612183c5052d149e742888c8a4b3a1444143159bc6239a031c74712460c5403188da862b0c5447c81e9013513fe3c8924e862b23e418a84458576026a18ac8a912be022404682610eea1de48c3875105de385408d877b2aea21ea031c8a900c6022c04780891bc61fcc3a98e8511f1018e49b8445062a23fc18a895f0e8e4cdc44388e1169a38543a887ab1ce2018a18ac44512ca0c544af933709fe2e2c1ab806289ff257c37083150e8e13fc48181c70ec113fe2928527280e257c3708685065613fa292c315088a257c34288ab111a4cdc370832b177a501c27fcea92a2a13fca414315888a257c18a88ab0dc2221c3a4811f10ca55d44af4315862a022c044852d266e14945a6452d888a022c044852d0f2e1d4474288fe8a5b11143aa4315888a257c045808d1c2a1d2c90b9403062a0cc403188fe888b1d1c49184450d46022c04688a90a4e38543a58753242e3d44296893517fe24340cc894a8a5b022c0468445115238543a592171ea202bc48644458c7e257c342874701160224222889112361b9c2978ea912062384292c5252805111631f86a312be1e0419580af03321e24499893d0c66227c296808f011220743e784448f1314bca3647818f023b345c54781866e23e44af88a9128624449e5887a8ef71b9c4a1476d89ce028a3b0d57510e11d56a0188fe8e933cc4a0147478d3a257a3a2c5df2b811d06347836e8e171a3c4ad96a90ae519361818ab88bdb26848b689ae8acb17b45a640cb812a025c06580cd24390b3e16780a28ac71c2c0fe435b94ce0a021a4c0010dca4b741a4855f0aca158ca98864d058e28d40d6835a8e5749a414444138c26104a385c0310c7e168c120804482ef05dc01989a92d4d074e3e881d300651b561fb80a28b77185434f45978d7e07f461243bf812e) (q (ReplayFast.packedGroup 6 0xa945e741cb80123a4c7dd85e70d0a1a1c051861b0c0a344c4ba8c5c80131a1c34286130011038e35d86b12d7e597204fc687139a1c2c4c640098d0e1a14b46800919ea0dec651400986a21a1c35886852d1a0364004846b19450026342868724f2002404f86770cf61ae4b35820f1c964964180400980125ad40718c3d000a1a145ae883306fe15ca071c0090d0e30b2004c6870d0a5a3433b80050d72577c00583510706189468d81cb2482332c2e98d0d05a600245fb8ca28013189468d85d31a1a0a7468983d507261aec35c800918de038c1e48cb9067a3174ab696d308b61c821e4c6871de90cf60e18219264e0cf20e5c47b08fa072a1c1c0050cee1ae433c8a211ace4a5c313437f9eea29c21a8c6770d72025e04a80970c590d360b88c7284ab032c12a408f85ba023a199c1ed1ed10cbe42b8b4c85f314ac199416da6ce45b2043c1ed17b62312002c16d008e0014043832f05f22e2c7c08a2685f301a44198787000a021c0b680470d1e2ef4b0f8a8f14bd05b60238005010e01a44198787065e0be45c583712c3e05b2197c00d0d1e24641b742f9808e591c03488330f0e011c347800d000a0dbc48c809b22d242fa081cb4d0a8a297a046c06910661e1c02392291c2d001653281e3008e01a4419878705de48a485f806910661e1c0028a6503c6011c2ca82e905aa18ec5ab8357060100160468005008e396c31d85930d0e040ca19911d00d220cc3c38a65230a078ca8e8300820719441e486df0d6e1434a8a408d800a1944023831100d229944198787029d001604380050f8613945de895b00d220cc40487dd011a011c1d3842102ce132433785b303c607b400a886913d9023600287c3010e1a3c2728bbd22e10016002801503f601a44198787010e001400a81e3177a246404686a904ee040a046cbbd1e6e0232002c06910661fb41ea86c710d207840438651000a105417c430583da45a485f93b885f32ef41e584db0e4a14dc25684f88567025404b8f24854f0b8c482428583c60dc2046c06910661e1c4ad8bbd011a0a141828b0e850b1a9c0348833177a2012103c06910661e1c4ad8a6503c6081a0bcc9fd1a525aa45694087801a05e4347808726e20cbc5d1836e810f011c9b893371262256c0bc801503c6081c3c7883d010d081e332830482f338ac48c801500d220cc3c3868f0ae6053e0f18137a45242fc177410d878a0222048c573173220ac53a406583f616ba006c8d500ca1b941a68a89012200340328539118e14d2048c6e5118e00340bc8065085a1a3c0ad8091025a2e24b2096170c32128a048c06910721d949e8834d12b600343728065065a093409f8303235a551c1c182ff070204dc04882030e8a1ed415b81e304560be2032d3d10cb20034032868f029e2994900834d2c82190436d810d0c3224bc180414f918e0034532814f1b6646d45c6414f801a1a1c1034105a4c20112026c4ab0add0036006828511aa4f4432c80770dca231c1a6895b1fc20414026832d00de053c24d80a51fae189422941058c9a04b4b0b868f0c26256c082428580d24f4432c8833162601dc46386c7001a0f540f086a5002a0a1433381fa850b00540f187870a36040c402827793f248a40924103802a078c3c38805011b27e49148b9080fb1d9c2b6406fa60e4a5413b8c24809b013401384e11839013638583031701003600693d0804f29ac0b38046801b585cb3e807d001a0054013806f1332417c206402788f24b62006c07d2c2e1a3c0068027065a59f43e186e50c8a02341bd8cf51c164244153804d0206419c163408d804e191403e832d050a023489e847901f6274a046c027065a1914142807d2cfa1f0c1c1956307ed01f604680270cae01f400a82b3252a0b1a159c027065a1b94159407d8cae009c31f808d00fa1b9419682a7058e0ace1a68384854f0cb401480190b2e3cea046c6e506a101f63728027065a01f415382b280fb11e40138667004e0cb421c930707c1009eb3e895b26a2235401384eb00fa0dfc04689b91f9d0dfe1a68b1306060dfa1f0d351069a1b941c1808d070901f61a6895b2cfa1b944a383e1003e1a2c1c9807d08a51a2e00f87c3009a0c0c04183f687c31f0cb3e961716260f4c1f0404d809a2e9a275c94727a20a9c46a9091004e2c4cb0b967d0f8613ac01883d30d1513ae03b84ea8d174a4cab6882489d74f4415388d52122009c58996172cfa241c31e864f155e4a4cab6840c804f23544ad967d0f861bf427580268ccf0cb41a68a1b0922036c01480190b2e4c1c13b92bc8ccb3b149148e468cc32ef49f445c7959e35aa262c32b14722cac44d81bb06aa0c8212ec069107a1eb441d880310661fb43ee87870e9a2ef40458c19098a2d345928b15143a23f4270825d0fb5131691484c48b432aec3b74589915e08b22a9d2ff0b8d0f261ab93d486531a3c2d094b8840314cc10041178c461712045c0691066256c40294290d4a3062034c5530b12256c34b80690792516a034c58912b61a5c034855310be2ef4915945b07aa0f2c0f084db0a6e011c2708c1d06521994347810b2d4a07b4318808b0fde562408b458980d20ca42c483290d16256c5a386968aa71d24034c3290d16256c9158c3712b61a5c03484e5014503fe0fb8a6480d30f2c397808701fe154c3308001184a0f2cb1896610cce) (ReplayFast.packedGroup 6 0x2a1202cc0090d0e1af435c81cf09350146343824d03f600246738cb9049e335a01ed6b700a200f401d86870bc2179462e8d131a36016404d822319ea32e4601870305ea34146378cff192a10f40c9846480a300f42e4803b0012339c6718c4d0bc2177c0738cdf19d20f8c66c82f519b6324414f819300c6337201ec03b00121aec34386b900a2338c03a870319ba116c01e8c6c80eb00240288c4d0d0a32a4113810a80a30144114807280a300ec62c86bb0d0e1ae404d822518921c0c22d8c3f18a600f621e895b067900ee028803b0be2103c1e5803c80e71a14085405187ea00ea020c00904a231b4632824f18d500f6b5a803b8cf200ec23a91f6807704ac01e86870d0a00ec68a8cb50802070c309403b832e04ac1ea803b007a00240208051079201cc07281cb012e1c1c03a8ca921ae329203ac3d50012086c65e821900e9025e00487b923be077c04b80ba83bf00246548ca5194e08748f840e587aa077c38387b923be03941ea800904de02ee66f8cbd19ba0e3410c80ba84df0f5404bc2232d96025c77d8cc080e700f4095803b032e010402883c907aa01cc17a81cb03be1c1c3dc8ced1df633aa0efc0091936086c64c41cb81f62692039c2af07aa002435e86b9050201cc38381df07aa002435d86870d0a1ae410d8c9b0336260c0b881cb06dd086e111964c80e7002435e86b905020f543dc80e500e6333c77d8cd081cb0f546588efb195d01ce3dc83d5001201cc66f8efb19b901ce1ea86870d0a088c072828d049e01cc387878305820d8c1b74051832e04ac1ea803b007a00242008ce719720f2411180e500e61c1c8f9838100a203ec6514051934a285c64a826f23ce325a020c12b07aa00f410d83c9032e100465c800919ce088c07280730e121c542e4803b0d761af435886b906a20b9c422804100a209ea020ccb90012339c34386bd0d0a1ae41448c6f06de05c44a3842d008109ee13d828f199509ee157926517ee00b417a93d6843704ac20785c92db9065e342868718ba184c2f3812b8d0e1a1430d812b18b9025e0048cdf2d96330a01dc0970b9200f40cb827b07aa00ec6248cb1196a0f2465783f703bf002465480e500e20514647403b84f60f540cb80970b92002433c803b189a31746288c5500be314c1c6821b042e077c625421b807609ec62e8c53012e065c62a8009189a0f542e482911896086cb65429198aa314c1c6805f18a20f542e4867903bf177c62f846f0772482c26a8009189a11dc0ef8509188e30fc0ce82131305077e0c98c44807709ec1ea8197012e1724004803b03be337c6868cf90446039414880730e0e477cb658cc30bbe343c161843519a2342c04a82a912fa32720efc03b012e065c13d81c307aa1724004840f03be337411180e500e61c1c3dc91df2d9633042ef88171a0d077e00483bb19b2326c0ef8151025901d61ea800900ea04fc0a3812d18ed0eee1c6803b07aa172411180e500e61c1c3dc83ba83870f542e480091a2a316c6728d090076088c0728d0300e60e3438387b923be0ee42378d170bbe332405dc1c3017509ee0cb86870d0a26ac051827b18aa0f64629427b81460fcc1f38d00832f025c0cb86870d0a5b6a0cbcc5d1a2a0f2c1f480a282d30b9c422409782d25b7462e8097093204ae05183e91a29025e04b803d0d621b740b496dd1a3233fc0cb8c5d197200ec0048ce704460a4407286bb1a2a09ec68684751bfe0fa4229812b07030b0c66b427b87ce11b437941df85ce31da0b4c6b1012e1b7401e816909422d441ea8dc32dba114a0b4c6b1012e1b7401e80090d7a1ae40b482891ede0f820b4c42d0d62025c36e803d0d761a1c35e86850d7209ec0ef81691aba0e041ea861308a7002462e8ce7197233fc68c8d1b01ca088c01d8291086b065c23886f28703025c01e80090d0e1a14254861101ba03c462e8ce7197233fc68c8c6f1a36016401d8291032e0964a0c41df8d0e1a1435c864f0702028c30881df08690e0633b86b1012e1b7413d86b91ace3dbc216803d00120f54b6e8c5d19ce32e46378223141e010213dc6870d0a11d424980a30c2209ea04bc6770d72025cb6e8d0508a625f42bd80090d761af435886b91a2a131c422812d147205441c04453adba328a1e4c3c918a6012462443e18cee1ae45ca862687270024110821f189900f601e86870d0a5a3401e83e1079617c4207403d87c20f541c980090d761a1c35e86b10d72114c20096c518ba339c01e84a3108a5a8c66584ab062e093443b44ab82a2328a251c3e108a610046ad445387c2114c207449b95ba07ea229c6850d0e184c2f383e0881b316c34392fb05ce443c62143e1ad9e028c1fa8c5d07d20f821fac6870d0a18121c9cceb00121a1c3428cd9189e00f41fa8cf50c36184c20083d50b9233b467983930022435c1fbc7070f723bea1c9c00919b2039435d86bd0d621ae4219839319ee1c3423781470f390fd60048cd90452026a1f4c3fd07e634121f0cd0307ea34521e4c03d007632ba13dc435079209ec62a43c987b60fa4629439380aa364a1c1ccfd05ea33ca1bfc5eb2d190cf63428c04839715ac14a40098012072c33d925d05f900260048679067a178426c437b86f60dd417d433d83960dfc1bd8ca30d0a0024343867906790dfe00486870d0a19e467a833d8e4a18120e5c67b0396))))) (q (q (q (ReplayFast.packedGroup 6 0xcac0e9405994b22d0c51680591762305c03680a300ea2d0c05b965f0c1e304a05bca59016e01d402c825b06760cca05bcc1714b22d0c03a806d014625bc60980750dce02dc00485a5023601b40f0807500b22ec411c85331c0e0b2c5c140b7823601d4373806d03c21a8c02c8bb105962e0c031965f01362eac2f888c4813f4bcc246886a80ff389419582430bb65394968406d80fe01b409f80750ad201640b1809f16362d1469483b309e2001434a8c19106620ec3fb874d0e7a060c0a4818d02dd027e09f807f02c601b41ea809f063e352c1b48739109d027e278966700ff01b41ea80750ad2284452d83b309e21a5441987dd023e51dca2c931303c643bc33984cd074e307c52b406d94b2026c09f812d1686046c03a86e707aa01b42738d432702020c04295631c06219c00d80c32d4101d603a8c0f1686296403f8f81182d025e3c7883d00d101fe5a18b8300b22ec452c8b93094d01d603a8af100b22ec452c8b43013607a492987a700fb1e1ca28407580fe028c02c8bb114b22d0c03a8c1700fa3064351835918263dd43d3815880ff01fc00482dd162e3ca42cd8355041901fe03e8c1900fe1ad435983d5065601645d894cf12721a8c16e8b17021a090c19883550b6e4224979802f2892581c11c407f981e01d460b809b1ed601645d883670f521cecaba89c709a2044a03ec0750d8e129c60b407594b2303c7c0813880e722dc16e810c80c700241a7405980b21a7460b8c0f16864da426094c5138d016602c869d008e305a02cc69d182e3e0452c405186d21ffa020c73f077d00f6375807c8043168c016824905c60a9c05b9478802f00241a38537109a0cc4344869310661e1c32286c50a66297c5a6810302460bac051856505aa0c8456a8bb7150d002601e80090d761a1c35e86b10d0a1ae433c8017025a0084392805080435b640104017807a008433c91e9004201640a98017007a1a1c33b868500825514b46405980b200f2028d68d02d100f634386852d9e18140288021007a247c020c0090d761af435886b902d100f605180090d0e1a14b6786051a0a0fac68940098d0e1a140048a2f2d9e00261ea80171a2e002467282931926008434386770d0a00f420284071a12340c68880e90c2617242f7806303260e0a01ec6851a2a1a1cb4680170012339468a80210cee17a43da8cb5044a026a00bc67909ae008435c86bd002e1a1c0fd804f198a002439580eb252a1ed433d89410601005e02082e7002e00f401080090d0e1af434286b9196a05c414492c31941010602080210cf247a4039812d0d72002435e80750512005c3438685069901d60399301004101ce00b803d0042002435d86870d7a1ac434286b902a631cc63b8845044a2b0c2d58c7e8083008400486bd0d7201cc62b804080e75ae4010404180424dd4010803d0082054c00b807300ea052c00b86870d0a05c203ac00918e631dc12c800280e7028c343868515f6091c1d38c7e8083005c01e802100121a1c35e86850d72188c9c0828916e201cc1a64017807a008403a815501e6002435d86870d7a1a1435c80170082256c2ff93010616251c22d84071a29010601e802108ae01d200bc017007a008403a815500fe225c0208d5680ff005c01e802100ea4afc0aa80090d7a1ae433c809f2d7e1354144828109060ab44c14041804219e48e18896802f191c29b801712b60d1a00bc0090d7a1ae401e802100ea4afc079819d002e0a040aa807f012e4b0c0204097800a13a44c9407f80fe008403a9291190901fe01e802100ea4afc079819d002e14dc0aa807f0c8e0b9c226407f80121af435c8281000a0b9c6728cb519aa093c4c9811f15b501d6442803d004201d4051807f02a61394642407f80421aec35c8623090a005203ac95b007a01cc01086bb0d7a1ac435c867923d22112039c02102a604b201ec03d00b34be4b5d8cf4807b0164010807319ea01d4678807f19da00f4679407f99e2028c1eb8cea80eb03dc6fa4073814633ac1f88cf280b301646788073014601d41f68cea80eb2174039c02100e633d420296b680e7002466c805900fe008435d86b10d0a16342c180f3082e0ac47a6801080b3008434386770d0a0144203840319ea0dfc0108051080e33d403f82b101c623da028c6870d0a186c3428687112500f6010840519d600ee1f580a280431a140858051007a00ec0108059081a1a1c3428229043a331c665861b00e604fc4248c75028e3322039c5c919825b0c38387b903820f2c661405980b20024343803d00a200ec3428ce3199a32f41c98ce70c3633742e480090796337c0e08eb30f81016601d80090d0e01640fd81d124c60934662805500e6338c6268c6d19ba31dc21e83ef1b16051c672407380e601640e88cc500aa00d434381fb049a498c028803d00761a1403a8229043a331c6338cc118ea332c09a843d07de1c743d98d8b0fb2330c0a390a10bba345a03ac03b00b2498c03981d1198a00d434381fb049a014401e868518b2312c61f8c53072604d421e8c5d0e3a1ecc30d87d918aa0f5485085dd18bd0166342803d0216008602c80211892087465240218446008202cc009189a32a410c8cbc80a300f400486870d0a184cb468c5d19ce332c10e810a807b002434386bd0d0a1ae401e86132d1a490462e8ce700a2016465c82810446) (ReplayFast.packedGroup 6 0xdc2036c1ff14720484002801d005a00c416f829d03aa073c0c1830100da56ca14ec2df03fe28e459582710242000400a86450e4e066c4ca8bd083ff048418181ad03fe007416f82fd06f64904965865d11ad07fe181812103fe10641818001002a19140538b651de60a220ffc30303fe09ee17095ce83ff069c54d8271000a00cc25a81fd002a07fc91b4271824200040374121977a001403488330e9a09c429b93f500b21a94090827b226214ec5a68a5f02462932090c06910661f74385829d0a76281c56d812302410a763858bbd00d220cc3ee878712b62d3439182a913fd09c65de800500d220ec40188330fba1e1c4ad829d0e1609c414f8b4d0e460aa62d69428853f2ef4081429d977a01a441d880310661e1c0818291969a297c456945084f7273c5004271977a27fc081c4e10add01365de895b09ca01345a6854502061c2c4ff426f800a1394051872507961e920bfcb491439050e27f95f081ef0caca728862816b19142998158806b0a4c14e822a80333b3402c400f806a4b54a06869d001e4cdc02c86a500324f2c04d82cd0aaa3cac95280b50a460cc417a860f0ab622fc26d8dcd0df6211c28c812d25e617cc0a1843a816b155482e852280af048c56b4019a5aa1a7400c8e5f256d0066a069627080e334c07b80190a2615d46eb80b4807f054c9ac4035801e0aa40fd400fa54a1554007803508f21a74373917b0b0e1afc3618c61084e127c7294037843a026a007c03508f2003c3738e5f0af615fc07d962512764a549f1861e806b003c292829105521554a8496250b0a120c94a89830522003c96a82a90aaa5424241842707aa1614a08917b05ea0cc497d9337053e44b4292827b049a016434785690eb61afc36196a100ae443c5cf8b051e7a03749b88231006a00dc01f84d11dc609bc350403f88c600fc0bf84f70ff6386a0bfd0e704e2373a01fc2c102fe09c469f8d2b007e0e7a138d2f509e6425c4ea417f82fe33ecaec9382806f00dc13882c1058643ea138c7011da609c44b442c38582131c77042c18a92117c2178690806f37a48808f3521d63b9472a90f91eee051421b803685535584291429f8a66191479d8512852309ec0f9417f9a5a350c1488de0807f05fc01f87fb1abd0a566a38d3c852300fc3fd41f383e6102c051427b801e4b54a0692bf2406589a007c00f04f61554765427b801e173c34e82d0801f003c148827b0a250a4614886bf0d860a04299800f052a1494154829f0ab254243bf84268553003c148829501da589a14fc0db133655c214ac0f10aea45eca8484791ca50a460078512851f19c43dd428d9a5e163213dc6bf1d4d09be73381451a81097e195806082134cdc02c40098012042212dc00906b50966004850c84a300241c3424f80120d02124c0091aa9091e0048e4880c3002403040d38012034a11cc009073508d6004931c844f0024425421b8012382a060c0090181083600488ec83c300243f841df8012381a0e9c009141107360048d528397002497e41c3801252ca0e0c0092d0d065e004967e832b00247fb419380122faa0c6c0092ab1060e004954e82e300244d8416f80123e2a0b4c0091d51058e0048fe482b300248b3414b801246aa0a4c009243104e60048394826b00248a9412b801215e2089c009224d0436004912a81cb002436240bf80121a0a03dcb77184d00f65759184801b00f4532810d00f6039405f800d009e4afc3af93330186031c08983431f824e940e886eb010e135c7858566822713a44d7403d821a01ec07280bf2602044c02781fd0ebe4ccc79e81d1018a031c07b803d1f822532089c10d00f6039402384e9135e0b741a1809b052a4c04089820b03da1e8c4e6411392b601a403388390eca49ec116410d80f6011c03488330f0e48a48b681e314ca13a404d81ed024625da072c68f00f60c2a043c0090cfa28f203dc0470d1e0c0c03c807b01ca021c26d810b06de2994b20863b24c236f4991847d039a097a085c63f116e2c5c121828b12822782043c4db0a6e01a44198787010e2da49148323000a0b5c0854087810e14dc002810d05ae2e445cd8a650e5a1ed41989632821b14dc0438005021701a4418910d10661e1c17481e314ca08d2043c68f0b4a001429b8067010e184c2cd825b00d220e43b288330f0e256c0f69229045a2e6c101922d068d021e2d2806910661e1c4ad840904b612640f696d704ee021a072c047060605540a9800500f601e4033806910721d94419878712b61a3c202840320b203942c28a410a6e12041b783c1019626b4145825b021607b4914822d04062e6c943872c821700141e080cb135a1a3c82c836f0a6e30cc4ad83470e5a191c198873f03fa0f2c0008ef081cb41644ad80e503f63e242708a8081cb0c0c07288b7162e0f1c57540e580124164002806910661e1c4ad83c30002039403789ad00b600cc069873f09a6191c0ca856506e22e2c6d58123072e2d2202dc009005a2fac25b805b228d03ae2b1801481cb460c07280090c7e0f0c1e3800127ea26c42b085a301b607f411e8df881cf000445b8aeb15a90396b2092950029022616e8088817f006405f91dc817714c402c4075823e198202cc0bb182e01649e5807480b301644e340e3874e028a05dcb4300d2001460c8a5907be20cc3518f75182502de2d2874080db)) (q (ReplayFast.packedGroup 6 0x7cc96c8156806b0b5403488330f0e29940f18734804b00d431d806910661e1c2cd8041003a03fc2e2805303c60094399803d20b1021e2cd86551e1d00f624e80070c76590499c803d0602084c2f083e5092900f6b20803d2c9e25041274041806a29943b896410b36010416f89ad077e2fc2020c63b2c824ce42999059153e166c05f822703a20914b2785dd03e61254ae28efe806b41642cd803514ca01040fb8087030600145de82dd00d220cc3c38a6503c619944ad82070219021e01a8a650082013c31d93391d2206a2020c03514ca18ec2cd8041037605c4082404194ca590403488330fda1dc42cd81f51c26021c1e795b1073a135420a80590a6e160201ac7710b3600d407f80410bba167c3b8964100660efcad8404180823c7a01ac005000e18ec99c803506522c2459b82fd05fe1a040d1819727ce1774b274035816218ec99c80050b361a3c01a830b022e01dc584811914ca166c31d8b371e6607cc2ee9047117a0c0208cc63b1612166c3409631041a48dc53285dd208e03548ae403580d220cc3c3868f006a0b5453281e30e6d00d6181863b2c82166c01a8b3703420c0406280d505562aa201ac30314ca078c2cd818300b202c4003863b2c824ce40518035060217843da81f2806b13940028069107a1eb441c876510661f743c3895b01360cc457580dd035a51049e98c8d169a151444e85430a8200d419a88b107520e84174811905b21bd20d6c4fb06ca35e443741a194ca078c2cd818300b202fc25682cd0162001431d9339014601a44198787166e45741b883012c9e3b7cae185dd09f64b246ac40b194ca06b43b8863b2672001c21c84a901e2068406294550d1e129405885dd2c9e07448ae882900ee055c18540b18c764ce400280b12252136a0ddd1b514c906b63b8863b2672001c21c84a901e2068434784a50146026c2728329166e57420d0d6410b36068420e8e12835312840f9419d805a09ea0b8c5b925c646d40b841798a6e03ae411805881831c4c8cf8b16816f18fc1408345050d01fe4ad80c101d601fc0bc8b790d4602dc31f806910624434419880912b601fc58b824306621fe400a81e30b623c9c7ba8a4e82f300140d680eb00d220f43d6883312b601fc6ec8b7d02f20b740ce8f3f14a5067605b87190a7d03ae05b863f01d60674186806910661e1c03f85a503523dc413b41a980d24a3c419419d8a3205645de40eb8d4e01a44198787000a01fc0758dd9100a14a459e922903da2ac20bcc00512b601fc2d28bad0da201b44da40eb92b60304034883d0f5a01fcae58ba8818314a44f8407f816e169403f92fb018206a405b832b05ba090ca3d40c182f24d2405381fc80ff02dc0ce807f033a011c00280c1014601a441987dd0f0e256c1d380eb059227dc4f4843113cd06be16d8674833b030434785a50c36011c4ad819d06060c8c7fe40af8cc602bc21281790f922fe2060c0c10646011a060c0b70182029c32285a5035e0cac1218077004207f407b41af80d220cc02393b90f0e48a485f40c1835a02dc34787a3018202dc2d281a906560b7412185db28fa53b20d6c0770353011c03488330f0e0c1404d41a7979601620cec4d1008e01a44198323277105fe24c853308461142060c001107e1bb406041798482192a0bbc731011502de38580b700d220cc3c381f100ee2b7c914804682cf143c02c413b803a007c1258044824344342a5410d900a50a4af7408b92b605e404540eb8b5a14ac4c0406d80da028c004895b0d1e186c2728fce80db0024036815701d329bc00a406d8d1e00244ad836f057e003403680e78c263f3a036c0790e4a12cc075404d800a016428e808a80131a3c00481b1009a15f42bb836f00b70004030404d8d1e00240d481af1d9a136c8a384d7096a06c4002804d0c0209e40aa805b00de18fc511810d08f644b406d823d1552104c557405b801206c43a0404d80123b340d48a872cc6136c0d781b100d220f43d688330fba256c347836f00b20004037938b15d60cc41e38367014610842728a3702ce2c7a004c06d000a256c02d800929722a6c3a385cb04222cac0dd826f01ce2c8a004c05b00da001409d81ad034e05dc090837506da002417e8ab724ea58ec6f996630e4a48dc29b829b1a3a028c6d28759134a013435f8b3e80130dd40d3806d000a256c09f82f702fe112c791907d0bb217842ef818309b642ec00490cf224a3d94149846f218e03a48f6417f8422139413780a3019a5ac41e884770e2201e4205412182ee256caa391ad05fe5804b188121090209ba0bbc34b06f904ee02d806d000a256c51c95b305f60bfcaff82df0e4a028c2728121ac62039e0ec90cc80b701b4002868f02aa054418180e706de2cac51c86010e3e2ef4034883b100620cc3c3805b27ea14dc0ce899f130609bc8e9856f0509016e02d8681151a598a02dc71f147256cc02d801b057a007402c895b060204840dd819d09b60f2c2f281d9014613948828eed1ef604ec12e816502fd048607d8b230796076436a405b889226b402d8301042200ca073c30301ce1d02081c59d02e205da073c2dd0606040c262406d824207fc595806d01ce040e07680f90e2501b603681ff1472085400281ff147256cc5958271024200045de80691076200c41987870e36135c29b819d133e260c8e981e30206) (q (ReplayFast.packedGroup 6 0x752069c1ff29950336b40817b01862a8c0c2836e816b02d4196864301fe033407580d30256060a069c0b514ca033437580d31fa63f04a4f81b30476226a069c0d701a602d40668643065a06cc0d581590226036c0cb40d391aa161405a80cd01a503ae0cb815881a70cb4100825d03ee190c3758251031a0a5c0758f1f032e45944b18389070a00bc17880d281af235405a82010c860cb406b829722ca3baa06bc1b10dd63f4a066c0b50c86165406b80cd0b89035e2ac847d1441033605a86430b2a033407f8497018e03ba066c0d7018e03345ad40ff8c3203fa077cebb266603bc2044183816a0cb4100864326a2097478f89630782136a06dc0b5065a08049a8825d04021bac0c68f1f268e0b1c4b180db047206cc0c182f1071109763218d5d052d03fe82c80b584de02d4b4680ff000a0954053825c84df0014057809b01fe095437f857284bb164400a93050ae505c60b889ba84ab1a74082424f8436026a125c47312c5059e0dd80bb1bee07540b3802d2ce901660ca80e900b109261ea848e80e30f54038424587aa0eda051c3ff014508f61ee80a2846b0f8c051422787de028a10dc5fd0145084e30180a2841b0f6c051420987e2028a103c3fd014507fe26f80a283b313d429a417d89ea05f20bdc4f502f50166288805883ab145402c41c38a2e01620ddc42500b106b621480588353140c02c41a58a0201620d1c54d00b105ce0b98058834312e402c4199897601620cbc52f00b106562598058827304e412441938c7609520c6c63f0195060e063849082ff0abc0e04177856627aa0b8c5a5129105b6b2083c4808314dc0204157907e01620a9c52b00dd053e801903d042e421a09dd37510b104de09681b926ce3a22075c67d0a0d03a62af805880d3191410d40478916028a01ec04700d203ac01e80e90c6610aa002c005186101ee002807a812300140484129800a277208cc005041104560028442821b0014a714105800a197a07fc005186903ae00288ba81d3001457740e7800a321a058c00517e902be0028be2814f00146e34097800a2002046c005229d022e0028960810f00145b7407f800a2f1203ec005180901be0028a7480db0014613406b800a30ea034c0051811015e0028b98808f00145b14045800a28aa01ec00514f1005e08f9462802b0014580400d85ba02fa004c5330469001601e8009000a18fc006801704aa011c00a878f107a256c5ae4015829e0052006c009001a299401e9641000a149c3b88e12801b005c347861920b2002601e800100de011c03f806910661e1c02b8009002a03a40f192fb13320bbc9b3804500f2065425985628013256c00b868f0012184c03f9367025a00f43478eed1d86273405a830a8013015c03488330f0e00f44ad8001002e1a3c00482bf00d6011400680e680d700f40378047002e01fc3478115015e054c8b682eb05aa29545138f81171612642094057802e1a3c30b80570da61d743a183b080af00f402b806b00121a3c00b861712b601fc03688611f9d01b6000863f016a055c9ba804d1e8901ae34780170c2e028c4ad807f025a4d9c2728eec80af1a3c00b8617007a000431f801513320ec4026d37525fe0662022c00902ad010629d80ea807b011c01e806910661e1c04d807f0d1e0dbc57c80772b8e2e4201ec041013600f40f48097026d010601e809b00d220f43d680770082494c51d4041813607a403e8832807b005c04d8a6515fe280c0f1863910661e1c02b82ee804f2bfc15d8bc2804b18fc2cd823d2bbe195415a4017804e4dcc0128017007a0b5403488330f0e11642a382e8807b005c013859b05660104022803d0145011631e8a7f02fe26b201ec02512b6139401e4041804a005c16e82df05aa01a441987870b3637dc212808b008e0234175812313c5009e00b80250082256c03f868f10c2009a020c6810e4900f603f8026806b02fc23f80b92baa0cac05c82430385005e01a803d008a001c31e859b0566060c02c80bf095a01a40128041002e030c145804c802f00d401e80450082000431e859b0306016405f84ad00d2009400b8243009b0014418910d10661fb43c3807f22620de45a68a5f0246159200bc0450b360acc00380db0c7a016400280691062443441987ed12b6009403f868f02523f5c32386ed22620de400b40458b360acc06280d5047a2aa2020c035007a166c05a863d056600140c1819312b60094347804102f60114180821103c2029c026849522850136347855705f60694004830a808b166c0c18193016a01040bd80010c7a0acc1b095b32bd249e4022824103c229fc05380a30c36474c035910f0cb63f3c0ab82ec808b00042cd81830c5a4c24b2885848083090c5518f52807b00d42cd8025030602fc256803d0082001403488330f0e009403f868f02ee0dbc0238077098205b470b404180d220cc3c3807f052100f631e859b00b20014034802500fe010201ac035007a166c0c180bf0b3618fc0128059095a0134002806900fe2bf4020cedf186500f62cd818300d220cc3c3802500fe00540f1804d008227e4260803c808300540f1806910661e1c03f89f900da00f69b382ee806b0094347894706dd00962cd868f2c8218ec3b89339004a299401a818d017e060c7098f43008a3a440e89261010e20a4027813b065201dc18584db1fb6) (ReplayFast.packedGroup 6 0x18fc83d8217019a004202ec00500d6025c058860f00923fe4166891d15a241ea019c097016201247fc809b01a6191c0f781e703d600cc049863f0e7e035c008805d0172169c82b862900f210140e480d1216242e43b58101071a16d206bc005012e02c4306804900022d92069c00500d6026c04b80b10c1e18340248ff901a635a45a98bc115f21cfc06b907b1c4a085c00d8011066e499485540d7800a01ac04b80b10c1e01247fc8d6915f218fc5e08b530c1a00cc0b082b71ada050c008801b017203da069c00500d6026c04b92d50162183c30680491ff259ac83d82171ece004431f80cd8e8a03260ed820e81631a7c0024049806642c4024941b0162431a024d0c700aa02c2019c0050d3e001403580970c1e00cc7fc8049059a247483d81f1187101260028033012e380402490572482004404d80b980d63fe410b85a7054241ea024c06b049a00cc7fc80971ec6071404d80c90022017410b85a720f610147dd80b9216242e41528049071a42ac2da876b046503260028033012e380431f8001016b01ac74d4033800a025c307929525f6266405a8033039e06da05cc1071e4102d68638055216202c62638ebe815f02444eb40a7a5aa001204bc00500d6025ca8f913f0d661adc0539375009a3d1400280972a3e029c89f86b30d6e01347fc940b218e07fc456404d809a07ea053c0a7218d025e8638097014f36fc46c90b0812f029c002809705a64b5434f91b10b76220478f40a7800a29942dd4097a172431c13190b081233e9c09f8073011b01ac0dc408b8eda372a044c2832491021e0008008808b01ac268804480ff00140f688c527d217c4064407b8246188203bc0e308d101cea05800480df38843cd823d1a3d01b610682611dcd01ae34e800480d3011c57a4057aa521282022c1b91cf9006e04d81ed1721005e357884325721e6409040159b8242cc11e90ba800b006c002801500d615cc00b8349012d00563638005002a025a002c57300ae01bc35380050fad006e2b98073049a01bc0a9800501ce518ca818057011a006c022806900da2ca4a7f40738ae6039c0a9800528c601ca01ed36b1779001600280b1000a02bc0458077007a18c403d81f503ee1dc4048803280f7001453280ae80ef15cc002807b00ee015a03dc005011202ba03bc113015d005603b801a800b00142b9806f00ee015c2f180bb032a06ec0ea81610b7d001603f8015014e0014354857300de3dd43d3836700de0cc458b8057022a178c0ab401580de1ab42b9810500f6025c00a80570b2a0b5c04384af02ca0b143a58785024e061a03dc57300de022c318816d00f6015a055d5af04a62aca048c595035a08dc78f862d079e0f346ae4087832a059a03dc07b057202ea03dc5952c5a587c15c87850376485c31682310482389c0b080d703aa0664019401780f6235403d86e3008a005c0318096802f01ec094815302121a940228017010e3cac300833100d22e8c05392f2802f054c0228533002e18c430081ca80f701ec48c809680f704a408f804500ae45b43c6880303ba01ec037918f02f10116022807d81d201660ca84d6808b01142b4857300b2043401e86a705ae4cec03e80d301220c8c0024091808a15a40ad4045811601b404880450a2502460368f2b066201f4084851f0ae6016412a8091002a01bc4fd8e650d9d02961d28a7a812301b4b0b80b480b30164039c09700ad016648c8056807b022c05780b10b2a01cc01e80b900ad00f62b98059007a01ba02cc09100e615cc03785bf02c20162039c0730f1a1f8c3a884af00fa1ab408284cf08820462039c0b1015e15cc03781830572015a01ec6e5031603a49a84035859a13bc2a789ae805f2b740e78bee8043065494d401b80361c4c121832b29ca176c0f182dd1e5251fc31f8073000a054c06c921d021e00342cd968d0ae64bec06681bb007a02bc351881e80370b7479482430656539431f80cb0042006c0178173006a02ac06380da806b18fc065802105ba3ca40888b1704860294575810b083e4a5c315402184860cac01a80210c16381201ac2dd048618fc01a80d100a603da099d62d03c104ae16e8827047e04ac000938d06022efc1e581a72cc25a02095c0011b6e2a8c1aa83bd0b99025e03b82dd0ae604141b7801500de026c03f809703d20bbc3c587870eca1ddc3d38265169e01f419886410602080c11585f120a103fe6a08ee3040e3b9a077c02d05c646040e8947d2d0102ce1fc8d7a808b15cc037807d01220be41d5800500fe15cc09580450b2a59040ec80b301730b9453280b9035a384a059c04503b2165436186b501de065407480bf0db21b740e182d50662189409980b2808b15cc07f81970122056435285190d5e1e3c0bd8183024601120c1c595006a522c532417b8d4a1abc3c7827305dd05662b9812b8d7e165433f837700fa01bc0738889002903fe0958572812302bc0588573012208c4121805701fe04ae0cb8113857201ba07fc5730d6a076407f833101d21b7207fc1050c6d03be35a895103521b7418c80be812302c405786c3012202ce2ca80b6812302bc2ca80b10122015c16e8034812302bc05881f703c602cc20a85950ae6022c35a8091034a06b40e94091a4521e143f5830d0b0214dc36e83310121034e1d280d281d7134c0f940db92c6487206bc1a1035a)))) (q (q (ReplayFast.packedGroup 6 0x69c39585c503c6115407c40538046031c018802107a62c8a010c01d006200a44d68023005a00840298149026a54b430a4021805a00740b3812f021617c4063803100460f4c010867d00de4db43948ecb0b0a1afc07886150e5617140f180f901360c743b684d11a8501be01880c700460f4c037857503e501be0b38021003a00b40978921013626840628023018e00c41e9800f02ca58cc90080c3020605f42f8816b01fa03c446b806f01f207a44b541038216065c0d1936c81f3035c4d0809b135e06e403283b501da02b611e90948047008c014802d003a167410880ad020603e40b280a7027217bc36b84da81f303c407e821101ba0d5c07c4103842200740188029135a0c0207cc16506361c4c0fd40ad842200740188029135a008c01081f305fa04e407c830102ca030c018802d0052007408180d7015903e6014801d006226b410882fd004607cc09c802d003a08440188029135a0c0401181f31f3a16740bb816481e707ec12b40ed84c623646d740659b5a421c329908c8047017435986b70046052c0a48135018a077406b85ae8047017435b80b10242008c77f82a706e5008e0618668804303b407c80c703ea00c40118f9d00ba1adc35983d30bca00a4016801d0b3a03cc03285c12bba008407781f50062031c07680231f3a0f4c02e86b301f203cc0f785e500ca577410340658d6e1acc3958064804700c406381f507a603ec011818f04021afc0bd816f030d05ee0118031018e07d407680f901f603cc1e985e101ba07dc0bd808c840f0594180418f8062031c0fa80ed01f203ec07983d30bc203742e48001031d05be269816e8403008c063803103ea0f4c07680f901f603cc2f080dd0e5617240c7c1fb013622fc0c7803b07f236046938dad14fa36520c7c039098e063a0fbc6b30d6e042c08884890e5600cc0fd8da91af9008e01880c703ea008c1e941f581f603cc0f941ef814e003c0a9c113011904e62ee8153022a0f44178813883d7190430a418f9ba2063c82041e7880a01720f0c1b904163fb2035c06b07150016285800483bb01ac431403580d600d209bc06b026d003e007800481ef01ac07b40b780d602da013c06b004d0756035828c83a725bc00241cf871e00120e6d5550009072e0358f04839301ac94f41c5875e00120e1d1a9000906f61848004837301ac27741b7883600120dac06b1ecd036603580d8836701ac92441b180d6262a0d6c06b24f106aea8f8004835317ec00241a780d618020d2c06b18c106860358ae2833301ac0da418d80d628e20c3cefd0009061637c8004830701ac92c404b80d6012a0bdd575000905e6035828282e701ac7dd416d80d659aa0b5d23f0009059e9e5800482cb01acae1415bab1e00120acd5910009055eab5800482ab55840024153aa1200120a1c06b1ded04a6a368004824f51cc0024121a81a001208cd35700090456a04800482270c1c00241118d320012086c6e10009042e3738004821301ac51f410780d62ea2082c06b14750406035836081ff01ac5e040f580d625c2073c06b1365037e0358bc281bb182400240db8c1a001206bc06b0599034e0358aa081a3183c00240cda27e0012057c06b15c102760358bba812f01ac5e3409380d6287a038c06b16d900e601c800500660c1c096405d8d360012029c14b0a4100e600280cd012e183c30680af00ba00e475a8071012635040fe80530002026c10e8ea124824c22049c00500e2017406680970c1e1da2038c05d006601c46a092bf1d0d01c602e81cf1d4200e401b8eb48073001402e803300723504183875e80730174057827500060334771803901be0274038813f0112024a04ec005019a025c02e860d246a3a8405782671d5609343839221039101760358005019a025c0578e5d1d2a093430680331dc61a640688eb501b2026c02e846b0b9e3eec96882d11a82000c01c80dd0432024c7508071039a1c2417a89190e2a51cc04e816b1141017675a80d300ba01ac00280cd012e1834b358ee901a602bc3078c2f0c7e35b475082190ba635042028ed681a7001403580cd012e036493c80af049a1834363966b1dd218fc6b68ea10432350420280f51dae268c2e985a11d55034604d8005056e3a5405780cd012e18340198223042e3504750924104fe0c1c98040af80d6001406680970c1e0b3475a8f6703f607c474a4097800a3b9c0578ee50136034475a80972cbe3a1c03581bc815f14dc77380cd0136034475a80af01a615a4743806b01a23ad40198e19249205541518d4104423a82069c06b01a617dc03c8c23079610449f587fd0bd5034e002965f1839034610f8229044a3a846a087b51d29033600280331dc63b3c46c8d41019a0c1c04140cd81a23ad40668ee71dc63b3c46c8d4104c63b5c3788ea1009e3a5410b809a81a301ac7678ee311b235049ba80f525fe0b3416880010b15033676782091dc502e61ac8004815f00141ac806b01fe154c32182cc811301ac04440a39816001204bc005060e00ca049c1471d0d02463b680e3014501e6b2f8004809301ac5904033800a024404b80491ff202c430780331342026c0f680ae8067001404b80b10c1e01247fc92d5013600cc03c81ed186501e600292d500662d8202ec1ed16c100ce002806b0136025c96a80b10c1a01247fc80d303da017401990cb2cd6) (q (ReplayFast.packedGroup 6 0xa48e74053805258da027c00b02261342022c00b0226003c046802d0d8e26845a684e31f323a247a38fb1023a3f7201ac029273900b60058113025900a6005812105ea0454158874503b6075c01680290866049c0078113006a03a40b18a352ad205f40378155011a069c00680b71b3e39ac73c8e751cfe0c3c5664035821a0d7a019ce8b137e39ec3da821f1ced00c6089800a803b00c400e86a500310076017800f0a56026c01a8631006607b4177878d0ea21f8c00c81891f5a026400e81248067042c0194035813614ac79f807f0f4e2d84ae58b1080630adc295832b05ba009c04f810b0d4a065c030402f801e042c0da802f0d4a033c0cb825e805f06d415b800f0a562d4c61982cb17220b7401392f3091a0792013c10b0c6205a47128f291c62090c97d819f1f6d0086295812d005e02240108c7106d654443d3874d0f0e1f740c48099004e00c2019c08713f100c604c863116a6520400c8441003a2fea013c6310b5a009c793402181ae14ac04d8021134100be0968c79005e00c401989a0804300846f58fbd05f100864d0800f021614cc0ef815b135e17b401087871a4a2762019c10b287e0dac4d787a700c637ac79f4031805e04b463c8e7b033205e40188e8f001e042c295836b0f4e1d343c387dd1e7e06241778631013227e4004801d04da06ec90e403198f214ac0f1836b0f5a1e9c357874d295a18c442c402f825a31e429581fb1d1e082c1b587a70e9a1f7479f81890c62373404c802780320076437826b0ed90036096824d09a20074006802701ae111404d802f03f60044747402f83a60c7469b862314c9009e00e84d1025a11141268026801b0074268824d025a026c15d800d004f023406b8e7a801b007404d82bb134207a4268824d025a00340e98026801b007404d82bb134207a4268824d025a0034013c1fb01ae3a3a006c00f13420934268809b03d20bbc3c687e3003a0aec09680d718f23a3c3118d3712f207a4295870513be02ac2ca89af001a12b426588d9099d007600e80e68043028c03b401d89a209340968049003a00840f482ef0f1a1cf4013831d0eda0532013c08d017207ec73a4021803a023409684d10aba034a00ec09b025a1344024824d03d20bbc3c5880d003a05640e980d703f63a3c01393b703690076177878d0fc61db44378018802b05c407183a51b2d004e0e5844e802335a41ae400b8016004406686b7014e004cb30802f002a03b40e0868100420bea00ac015003a06ac0fd8030803b00bc00996610016004406686b7016201cc05382150c2a01bc00e913b00425802018c015002601cc0538031015a00ca018c1ab01ae020c18a907701923fd200ac02f0022033435b86b3016200c406d801502e61ed409d4031a40202d200ac013002900be13e8013816200442f0819d24821bc400580cd0d6e1acc053802103520a8c009802f01a2015a009c011019a02c42f080a70d6e002c0ce802103524904a7286f1001601cc0c6801302ea057401a4021a4820abc0bf82f702020654b4083248017004406686b3014e02c406a80210bc249042a8800a804357143be4011804206b404d8011008a171c010809b006202c4202803bab8a58ca018c021035a030c06686b300e617d405e803300624dd401d92c910b10116010819b05fd00860108045016210144894047957e23142c88b58808b00840c280ef013636a44cc80cd0d661adc02381a500e6011417e84191359011e010818501de03ca010c0ef019a1ad43598073008e014c0198021009e03ca010c05300660334359807300ae005423a84a928aa03c4010885903fa01540af804480af01cc0298033019a1ad4359804f8356015c00ac0810029011e05380ef019a1acc9ba803b10b24b24062871302020bfa01dc0cd0d6602c435a80732cda00ec0fd804f003a07e201dc073019a1acc05886b52cda00cc023937509120cbc532803a808f011c03483a5013a026c15d90748077026c14c86e900763fca077c0a705fe52e40c140ed81b602c2041c0cd0d6e1acc05880db0356026c07680832ba2178485d40eda0fa4dd40268ffb051203260f881b4818f0324ae040bdaba24b2414c405788ea0b4c02b40ad964644ec26d4083862a08d46e04081810236ec46c90ac8103098c3298db880a700c46e08227216500c601d83f91b710076037801d0102166401680312bea01740e685c301ae1acc4718052806300740188029135a020c06e81bc810701bc00e808103e5019603280cc80df008400e806f00ca00c401489ad01061bc417e408380e6029c591406f8162008400e80658226020a011c06501da02b46da402180de008c30a801d005200b44f780ef0b8a1afc011802100de031c01883d303e603e40f584a126da1b0405e802d003a04c4018809b01fa270412c89a681fb059c03984d105ea17ca077c023018a0744077800f1b4503be010802300de031c01883d303e616f4016801d03a200a44f780c3018a12840778057001606ecb408357064d03be36180ef017503e600e8029005a27bc06380c30d661ad435b810b0b8a015c8c0810f2a4502f6063803100460f4c07e81f280df008c01883b0804300c401080230761014e05e809a8043031c018802307a607cc0168031003a00a4011861513de014c0538113025e00842f880c707a603f407884a103d6) (ReplayFast.packedGroup 6 0x28415d863500960072027c22d27261d8c2b88ad6807735ec9808ba5080a013a014c0090016026c068801103f6035c00a80310be218c4014806726022e94202803b009f38b47f68fe7128a3fa201dc01103f6035c0da801d0dde080c2e984c7029d00a631880090016026c068801103f6035c00a85f1004a35ec00e84c71b010096004800b0136034400881fb01ae00542f88147028a3c2400ec011036a3e94408878f05de006e5688048802b0024018800b0be219242e486470036034404d80d703f600447f781b1036a007445f8d89002a490431886c11e1a28cc7d280250282204474b878f244e38f4b3b401d813600c40339301174a10147199011200e402c070843d0ba609249c988370fa9005601888bf002a490480b862b073228cc0bc81c08037002400585c90c8e006c018800701ae04640dc8f1f0c76165408b82d30045006e018800b000e1724323809b02320c74b278f1f0c76165408b924105a636642e98dda8013002c2e48647001200fc31f8031000e1b1c02d801b135e0b7458b83111c963ca41aa8243004e451c31592fb1f6e3e0a00dc0310d8e18fc065873f061a0cdc00d80d12c9e3c7c2ca8b41022e0b4c26c803b0d0212d40ca81430266092c167401b8062268404d89d703da014a004c09b0016001c2f88647009e007418e80d10002016c02e8519001200a407f8337122229aa004c00b000e17c435180711722006c48b8b79007200245c540298016001c2f8868d0b2207b491487850f0e58e43d395cb00ad0076323800b009e001c2f886c7003a2c440248337005201765a98b110d46000402d89171672002405d8313143100a6027809b0e7e18fc01885c901a2593c78f85951682045c169803b028600a200ec00b01361a3400e805d03c607b453280fe80bb191c02780710136001c2f885c9245216243c285d12c7212b402b80ff01a22f2478f4057a4521e2c4068fa50c66041c25780558176016a027c73f0c7e00c458b83111c960d4c1958243004e37f456e8e510366248200ec04f003a078c165802714ca006a013c63f048603da00ec00b0be2026c177878b0eca08b4101822f2bfa18fc01885c90c8e04b400e80d11e3e165408b82d305290076177878d0ea200745c88a6b05ba3ca429594aa803b0adc17787870f4e1e2c406800b0be2191c7d286ad0072015400e8a2905ba009a028cd770ba6360a005d0590136002c2fb80508017002c0188b5300f2275c5de8c1d09c601141b486c92019014603c809b00161a8c5de87170c8e00c40288b4d13a20cfc57a81ed27721e9c02ac36706620cdc5458b8a80a300c404d800b0d462ef438b864700a2268456b84e300aa2dec198833715162c4202ac5370a760162028c0310136002c3518bbd0d1a191c0f688c50c6200e46d38deb00a6090c028862b0a7606ea029c0312bfa26ba028c031011e25e201cc039008b138c0288f0280731b241b385710f4d002e04d803f001600e42e4813f0c0e00e43b6831d043637ba005c0390436012401f8031023e0c743b680451bde002c6ab806d1da901166ed800b1db500fe01880e68073012403c809d0062039c271811f017203fc2fb81ed006f405401ac8491dd900b605c876c80530c74045400b807e002a012c2f30015005617a800a800f044400540058016001c01a80db08ae07cc2f08005004a00b401480151b5a0fe4845402da0820fe46ca40298016001401a80db08ae00dc04d82171b02002c01a80db08ae0014014804f1a7500a6005803501ba054442440258016001401a80db08ae001c0f985e11ba6410c012809b043a4232012c00b006a036c22b800703e6178400ac0d72266072406c89950049001601a80dd01b6005404d8031001600e401a80db08ae04b4006802d1b3e00a4002402d807214cc0168645034e04a201cc153001500b60058113001600d406d800708ae0374088808d025a003403181fb1b3e00b4005811301ae06e410581e101663fba00ad57d074a2fea003c03501b603ec0038391227a136a003c00b022604b4005803501b6001ca2a8457001a00540024035801601740858152802b002c08980db002a00346cf802d813600a618e876d1a85005600580db01ba00a4089819925b202240f985e10016044c3b6809b063a007c00a8dd28053002c0898645011a00040db4003800600a4485800b021a000c0e181390241007e6a18eb7043a3a8a001c00b005a003c089808d008a000c5a68a1909c6398a001c00b003e044c007808d005a01144908121174a4c0401a811b0006014c01c401f8016007c089800f011a00b4022892105e204340f381ce80a73a2474089451d0500d6022800f006a043403e80531716071c049405385ae4bac5314045801600d40868113134226bc02b807c803f002c0ab8115003e015401a81272cea0434156861d0c4a0254089800f011a00b407481a71c5203940ec8e4d124201a44d0401f8016045409380350226003c046802d0052048408680552cea014c068804501d21c6c26c8f9d003e01944908069935e015e0c5897880a7002c01a812700a60154b3a85370226003c08680e9034e0114034863f00b602dc31681d9088e078c728841501d602fc16a805680d3002c089800d001e023401680290d8e035c0fd8d9f1cf639ac73b8e791cfe3be473a405785d21e143f5858080ab))) (q (ReplayFast.packedGroup 6 0x1e007809b14d6004c01889d6800b00dc0038019001e001404d8a77090e00242f880e309ba0b243e2801b006225e200dc31d012100665de809b0062005e00784d10049005600780ff0136005400485f101b6038c26e8104802b002c06f40118c8a06da005c00b0022005c07f400b8006006400b800b027e00fa005c00f002e048c04d80150c8602e42e4812d003a006c0058096803b1db4073401b9dde05b444080c7010a007a00cc09b0172005c2e48031000603d4035812d02120c743b6800b1a8612fc77740178062005c00c801114d5005e00c8979005a026c00480150c8602e400c800f12f20c7400b81c5025a35c200bc0b9025a134400b40198062000c096809b002a0044007801913ae006c60e84e3026d006e0088031001e005404d812d00060064091802f0041006609180b90032277c009c76d0025006605c86430012005c0e285c900160064777816d018e007a00cc0070c8617243b6887d000200646a889c5014a14b44d74017811a3a240ff876d13a1005604d80150062003200aca03002a02e406b800f024600c409680172b4e3ada00bc0b9036200b400940158062003c0088a01024602bc0da80d7025a263c010808d11e5004e18e8022800f001c00440118062003c03d800f0136004400181ed0dee00542fb81ed277216443548927004a0bbc1d183ad0f0a004c01889de80271a3400b82db096219d2008c00f013600542fb81ed2772164400180110026138c00d93b7015206fc35483a3075a12f41778785003a1a340d78016803b00240038c291606021c6ec401b801e17e404d401583da0fea009c0110bee07b49dc84fd0b22004c9db81bf07460eb49a982ef0f1a1f8c43784cb0962005400bc8551026002c36585d50bae11b402f8205051e091200ac009000e301c02a8b028027203c40887e30f1e52ba008c5f70b22038c22e400f8136003c004801701ba2d62007c011001e02e45a9400f802a2d34007801300162d82009c02b002a2d3400785c9004e00440048b530036190c01889a1038a0c740c98df1002600746e5402b802a2d3400785c9004e2d84005803113420c74015816d119a37c2015d0a7097e36d200ac035005615a42e480490d8e1a3400593cd162200c4013812d011a064c00a8e88805700ac2e480378c2a0022015c0b9002d009e004801701a200c413489a0802f2d4c008c027002e1aac06b85a503f601242338009000e17c40088b611fde32ac007803d169a011c0e181fe804f005c06b85a503f601242338009000e004401381c301c63f9a013c0090092005c23380d70b4a07ec0088fef0d461aac2f8804709863f9a00bc0350056191c0058b59002e00dc58888a50c8a0124b568841046210540dd80271431005e004800700162d640e180e300921a8c2f885a513f22ce4294863f006e005c588402b806a1b1c3518009000e17c42d280391622007401d81c301c600ac4fc8b390a521412015c009000e00ac0438b4c80570024003804900b602ec0158a18807700d401c8b1100922d6434693cc80731a8c00480070be200e45ac89171672018c0ef80bb14322d342c78031134100e63518009000e070c0718009000e070c19585f10b4a18fc03082432c92166c28c85dd016e18b40f1804d22b207cc1238f26806f191c005964916b100d60018b608067036c0044027895e14f2004c03100f20024013800d1321009e0048027025a02342688e8b01722d2c12789da804f048400489a1004e048c4ef89d70d463dd43d3800901ce04b404d843f00f202341b58e75056e00ca013c00912f100765b084ed0091002619c8008802b00346cf4009802a048404d8b6100920024588801d063a1db4a5a95ca803b04845b08049066e1a8c03c8bbd169a0d9c97987ab0172200c4fc80411c1d002609f8015001201e45a684e303010026013801d002a01240908b61000a2d6434680090d99009e00e813f002a012404d8331271a058403c8b4d09c604b450c808d0e9e3a2a00ec015003a006c04d401da0b204fc06b809b003a3ae418b80111fe1007604d9059002a04840518bbd15ae2d840248b530d46298200ac079003a00d42718bbd002a04fc04d802701fe07b4a1085a9006d009e04d80b9004d00d600e809c804714ac0c8401d803a01e45de80230053138c0228a430a6e0162013c76d177a009a011c079003a1a8c014802320b23632014c09b177a005403a876d03da02e460e402380f2026c5de801d00461db4013c31d032100961098076804718c404d8079017230740f682ef0f0e1e9c09e800105ba009c06082431e5248f412d8aa30cd1007600e8079177a04fc090809b1852138c1b481910f4e0c741b580b91e2608a401a401d8242025a00ad4570cd619b4976400b8016002400a801d0062001c2e4864702323c7c31d8595022e0b4c3b680d70372008a00ec0090062002c068809b003a264401f880b13ad0076004800b0136034400881fb01ae00540188649003a051c012812d1d1d009600580d1001219240188015003a00946e681a10d5a00a404d8011000e0aec233803915ea126429981d52285007604d80d1002207ec06b85f1007606d402782030ba6010c02884011b0e360400e8d21098e34cc913862e8087026c068801103f6035c2f89301174a10147179009029e007607081b5008610f412487d50e2a) (q (ReplayFast.packedGroup 3 0x2c09f801100061b1c004800f023e001c00a800f0136003400987a70f0e0bbc0f68223004229a2009c00506ce0cc4009812b15fd00460058c2300222ef4001800f023e00a2008c00b0035000e0058003186d002600b8001800a001c00c8015001e002c019801b000e0014004809b0be200cc6118c2d023e118427e8aff00020044600401b8062276a00cc005001600cc01884e313b5005e0028007013600cc007800b002e07b46c4803113b621246b84017800a001c0198c2c80272e5c61b40078172001601880050012037400589db000a002406e800f0136002c0098a70800b00c4003800501362e7400b4005800a) (ReplayFast.packedGroup 0 0x14019800b00060004001800f0036008c538400380ce0014019800b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37314 : (runProg 6 (evenMask 217) (s37314,get4 s37314 0) p37314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h42 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37314 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7535 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4931 u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R (R Z5744 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2681,(R Z6891 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z190 u84 84),Z4046,(R Z7697 u98 98),(R Z190 u84 84)⟩,⟨Z1124,(R Z5066 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6146,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R (R Z7074 u16 16) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4312 u90 90),(R Z7843 u108 108),Z387⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5310 u56 56) u120 120),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2326,(R Z6602 u98 98),Z2326,Z2326⟩,⟨Z3333,(R (R Z7196 u16 16) u75 75),Z3333,Z3333⟩⟩,⟨⟨Z661,(R (R Z4752 u84 84) u90 90),Z661,Z661⟩,⟨Z1654,Z5560,Z1654,Z1654⟩,⟨Z2500,(R Z6798 u98 98),Z2500,Z2500⟩,⟨Z3547,(R Z7400 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3822,Z7582,(R u65 Z25 65)⟩,⟨Z980,(R Z4968 u78 78),Z980,Z980⟩,⟨Z1902,Z5842,Z1902,Z1902⟩,⟨(R u117 Z2757 117),(R Z6932 u16 16),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z270,(R Z4097 u78 78),(R Z7723 u108 108),Z270⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),(R (R Z6334 u16 16) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3123 u108 108),Z7102,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u42 Z458 42),(R (R Z4458 u56 56) u120 120),(R u42 Z458 42),(R u42 Z458 42)⟩,⟨(R Z1496 u125 125),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2358 62),Z6717,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R (R Z7252 u28 28) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u42 Z1714 42),(R (R Z5595 u56 56) u120 120),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6820,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3611,(R (R Z7440 u16 16) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7607 u98 98),(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),(R Z4995 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1943,Z5955,Z1943,Z1943⟩,⟨(R u126 Z2815 126),Z6986,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),(R (R Z7755 u28 28) u108 108),(R u71 Z319 71)⟩,⟨Z1203,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨(R u42 Z2143 42),(R Z6418 u98 98),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u126 Z3208 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R (R Z4662 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1579 u27 27),(R Z5392 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2415,Z6743,Z2415,Z2415⟩,⟨Z3441,(R Z7300 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z811,Z4852,Z811,Z811⟩,⟨Z1792,(R (R Z5640 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2608,(R (R Z6844 u28 28) u108 108),Z2608,Z2608⟩,⟨Z3649,(R Z7474 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,Z7673,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5037 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z7042 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4263 u90 90),(R Z7798 u98 98),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5241,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2254 42),Z6510,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u126 Z3291 126),Z7160,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z599,(R (R Z4724 u56 56) u120 120),Z599,Z599⟩,⟨Z1603,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1603,Z1603⟩,⟨(R u107 Z2440 107),Z6774,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,(R Z7356 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z859,Z4903,Z859,Z859⟩,⟨Z1824,(R (R Z5695 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2649,(R Z6870 u108 108),Z2649,Z2649⟩,⟨Z3712,(R Z7508 u108 108),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7547,(R u1 Z12 1)⟩,⟨Z940,(R (R Z4938 u78 78) u90 90),Z940,Z940⟩,⟨(R (R Z1865 u98 98) u108 108),Z5752,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2694,Z6895,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4060 u78 78) u90 90),(R Z7706 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5072 u84 84),Z1128,Z1128⟩,⟨Z2031,Z6162,Z2031,Z2031⟩,⟨(R u57 Z3019 57),(R (R Z7078 u16 16) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1439,(R Z5329 u90 90),Z1439,Z1439⟩,⟨Z2334,(R Z6638 u108 108),Z2334,Z2334⟩,⟨Z3352,(R Z7204 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4768 u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1658,Z5566,Z1658,Z1658⟩,⟨Z2504,(R Z6802 u108 108),Z2504,Z2504⟩,⟨Z3566,(R Z7409 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7589 u28 28) u98 98),(R u65 Z29 65)⟩,⟨Z989,(R (R (R Z4976 u56 56) u78 78) u120 120),Z989,Z989⟩,⟨(R u117 Z1914 117),(R (R Z5851 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6941 u16 16),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7735 u28 28),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5141 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),Z6358,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3181 62),Z7112,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4486,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),(R Z5356 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6724,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3390,(R Z7262 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z791,Z4815,Z791,Z791⟩,⟨(R u42 Z1727 42),(R (R Z5605 u56 56) u120 120),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2572,(R Z6829 u28 28),Z2572,Z2572⟩,⟨Z3616,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7619 u108 108),(R u1 Z45 1)⟩,⟨(R u117 Z1067 117),(R Z5004 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1953,Z5974,Z1953,Z1953⟩,⟨Z2842,(R Z6999 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7761 u28 28),(R u71 Z324 71)⟩,⟨Z1222,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6434 u108 108),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3231,(R Z7141 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4682 u56 56) u120 120),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1583,(R Z5397 u90 90),Z1583,Z1583⟩,⟨(R Z2426 u43 43),(R (R Z6749 u16 16) u75 75),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3447,Z7309,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),Z4881,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5656,Z1797,Z1797⟩,⟨Z2613,Z6851,Z2613,Z2613⟩,⟨Z3663,(R Z7478 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z3978 u84 84),Z7677,Z158⟩,⟨Z1104,(R Z5042 u78 78),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z6051,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R (R Z7049 u75 75) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4284 u90 90),(R (R Z7808 u98 98) u108 108),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5262,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2258 42),Z6530,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u126 Z3303 126),Z7166,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,(R (R Z4733 u78 78) u84 84),Z618,Z618⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5514,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2454,(R Z6782 u16 16),Z2454,Z2454⟩,⟨Z3519,(R Z7366 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z875,(R (R Z4908 u78 78) u84 84),Z875,Z875⟩,⟨Z1828,(R (R Z5706 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2661 u123 123),Z6875,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3732,Z7515,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7557 u108 108),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R (R Z4944 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1869 u108 108),Z5821,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2713 u120 120),Z6899,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4071 u78 78),Z7712,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z6190 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7085 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u125 125),(R Z6674 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R (R Z7217 u28 28) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4781 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5574 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z6808 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7417 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R (R Z7593 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z1023,(R Z4980 u78 78),Z1023,Z1023⟩,⟨Z1927,(R (R Z5860 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2772,Z6953,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R (R Z7743 u28 28) u98 98),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5147 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6374,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 Z3200 126),Z7119,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4524,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1553,(R Z5362 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z6733 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7278 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z803,Z4825,Z803,Z803⟩,⟨Z1765,(R (R Z5629 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2582 u58 58),Z6833,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3633,(R (R Z7457 u16 16) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7637,(R u65 Z66 65)⟩,⟨Z1079,(R Z5010 u78 78),Z1079,Z1079⟩,⟨(R Z1971 u98 98),Z5994,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u117 Z2862 117),(R Z7023 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4208,(R (R Z7772 u98 98) u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5197 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6466,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3235 u64 64),(R (R Z7148 u98 98) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z584,Z4692,Z584,Z584⟩,⟨Z1589,(R Z5402 u90 90),Z1589,Z1589⟩,⟨Z2430,(R (R Z6754 u28 28) u75 75),Z2430,Z2430⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4886 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),Z5680,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2626,(R Z6858 u98 98),Z2626,Z2626⟩,⟨Z3677,(R Z7486 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z163,Z3995,(R Z7684 u108 108),Z163⟩,⟨Z1110,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z6111 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7062,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4292 u90 90),(R (R Z7813 u98 98) u108 108),(R u71 Z364 71)⟩,⟨(R u91 Z1368 91),(R (R Z5289 u56 56) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2262,(R Z6550 u28 28),Z2262,Z2262⟩,⟨Z3318,(R Z7179 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z641,(R Z4738 u78 78),Z641,Z641⟩,⟨Z1638,Z5525,Z1638,Z1638⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6788 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3525,(R Z7384 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z882,(R (R Z4915 u78 78) u84 84),Z882,Z882⟩,⟨Z1832,Z5731,Z1832,Z1832⟩,⟨Z2666,(R Z6880 u108 108),Z2666,Z2666⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨Z973,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z973,Z973⟩,⟨(R Z1894 u53 53),(R (R Z5836 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6920,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4091 u78 78),(R Z7719 u108 108),Z247⟩,⟨(R u7 Z1145 7),(R Z5102 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R Z6294 u16 16),Z2067,Z2067⟩,⟨Z3115,Z7093,Z3115,Z3115⟩⟩,⟨⟨(R u42 Z450 42),Z4440,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1485,(R Z5341 u90 90),Z1485,Z1485⟩,⟨Z2348,Z6702,Z2348,Z2348⟩,⟨Z3376,(R (R Z7240 u75 75) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R Z4791 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6814 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R (R Z7430 u16 16) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7599,(R u1 Z37 1)⟩,⟨(R Z1049 u53 53),(R Z4986 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1934,Z5868,Z1934,Z1934⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6967 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4138 u84 84),(R Z7749 u28 28),(R u7 Z315 7)⟩,⟨Z1187,(R Z5171 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z7126,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4640 u56 56) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1563,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,⟨Z3433,(R (R Z7288 u75 75) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z807 u78 78),Z4842,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2590,(R (R Z6840 u28 28) u98 98),Z2590,Z2590⟩,⟨Z3642,(R (R (R Z7464 u16 16) u98 98) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7654,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨(R Z1975 u98 98),Z6010,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u117 Z2866 117),(R Z7032 u108 108),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4242 u56 56) u120 120),(R Z7783 u108 108),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z5206 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6494 u28 28),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7154 u108 108),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4704,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1594,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1594,Z1594⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩,⟨Z3500,(R Z7343 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),Z4893,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R (R Z5690 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2642,Z6864,Z2642,Z2642⟩,⟨Z3696,(R Z7497 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4038 u56 56) u120 120),(R Z7691 u28 28),Z182⟩,⟨Z1116,(R Z5056 u78 78),Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z6127,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z7070 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7834,(R u71 Z368 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5300 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2316,Z6574,Z2316,Z2316⟩,⟨Z3323,(R (R Z7188 u16 16) u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,(R (R Z5539 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2488,Z6794,Z2488,Z2488⟩,⟨Z3533,(R Z7392 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4921 u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5737,Z1836,Z1836⟩,⟨Z2674,Z6887,Z2674,Z2674⟩,⟨Z3755,(R Z7526 u28 28),Z3755,Z3755⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7539 u98 98),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z4934 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨Z1851,Z5746,Z1851,Z1851⟩,⟨Z2682,Z6892,Z2682,Z2682⟩⟩,⟨⟨(R Z191 u84 84),(R Z4055 u78 78),Z7699,(R Z191 u84 84)⟩,⟨Z1125,(R Z5067 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z6150,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7075 u16 16),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4371,(R Z7844 u108 108),(R u1 Z389 1)⟩,⟨(R u91 Z1426 91),(R (R Z5311 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2328,(R (R Z6614 u98 98) u108 108),Z2328,Z2328⟩,⟨Z3337,(R (R Z7197 u16 16) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4754 u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1655,(R (R Z5563 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2501 u108 108),Z6799,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3550,(R Z7404 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7584 u108 108),(R u65 Z26 65)⟩,⟨Z982,(R Z4971 u78 78),Z982,Z982⟩,⟨(R u117 Z1903 117),(R (R Z5844 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),(R (R Z6938 u16 16) u98 98),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z272,(R Z4099 u78 78),(R Z7727 u108 108),Z272⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,(R Z6342 u16 16),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7103 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u42 Z459 42),(R (R Z4459 u56 56) u120 120),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z1497 u125 125),(R Z5350 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6718,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3385,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R Z4797 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u42 Z1720 42),Z5596,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6822,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R (R Z7446 u16 16) u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R (R Z7608 u98 98) u108 108),(R u1 Z42 1)⟩,⟨(R u117 Z1058 117),(R Z4996 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R u126 Z2816 126),(R Z6988 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4170 u84 84),(R Z7756 u28 28),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5181 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u42 Z2147 42),Z6422,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u126 Z3209 126),(R Z7135 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z550,(R (R Z4663 u56 56) u120 120),Z550,Z550⟩,⟨(R u91 Z1580 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2417,(R Z6744 u108 108),Z2417,Z2417⟩,⟨Z3443,(R Z7301 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4853,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),(R (R Z5644 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2610 u98 98),(R Z6846 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3651,(R (R Z7475 u16 16) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3974 u78 78),(R Z7674 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),Z6031,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R (R Z7043 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4264 u90 90),(R (R Z7799 u98 98) u108 108),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5244 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2255 42),Z6514,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u126 Z3293 126),(R Z7163 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z603,(R (R Z4726 u56 56) u120 120),Z603,Z603⟩,⟨Z1606,(R Z5417 u90 90),Z1606,Z1606⟩,⟨(R u107 Z2444 107),(R Z6775 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3509,(R Z7357 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z864,(R (R Z4904 u78 78) u84 84),Z864,Z864⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨Z2655,Z6871,Z2655,Z2655⟩,⟨Z3713,(R Z7512 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z7548 u108 108),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R (R Z4939 u78 78) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5817,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2695,Z6896,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4066 u78 78),(R Z7707 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5075 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2041,Z6163,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7080 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5332 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,⟨Z3353,(R Z7209 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4771,Z705,Z705⟩,⟨Z1659,(R (R Z5569 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2505 u108 108),Z6804,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3568,(R Z7412 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨(R Z992 u28 28),(R Z4977 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1919,Z5852,Z1919,Z1919⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6942 u16 16) u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4119 u78 78),(R Z7736 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5142 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),Z6359,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3182 62),Z7113,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4502 u56 56) u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u126 Z1535 126),(R Z5357 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6725,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3415,(R (R Z7266 u75 75) u98 98),Z3415,Z3415⟩⟩,⟨⟨Z794,Z4819,Z794,Z794⟩,⟨(R u42 Z1729 42),Z5606,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2576,Z6830,Z2576,Z2576⟩,⟨Z3618,(R (R Z7451 u16 16) u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7627 u108 108),(R u65 Z62 65)⟩,⟨Z1070,(R Z5005 u78 78),Z1070,Z1070⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R (R Z2848 u53 53) u56 56),Z7003,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),(R Z7762 u28 28),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5192 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6442,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R Z3232 u64 64),(R Z7145 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4683 u56 56) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u91 Z1584 91),(R Z5398 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2427 u43 43),(R Z6750 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3451,Z7314,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z825 1),Z4882,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1799 107),Z5657,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2619,(R Z6852 u108 108),Z2619,Z2619⟩,⟨Z3665,(R (R Z7479 u16 16) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,Z3984,(R Z7678 u108 108),Z160⟩,⟨Z1105,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6054,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),(R Z7053 u16 16),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4286 u90 90),(R Z7809 u98 98),(R u71 Z361 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5265 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2259,(R (R Z6538 u28 28) u98 98),Z2259,Z2259⟩,⟨(R u126 Z3306 126),(R Z7167 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4734 u78 78),Z620,Z620⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5516,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R (R Z6783 u16 16) u28 28),Z2459,Z2459⟩,⟨Z3521,Z7367,Z3521,Z3521⟩⟩,⟨⟨Z877,(R (R Z4910 u78 78) u84 84),Z877,Z877⟩,⟨Z1829,Z5707,Z1829,Z1829⟩,⟨(R Z2663 u123 123),Z6876,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3733,Z7516,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R Z7561 u108 108),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R (R Z4945 u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5825 u56 56) u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6900,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4072 u78 78),Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R (R Z6218 u75 75) u108 108),Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7089,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z436 u75 75),Z4417,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1470 u30 30),(R Z5338 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u125 125),Z6682,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,(R Z7221 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4783,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R (R Z7419 u16 16) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z1044,(R Z4983 u78 78),Z1044,Z1044⟩,⟨Z1928,(R (R Z5861 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6955 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4127 u84 84) u90 90),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5165 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6378,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),Z7122,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4527,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1555,(R Z5366 u90 90),Z1555,Z1555⟩,⟨(R u126 Z2388 126),Z6734,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R (R Z7279 u75 75) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z804,(R (R Z4835 u56 56) u120 120),Z804,Z804⟩,⟨Z1766,Z5630,Z1766,Z1766⟩,⟨(R Z2584 u58 58),Z6834,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3635,(R (R Z7461 u16 16) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7639 u108 108),(R u65 Z67 65)⟩,⟨Z1080,(R Z5011 u78 78),Z1080,Z1080⟩,⟨(R Z1972 u98 98),(R Z5998 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u117 Z2863 117),Z7025,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4228,Z7777,(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z6470,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3246,(R Z7149 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z586,(R (R Z4698 u56 56) u120 120),Z586,Z586⟩,⟨(R u91 Z1590 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u107 Z2432 107),(R (R Z6756 u75 75) u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7328 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R (R Z5684 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2632,(R (R Z6859 u98 98) u108 108),Z2632,Z2632⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,Z4002,(R Z7688 u28 28),Z164⟩,⟨Z1113,(R Z5050 u78 78),Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z6114,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7064 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4296 u90 90),(R Z7823 u108 108),(R u71 Z365 71)⟩,⟨(R u91 Z1369 91),Z5292,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2267 u43 43),(R (R Z6554 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3319,(R Z7182 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4739 u78 78),Z644,Z644⟩,⟨Z1639,(R (R Z5529 u56 56) u120 120),Z1639,Z1639⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z6789 u16 16) u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3528,Z7386,Z3528,Z3528⟩⟩,⟨⟨Z887,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z887,Z887⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨Z2668,(R Z6884 u75 75),Z2668,Z2668⟩,⟨Z3741,(R (R Z7523 u28 28) u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,Z7572,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4950 u78 78) u90 90),Z974,Z974⟩,⟨(R Z1895 u53 53),Z5837,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6924 u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R Z4092 u78 78),Z7720,Z267⟩,⟨(R u7 Z1146 7),(R Z5108 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z6306 u16 16),Z2069,Z2069⟩,⟨(R (R Z3118 u108 108) u123 123),Z7096,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z452,Z4443,Z452,Z452⟩,⟨Z1487,(R Z5344 u90 90),Z1487,Z1487⟩,⟨(R u62 Z2351 62),Z6710,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z7242 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),(R Z4792 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5585 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6815,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3608,(R (R Z7434 u16 16) u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7601 u108 108),(R u1 Z38 1)⟩,⟨Z1051,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1051,Z1051⟩,⟨Z1936,(R (R Z5872 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6976,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4140 u84 84),(R (R Z7750 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1193,(R Z5172 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z6398,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7128 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4642,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1574 u27 27),(R Z5371 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2404,(R Z6740 u98 98),Z2404,Z2404⟩,⟨Z3434,(R (R Z7289 u75 75) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z808 u78 78),Z4843,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1789 u43 43),(R (R Z5635 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2593,(R Z6841 u28 28),Z2593,Z2593⟩,⟨Z3644,(R Z7468 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z7656 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R Z5034 u78 78),Z1089,Z1089⟩,⟨(R Z1976 u98 98),(R Z6014 u108 108),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2868,(R Z7033 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4243 u56 56) u120 120),(R Z7787 u108 108),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R Z5207 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6498,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7156,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4708,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1595,(R Z5410 u90 90),Z1595,Z1595⟩,⟨Z2437,Z6765,Z2437,Z2437⟩,⟨Z3501,(R Z7345 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4895 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨Z2643,(R Z6865 u108 108),Z2643,Z2643⟩,⟨Z3707,Z7499,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4039 u56 56) u120 120),(R Z7692 u28 28),Z185⟩,⟨Z1118,(R Z5059 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z6130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z7071 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7837 u108 108),(R u71 Z369 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5301,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2318,Z6578,Z2318,Z2318⟩,⟨Z3325,(R (R Z7189 u16 16) u75 75),Z3325,Z3325⟩⟩,⟨⟨(R Z650 u78 78),(R Z4749 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1649,Z5540,Z1649,Z1649⟩,⟨Z2489,Z6795,Z2489,Z2489⟩,⟨Z3534,(R Z7393 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4926 u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,(R (R Z5740 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2675,Z6888,Z2675,Z2675⟩,⟨Z3756,(R (R Z7527 u28 28) u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7541 u98 98),(R u1 Z6 1)⟩,⟨Z921,(R Z4935 u78 78),Z921,Z921⟩,⟨Z1854,(R (R Z5750 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2686,(R Z6893 u98 98),Z2686,Z2686⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4058 u78 78) u90 90),(R Z7701 u108 108),(R Z192 u84 84)⟩,⟨Z1126,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z6154 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7076 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4372,(R Z7849 u108 108),(R u1 Z392 1)⟩,⟨(R u91 Z1427 91),(R Z5327 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,(R Z6622 u98 98),Z2330,Z2330⟩,⟨Z3341,(R (R (R Z7198 u16 16) u75 75) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4762 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1656,Z5564,Z1656,Z1656⟩,⟨(R Z2502 u108 108),Z6800,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3563,(R Z7405 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,Z7586,(R u65 Z27 65)⟩,⟨Z983,(R Z4972 u78 78),Z983,Z983⟩,⟨(R u117 Z1905 117),Z5846,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),(R Z6939 u16 16),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z289,(R Z4100 u78 78),(R Z7728 u108 108),Z289⟩,⟨(R u71 Z1163 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),Z6350,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7105,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u42 Z460 42),Z4464,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R Z1498 u125 125),(R Z5351 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2362 62),Z6722,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7259 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R Z754 u75 75),(R Z4798 u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u42 Z1723 42),Z5601,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2560,Z6823,Z2560,Z2560⟩,⟨Z3614,(R (R Z7447 u16 16) u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7609 u98 98),(R u1 Z43 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R Z5962 u75 75),Z1949,Z1949⟩,⟨(R u126 Z2818 126),(R Z6995 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R Z7757 u28 28),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u42 Z2149 42),Z6426,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7136 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z555,Z4666,Z555,Z555⟩,⟨Z1581,(R Z5395 u90 90),Z1581,Z1581⟩,⟨(R Z2423 u43 43),Z6746,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R Z7302 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4856 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R (R Z5650 u56 56) u120 120),Z1794,Z1794⟩,⟨(R Z2611 u98 98),Z6849,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3653,(R Z7476 u16 16),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3975 u78 78),Z7675,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5040 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7047 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4271 u90 90),(R Z7801 u98 98),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5245,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2256 42),(R Z6518 u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u126 Z3294 126),Z7164,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z609,(R (R Z4727 u56 56) u120 120),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5509,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z6779 u16 16),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3512,(R (R Z7358 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z866,(R (R (R Z4905 u78 78) u84 84) u90 90),Z866,Z866⟩,⟨Z1826,(R (R Z5699 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2658,Z6873,Z2658,Z2658⟩,⟨Z3715,Z7513,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7552,(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R (R Z4940 u78 78) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1867 u98 98),Z5818,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2700,(R Z6897 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4067 u78 78),(R (R Z7708 u98 98) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6166,Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z7082,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4411 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5333 u90 90),Z1447,Z1447⟩,⟨Z2339,Z6646,Z2339,Z2339⟩,⟨Z3355,(R (R Z7211 u75 75) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4777,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u108 108),Z6806,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3569,(R (R Z7413 u16 16) u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R Z994 u28 28),(R Z4978 u78 78),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1924,(R (R Z5854 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R u117 Z2770 117) u125 125),Z6948,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4120 u78 78),(R (R Z7741 u28 28) u98 98),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7114 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z4504 u56 56) u120 120),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2368 62),(R Z6727 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,(R (R (R Z7268 u75 75) u98 98) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z801,Z4820,Z801,Z801⟩,⟨(R u42 Z1732 42),Z5607,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2579,(R Z6831 u98 98),Z2579,Z2579⟩,⟨Z3619,(R Z7454 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7628 u108 108),(R u65 Z63 65)⟩,⟨Z1076,(R Z5006 u78 78),Z1076,Z1076⟩,⟨Z1965,Z5986,Z1965,Z1965⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7005 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4188 u84 84),(R (R Z7764 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5194 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6450,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3233 u64 64),(R Z7146 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4684 u56 56) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u91 Z1586 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2428 107),(R Z6751 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R Z7316 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z827 1),Z4883,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1802 107),(R (R Z5660 u56 56) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2620,(R Z6856 u98 98),Z2620,Z2620⟩,⟨Z3672,(R Z7481 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,(R Z3986 u90 90),(R Z7682 u108 108),Z161⟩,⟨Z1107,(R Z5045 u78 78),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z6058,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z7057,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4288 u90 90),(R Z7810 u98 98),(R u71 Z362 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5266,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2260,(R Z6542 u28 28),Z2260,Z2260⟩,⟨(R Z3315 u120 120),(R Z7168 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z621,(R (R Z4735 u78 78) u90 90),Z621,Z621⟩,⟨Z1635,(R (R Z5518 u56 56) u120 120),Z1635,Z1635⟩,⟨(R Z2475 u64 64),(R (R Z6785 u16 16) u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,Z7377,Z3522,Z3522⟩⟩,⟨⟨Z879,(R (R Z4913 u78 78) u84 84),Z879,Z879⟩,⟨Z1830,Z5725,Z1830,Z1830⟩,⟨(R Z2664 u123 123),(R Z6878 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3735,Z7517,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7562 u108 108),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z4946 u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5829 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6911 u75 75),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4079 u78 78),(R Z7714 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z6226 u75 75),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7090,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4420,Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z5339 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2346 u125 125),(R Z6694 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7232 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4785 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6810 u98 98),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,(R Z7427 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7595 u28 28),Z35⟩,⟨(R Z1046 u53 53),(R Z4984 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,(R (R Z5866 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u62 Z2790 62),(R Z6961 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4128 u84 84) u90 90),(R (R Z7746 u28 28) u98 98),(R u7 Z306 7)⟩,⟨Z1177,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6386 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),Z7123,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4543 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1556,(R Z5367 u90 90),Z1556,Z1556⟩,⟨(R (R Z2396 u78 78) u106 106),Z6735,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3428,(R Z7284 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R Z805 u78 78),Z4837,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1768,Z5631,Z1768,Z1768⟩,⟨(R Z2585 u58 58),(R Z6835 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3639,(R (R Z7462 u16 16) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7646 u28 28),(R u65 Z69 65)⟩,⟨Z1082,(R Z5029 u78 78),Z1082,Z1082⟩,⟨(R Z1973 u98 98),Z6002,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u117 Z2864 117),Z7028,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R Z7778 u108 108),(R u71 Z330 71)⟩,⟨Z1235,(R Z5202 u90 90),Z1235,Z1235⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6478 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3247,(R Z7150 u98 98),Z3247,Z3247⟩⟩,⟨⟨Z589,(R (R Z4699 u56 56) u120 120),Z589,Z589⟩,⟨(R u91 Z1591 91),(R Z5406 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2433 107),(R Z6758 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3488,Z7337,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z847 65),Z4888,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨Z2634,(R Z6860 u98 98),Z2634,Z2634⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z165,Z4018,(R (R Z7689 u28 28) u98 98),Z165⟩,⟨Z1114,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6118,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7068 u16 16),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4301 u56 56) u90 90) u120 120),Z7825,(R u71 Z366 71)⟩,⟨(R u91 Z1372 91),(R (R Z5295 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2295,(R Z6562 u28 28),Z2295,Z2295⟩,⟨Z3321,(R (R Z7184 u75 75) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z646 u78 78),(R Z4743 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1640,Z5534,Z1640,Z1640⟩,⟨Z2482,(R Z6791 u16 16),Z2482,Z2482⟩,⟨Z3530,(R Z7388 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z897,(R (R Z4919 u78 78) u84 84),Z897,Z897⟩,⟨Z1834,(R (R Z5735 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2669,Z6885,Z2669,Z2669⟩,⟨Z3753,(R Z7524 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7574 u108 108),(R u65 Z22 65)⟩,⟨Z976,(R (R Z4951 u78 78) u90 90),Z976,Z976⟩,⟨Z1899,(R (R Z5840 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u117 Z2749 117),Z6926,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z268,(R Z4093 u78 78),Z7721,Z268⟩,⟨(R u7 Z1148 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6322 u16 16),Z2071,Z2071⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7097 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u42 Z453 42),Z4448,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1490,(R Z5345 u90 90),Z1490,Z1490⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6713,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3380,(R (R Z7244 u75 75) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),(R Z4793 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1706 u98 98),Z5586,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2547 121),Z6816,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z7437 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7605 u98 98),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),(R Z4989 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z5947,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6978 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),(R Z7752 u28 28),(R u7 Z317 7)⟩,⟨Z1194,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1194,Z1194⟩,⟨(R u42 Z2138 42),Z6406,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3206 126),(R Z7131 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4651,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1577,(R Z5372 u90 90),Z1577,Z1577⟩,⟨Z2405,Z6741,Z2405,Z2405⟩,⟨Z3437,(R Z7293 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z809,(R (R Z4846 u56 56) u120 120),Z809,Z809⟩,⟨(R Z1790 u43 43),Z5636,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2599,(R Z6842 u28 28),Z2599,Z2599⟩,⟨Z3645,(R Z7469 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R Z7661 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R Z5035 u78 78),Z1092,Z1092⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨Z2869,(R (R Z7038 u16 16) u75 75),Z2869,Z2869⟩⟩,⟨⟨Z334,(R Z4259 u90 90),(R Z7791 u108 108),Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5229,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6502 u98 98),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7158,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4722 u56 56) u120 120),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u91 Z1597 91),(R Z5411 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u107 Z2438 107),Z6766,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7347,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4901 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5692,Z1822,Z1822⟩,⟨Z2645,Z6867,Z2645,Z2645⟩,⟨Z3708,Z7501,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4040 u56 56) u120 120),(R (R Z7693 u28 28) u108 108),(R Z188 u84 84)⟩,⟨Z1119,(R Z5060 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4309 u90 90),(R Z7838 u108 108),(R u71 Z370 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5302,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2320,(R Z6586 u108 108),Z2320,Z2320⟩,⟨Z3326,(R (R (R Z7192 u16 16) u28 28) u75 75),Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4750 u78 78),Z651,Z651⟩,⟨Z1650,Z5541,Z1650,Z1650⟩,⟨Z2490,(R Z6796 u28 28),Z2490,Z2490⟩,⟨Z3545,(R Z7394 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4929 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,Z5741,Z1838,Z1838⟩,⟨Z2676,Z6889,Z2676,Z2676⟩,⟨Z3757,(R Z7529 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R (R Z7542 u98 98) u108 108),(R u1 Z7 1)⟩,⟨(R Z938 u27 27),(R Z4936 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1863,(R (R Z5751 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2689 u56 56),Z6894,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z194,(R (R Z4059 u78 78) u90 90),(R Z7705 u98 98),Z194⟩,⟨Z1127,(R Z5071 u84 84),Z1127,Z1127⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7077 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4376,(R Z7851 u108 108),(R u1 Z398 1)⟩,⟨(R u91 Z1430 91),(R Z5328 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2332,(R Z6626 u98 98),Z2332,Z2332⟩,⟨Z3351,(R (R Z7200 u16 16) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1657,Z5565,Z1657,Z1657⟩,⟨(R Z2503 u108 108),Z6801,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3564,(R (R Z7407 u16 16) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z986,(R Z4973 u78 78),Z986,Z986⟩,⟨(R u117 Z1911 117),(R (R Z5850 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6940 u16 16),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z292,(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7729 u108 108),Z292⟩,⟨(R u71 Z1165 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z6354,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7108 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z461,Z4468,Z461,Z461⟩,⟨(R Z1499 u125 125),(R Z5355 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2364 62),(R Z6723 u98 98),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R (R Z7261 u75 75) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z790,Z4814,Z790,Z790⟩,⟨(R u42 Z1726 42),Z5602,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2567,(R Z6825 u108 108),Z2567,Z2567⟩,⟨Z3615,(R (R Z7448 u16 16) u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7618,(R u1 Z44 1)⟩,⟨(R u117 Z1064 117),(R Z5000 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z5970 u16 16),Z1952,Z1952⟩,⟨Z2825,(R (R Z6997 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7759 u28 28) u108 108),(R u71 Z322 71)⟩,⟨Z1210,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1210,Z1210⟩,⟨(R u42 Z2151 42),Z6430,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3211,Z7139,Z3211,Z3211⟩⟩,⟨⟨Z561,Z4676,Z561,Z561⟩,⟨Z1582,(R Z5396 u90 90),Z1582,Z1582⟩,⟨(R Z2424 u43 43),Z6747,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3446,(R (R Z7303 u16 16) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4880 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u107 Z1796 107),(R (R Z5651 u56 56) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2612 u98 98),Z6850,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3661,(R Z7477 u16 16),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u78 78),Z7676,Z141⟩,⟨Z1103,(R Z5041 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6050,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z7048 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4283 u90 90),(R (R Z7804 u98 98) u108 108),(R u7 Z341 7)⟩,⟨Z1296,(R (R Z5255 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u42 Z2257 42),Z6526,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u126 Z3302 126),Z7165,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5510,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6780 u16 16),Z2451,Z2451⟩,⟨Z3517,Z7364,Z3517,Z3517⟩⟩,⟨⟨Z868,(R (R Z4907 u78 78) u84 84),Z868,Z868⟩,⟨Z1827,(R (R Z5705 u56 56) u120 120),Z1827,Z1827⟩,⟨(R Z2660 u123 123),(R Z6874 u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3729,(R Z7514 u98 98),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z7553 u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R (R Z4941 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5820 u56 56) u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2706,Z6898,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u78 78),(R Z7709 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),(R Z6178 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4412 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5334 u90 90),Z1461,Z1461⟩,⟨(R Z2342 u125 125),Z6650,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z7216 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4778,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5571,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6807,Z2507,Z2507⟩,⟨Z3570,(R Z7416 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),(R Z4979 u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1925,Z5856,Z1925,Z1925⟩,⟨(R (R u117 Z2771 117) u125 125),Z6952,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4124 u84 84),(R (R Z7742 u28 28) u98 98),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5146 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6370 u98 98),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7118 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4508,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5361 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2377 126),(R Z6731 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z7272 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z802,(R (R Z4823 u56 56) u120 120),Z802,Z802⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨(R Z2581 u58 58),Z6832,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3620,(R Z7455 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7633 u28 28),(R u65 Z64 65)⟩,⟨Z1077,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1077,Z1077⟩,⟨Z1966,(R Z5990 u28 28),Z1966,Z1966⟩,⟨(R Z2850 u56 56),Z7022,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4191 u90 90),(R (R Z7765 u28 28) u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z6462 u98 98),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R Z3234 u64 64),(R Z7147 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z583,Z4688,Z583,Z583⟩,⟨Z1588,(R Z5401 u90 90),Z1588,Z1588⟩,⟨Z2429,(R Z6753 u75 75),Z2429,Z2429⟩,⟨Z3454,(R Z7322 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z5661,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2623,(R Z6857 u98 98),Z2623,Z2623⟩,⟨Z3675,(R (R Z7484 u16 16) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z162,(R Z3988 u90 90),(R Z7683 u108 108),Z162⟩,⟨Z1108,(R Z5046 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6094,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7058 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4291 u90 90),(R (R Z7812 u98 98) u108 108),(R u71 Z363 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5267,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,(R Z6546 u28 28),Z2261,Z2261⟩,⟨Z3317,(R Z7169 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4737 u78 78),Z625,Z625⟩,⟨Z1637,Z5519,Z1637,Z1637⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6787 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3524,Z7383,Z3524,Z3524⟩⟩,⟨⟨Z880,(R (R Z4914 u78 78) u84 84),Z880,Z880⟩,⟨Z1831,(R (R Z5729 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2665 u123 123),(R Z6879 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3737,(R Z7518 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7563 u108 108),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4947 u78 78) u90 90),Z971,Z971⟩,⟨Z1893,(R (R Z5835 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2716 u84 84),(R (R Z6913 u75 75) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4090 u78 78),Z7718,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z6286,Z2061,Z2061⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7091 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u42 Z447 42),Z4428,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R Z1472 u30 30),(R Z5340 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),(R Z6698 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R (R Z7234 u75 75) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4786 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R Z7428 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨(R Z1047 u53 53),(R Z4985 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,(R (R Z5867 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4136 u84 84),(R Z7748 u28 28),(R u7 Z308 7)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6390,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7124 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4639 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R Z5368 u90 90),Z1557,Z1557⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨Z3430,(R (R Z7287 u75 75) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z806 u78 78),Z4838,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1787 u43 43),Z5632,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2586 u58 58),Z6837,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3641,(R (R Z7463 u16 16) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7647 u28 28),Z88⟩,⟨Z1083,(R Z5030 u78 78),Z1083,Z1083⟩,⟨Z1974,Z6006,Z1974,Z1974⟩,⟨(R u117 Z2865 117),(R Z7031 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,Z7782,(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6486,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3257,Z7153,Z3257,Z3257⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4700 u56 56) u120 120),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1592 91),(R Z5407 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2434 107),(R (R Z6760 u75 75) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z7339 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4891 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5687,Z1819,Z1819⟩,⟨Z2635,(R Z6861 u98 98),Z2635,Z2635⟩,⟨Z3691,Z7495,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z166,Z4022,(R Z7690 u28 28),Z166⟩,⟨Z1115,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6126,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z7069 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7828 u108 108),(R u71 Z367 71)⟩,⟨(R u91 Z1378 91),Z5297,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,(R Z6566 u28 28),Z2310,Z2310⟩,⟨Z3322,(R Z7185 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u78 78),(R Z4745 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,Z5535,Z1643,Z1643⟩,⟨Z2484,Z6793,Z2484,Z2484⟩,⟨Z3531,Z7389,Z3531,Z3531⟩⟩,⟨⟨Z909,(R (R Z4920 u78 78) u84 84),Z909,Z909⟩,⟨Z1835,Z5736,Z1835,Z1835⟩,⟨Z2670,(R Z6886 u16 16),Z2670,Z2670⟩,⟨Z3754,(R Z7525 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨Z977,(R Z4966 u78 78),Z977,Z977⟩,⟨(R u117 Z1900 117),Z5841,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),(R Z6928 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z269,(R Z4095 u78 78),Z7722,Z269⟩,⟨(R u7 Z1149 7),(R Z5116 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R Z6326 u16 16),Z2074,Z2074⟩,⟨(R (R Z3121 u108 108) u123 123),Z7101,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u42 Z456 42),Z4452,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1495 u125 125),(R Z5346 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2356 62),(R Z6716 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R (R Z7251 u28 28) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4794 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1713,Z5591,Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7438 u16 16),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7606 u98 98),(R u1 Z40 1)⟩,⟨Z1054,(R Z4990 u78 78),Z1054,Z1054⟩,⟨Z1940,Z5954,Z1940,Z1940⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6984 u98 98),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R Z7754 u28 28),(R u71 Z318 71)⟩,⟨Z1199,(R Z5178 u84 84),Z1199,Z1199⟩,⟨(R u42 Z2140 42),(R Z6410 u28 28),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u126 Z3207 126),(R Z7132 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,Z4652,Z546,Z546⟩,⟨(R Z1578 u27 27),(R Z5390 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2411,Z6742,Z2411,Z2411⟩,⟨Z3439,(R (R Z7299 u16 16) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R Z810 u78 78),Z4847,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1791 u43 43),Z5637,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2607 u98 98),(R Z6843 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3647,(R (R Z7470 u16 16) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),Z7667,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5036 u78 78),Z1095,Z1095⟩,⟨(R u7 Z1981 7),Z6026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u120 120),(R Z7040 u75 75),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4260 u90 90),(R Z7792 u108 108),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5232 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u42 Z2253 42),Z6506,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7159 u108 108),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4723 u56 56) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u91 Z1598 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2439 107),Z6773,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,(R Z7349 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4902 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,⟨Z2646,Z6869,Z2646,Z2646⟩,⟨Z3710,Z7506,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z189,Z4042,(R Z7695 u28 28),Z189⟩,⟨Z1123,(R Z5062 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R Z6138 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7073 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R Z4311 u90 90),(R Z7839 u108 108),Z386⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R Z5304 u56 56) u120 120),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2325,Z6594,Z2325,Z2325⟩,⟨Z3328,(R (R Z7195 u16 16) u75 75),Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4751 u84 84),Z657,Z657⟩,⟨Z1653,Z5559,Z1653,Z1653⟩,⟨Z2495,Z6797,Z2495,Z2495⟩,⟨Z3546,(R Z7398 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R Z915 u90 90),(R Z4930 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1844,Z5742,Z1844,Z1844⟩,⟨Z2680,Z6890,Z2680,Z2680⟩,⟨Z3759,Z7533,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37314 ok37314)
