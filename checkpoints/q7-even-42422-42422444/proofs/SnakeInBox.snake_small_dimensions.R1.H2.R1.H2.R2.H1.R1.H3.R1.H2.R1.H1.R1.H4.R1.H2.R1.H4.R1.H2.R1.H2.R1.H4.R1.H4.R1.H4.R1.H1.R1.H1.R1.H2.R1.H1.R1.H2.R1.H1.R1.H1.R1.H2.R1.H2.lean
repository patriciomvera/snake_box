import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 909834889216999492) (lf 90117)) (node (lf 1315075282931302404) (lf 112156897542168) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 8265123224305089069100) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 828744803935240200) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 8264961085922410414108) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 7822320312737077985344) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 918834388602028086) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 11543593004) (lf 12953575583) (lf 12953575583)) (node (lf 12765561280206010400794) (lf 8265123239698251857992) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 1117019160485757030) (lf 14832345243) (lf 14832345243)) (node (lf 7822338331541218279556) (lf 14630649946) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 1117009263874408532) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 8781650066171335786528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3506547) (lf 1071984267011932264) (lf 1597575)) (node (lf 1035927981531652230) (lf 119853479051288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 94565517049900) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535279146) (lf 90169080578056) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552868493) (lf 85768618082315) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 900805694897848348) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 954868680830386240) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 107761535320076) (lf 974951) (lf 974951))) (node (node (lf 1745029) (lf 1008911876090232843) (lf 1745029) (lf 1745029)) (node (lf 106115691389105) (lf 112163071557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869853) (lf 9150539935839179931724) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 96767358402586) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1116978477548142616) (lf 12819112095) (lf 12819112095)) (node (lf 127008023060679) (lf 16643981424) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005126304) (lf 1035945569556414550) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3506557) (lf 8560226106682844512324) (lf 1122437)) (node (lf 24741897609229) (lf 7517061144) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8043735279319965663286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 1071957875511640072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 13691314252) (lf 1695889) (lf 1695889)) (node (lf 135802505339063) (lf 963856089278496796) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 9150566950839874437184) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 7674566193072293806102) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 963870386419851398) (lf 112157702848523) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 126457259802696) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 112157300392012) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 828759099197227040) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293657) (lf 918828887084204056) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 864785693569187884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 119854284488794) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 96768432144426) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 196615) (lf 127556905664586) (lf 1368199)) (node (lf 792728653582860428) (lf 136349911810076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 981884781439172662) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 130851011411976) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 868363) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 1116978477548732444) (lf 136352328261814) (lf 136352328261814)) (node (lf 118211661586583) (lf 8043699260418551283784) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105565) (lf 8781442895090918227990) (lf 2105565) (lf 2105565))) (node (node (lf 14698111123) (lf 1117010364392734806) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 14227898452) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195735) (lf 981901273710936148) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079196) (lf 981890277923356696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044949476249747592) (lf 918828889097732140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407143526567) (lf 136347495776356) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 8560181059691454447664) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 1044942878038360132) (lf 548875)) (node (lf 94569074278532) (lf 1117004865827602456) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458688581) (lf 981879284283686956) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500738633) (lf 6493947543058389352456) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 10470088732) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 7822284264148849655836) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 900825486107148352) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 8560009903114404757516) (lf 2023651) (lf 2023651))) (node (node (lf 1237139) (lf 1008906378532012043) (lf 1237139) (lf 1237139)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 9150593976835685220424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 111060741341206) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 136348770959472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954875284611965060) (lf 15033253984) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 12986944728738600452128) (lf 981902373625217110) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375425) (lf 96768029491236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3424633) (lf 108864402407486) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1117012562409111576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 864791191127326774) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742821) (lf 91268592222216) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 11543830572) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 8265060165114212745244) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 8043744292016778559552) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 111060070252556) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 105562176880704) (lf 30238650343447) (lf 30238650343447)) (node (lf 141300197744817) (lf 123158187999296) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241820749) (lf 963882477557563468) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 108861986488346) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 13422362648) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 8264961094718503436332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 1008926170010091610) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 130855037943876) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 100066027552796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 954863183674900534) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 107761266884616) (lf 7584210991) (lf 7584210991))) (node (node (lf 1302663) (lf 14227767307) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 981870487385358364) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531287651155091524) (lf 1008911877164236864) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 141303956185273) (lf 90170020102166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 153933305790472) (lf 1035944471588290644) (lf 153933305790472) (lf 153933305790472)) (node (lf 13624713411) (lf 116561923440716) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 1035940071998275660) (lf 6510338139) (lf 6510338139)) (node (lf 3522845) (lf 8191147090228696973344) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919820304) (lf 1008900880973791256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128106595147973) (lf 7896107278036934131756) (lf 128106595147973) (lf 128106595147973)) (node (lf 56631493189671) (lf 123152416669792) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 1071957877793341482) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 94567060045848) (lf 130855843250256) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 7527046286976412385308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1008906379203444790) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 828744804203675660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 1138800) (lf 5436088337) (lf 5436088337)) (node (lf 12752076954) (lf 1116978477548781596) (lf 12752076954) (lf 12752076954)) (node (lf 999917328870719638) (lf 8265096218100487585864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7449862207) (lf 12349259798) (lf 7449862207) (lf 7449862207))) (node (node (lf 33537319477275) (lf 119853479051271) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 136353669906516) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 1008922871475208276) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 8781532972581023940640) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 105560632983576) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8043735273822407524396) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 1117019159479058534) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 8191291214212866113584) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1044943977549987910) (lf 1106053)) (node (lf 10847144912192639614982) (lf 116555346771992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 1008900881645305900) (lf 59928551661581) (lf 59928551661581)) (node (lf 16644907238) (lf 828750301493461000) (lf 16644907238) (lf 16644907238))) (node (node (lf 80999653353768227677749252) (lf 819740897712504843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 864776897073512476) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (node (lf 991349) (lf 7453250294686092181516) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 100063074762763) (lf 14161207443) (lf 14161207443)) (node (lf 35738356260897) (lf 119858981978166) (lf 35738356260897) (lf 35738356260897)) (node (lf 999920078253867162) (lf 109958679838792) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 122055857782806) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 900805692213133336) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 868452) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490641) (lf 8486511197877514797142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506497) (lf 108862657576996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3539321) (lf 130854635290686) (lf 1089541)) (node (lf 11611234467) (lf 123152819290136) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 900819988146356278) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 96766150443016) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046286980976582794) (lf 12214255627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680279) (lf 9150503880653881835548) (lf 34638307680279) (lf 34638307680279)) (node (lf 14295916739) (lf 963875880487796800) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 122055186694156) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 981896874993221643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197695649) (lf 12885819456) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305051) (lf 981896876067078220) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 8781695098869074690074) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 14630469656) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 9150593986731289870426) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 108862791794726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 114362497499206) (lf 13221798021)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8265105215404137693238) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 108860778528776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (node (lf 1107989974287311014) (lf 1008892085149630492) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120960574963908) (lf 105560633278528) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905708339384) (lf 93468555034646) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10404098780955983101962) (lf 1117009263874179079) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161600707) (lf 13691027532) (lf 14161600707) (lf 14161600707)) (node (lf 6510338127) (lf 8043744303011894837332) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 882806692772347936) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 1116987273641295896) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035269) (lf 900814490588217388) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118798886) (lf 1035951067114553440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 8781559999676346351658) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 105557411430411) (lf 130856782774366) (lf 900799099506311300)) (node (lf 7449485359) (lf 8264916049926136627228) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 100062672486454) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 82472767504396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 819749699241558060) (lf 11879456909) (lf 11879456909)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 9150539933640156676168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 7674701301061115166742) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10478164982626875817996) (lf 119854284357643) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 112713432342723) (lf 126458199326806) (lf 112713432342723) (lf 112713432342723)) (node (lf 8265145767599913156766) (lf 1035944469373681748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457325) (lf 114359947362336) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 963880277192015896) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 954857686519414828) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 101166881873968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 8560289146082511536176) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1044949475108126800) (lf 1597573)) (node (lf 127005875364007) (lf 1008923970718318616) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 94565114347564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16644907208) (lf 87970057289736) (lf 16644907208) (lf 16644907208))) (node (node (lf 95117487743109) (lf 963856091224653852) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681342992) (lf 9150449837458353291292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 9150503900445091135552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 8560081960708442816524) (lf 991351) (lf 991351))) (node (node (lf 1745043) (lf 963875882433953856) (lf 1745043) (lf 1745043)) (node (lf 1441187619047702560) (lf 12214681654) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 8265096220299510841420) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8191075029336124031002) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 85768618082328) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 15435956326) (lf 118210990497987) (lf 118210990497987)) (node (lf 141302345375905) (lf 117654858530902) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 127554355527716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 8781541999571487998020) (lf 2483134469)) (node (lf 26941055131685) (lf 7517011992) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 8486421108292781178934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 936849886690279432) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 9150539909450900865052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 981890278594658368) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 84672461881366) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 112159246549068) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231119008) (lf 117661166649416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 1008918473831350348) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 6494001599448057430048) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 868376) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 8043645201829859950636) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280612) (lf 1117012562409193562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244369) (lf 8781587019075087368230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 127556637229126) (lf 319495)) (node (lf 130303739125901) (lf 10469802012) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 963870383332311094) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 114358336749576) (lf 16040706222) (lf 16040706222))) (node (node (lf 1140957193) (lf 1138788) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 9150593952646429409308) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 105560633327680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 892989) (lf 7305703369191469744150) (lf 892989) (lf 892989))) (node (node (lf 10537361555) (lf 1008923970718318603) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087583) (lf 963886875604074580) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 999900283084193824) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454621) (lf 1035927976698888216) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249747652) (lf 7896125292435443646508) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777063) (lf 126450951569508) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 12349472816) (lf 3490139) (lf 3490139)))) (node (node (node (lf 109960827576452) (lf 119855827861528) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 774704905331245084) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1035927977370370102) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 828747003226963980) (lf 958515) (lf 958515))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 4228309039) (lf 119858310889516) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 8486466154184659615816) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 7674728322658879438870) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10478164998020239958028) (lf 7114358795) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 123159932829786) (lf 112713432342661) (lf 112713432342661)) (node (lf 1004422578034032798) (lf 1035944469642133588) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244337) (lf 122056528871456) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1117002666804314136) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 963864884968865836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243941) (lf 13959602256) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359079) (lf 12752191550) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 936856486981271620) (lf 155653)) (node (lf 1315106069256880132) (lf 1035940071326973976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921925) (lf 981879283478380588) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 7305586267904576503816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 7113736203) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9150404801462079504412) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 7896107289032050409536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 918834384642424843) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372719) (lf 11543642156) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765570287405265141786) (lf 981894677043822664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251))) (node (node (lf 10805813389) (lf 9060614250) (lf 10805813389) (lf 10805813389)) (node (lf 918844288368394372) (lf 136354072559706) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555735073) (lf 8265123247394833252438) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277117) (lf 8781695102167609573408) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204363) (lf 3252619) (lf 107764890763326) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1035947767908483096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 1116987273641803820) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355929156955920744490) (lf 8781388844198808289288) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293049477) (lf 85769020735499) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 9150485866255372320796) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 954868681233039424) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 8560172032700990390284) (lf 974935) (lf 974935))) (node (node (lf 116558702723204) (lf 105559827677195) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115691389089) (lf 116561118134336) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 8043744298613848326220) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 882806692369694746) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 11543085080) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 7822239236948668891180) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564843680) (lf 117655261233238) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293511) (lf 12349390886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 8781587035567761784900) (lf 11074084997)) (node (lf 33538393350181) (lf 136347495776280) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 8265096208204882935862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211051) (lf 104462731952136) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 13690830859) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 963856089681149980) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 1008911876358930496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956300009) (lf 87970996813846) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7896026205551422750854) (lf 1117004867103031372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 13422641224) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 112157703045196) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 7305703374689027883040) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293649) (lf 954857684640038936) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259970569) (lf 864785693971841068) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616135) (lf 1117012562409242714) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 8560081977201117233194) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 1105944) (lf 130855440597066) (lf 1630343)) (node (lf 1062946280693907620) (lf 6715389547731715719196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 981884781841825846) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 8781695088973470040072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 917511) (lf 3288473609) (lf 3288473609)) (node (lf 12819194011) (lf 1035913683316555804) (lf 12819194011) (lf 12819194011)) (node (lf 135804653068487) (lf 9150503904843137646664) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941725) (lf 855785094336987158) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 1008926169741606919) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 126458065109076) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195727) (lf 981901274113589332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 107762877497376) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 105559827677208) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476249731208) (lf 918828889500385324) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 127008828350631) (lf 136347495825508) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 111062486171696) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 1071964475802632260) (lf 286739)) (node (lf 1368103) (lf 1008922871206674456) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9150566939844758159404) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 7453178234893030866952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 10469212171) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 7896071240443822080028) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 9150485886046581620800) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 8781370831999322030092) (lf 2023635) (lf 2023635))) (node (node (lf 1269907) (lf 100062672109579) (lf 1269907) (lf 1269907)) (node (lf 864796144030826654) (lf 112162400469046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 109958679789640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 10469212184) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 15033303136) (lf 1630279) (lf 1630279)) (node (lf 1585320401457250336) (lf 981902374027870294) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408193) (lf 8560081973902582349860) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8191246185913173721150) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 123152013983768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 864791191529979958) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 6494019600652427411464) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515685) (lf 918820092602056732) (lf 1515685) (lf 1515685)) (node (lf 6107586627) (lf 8265105220901695832128) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 8191264172823892541452) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 105560632983563) (lf 47830836387863) (lf 47830836387863)) (node (lf 141300197744801) (lf 12885721152) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820701) (lf 9150548943038434689100) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 111061009776666) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 13690830872) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 819749697295401004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181475939) (lf 8486511200076538052698) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 7674701309857208188966) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 8781695121958818873412) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 105563585773596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 954863184077553718) (lf 6376005711) (lf 6376005711)) (node (lf 7449960551) (lf 8560172030501967134728) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 981870487788011548) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804051) (lf 9150593972437638709312) (lf 14832804051) (lf 14832804051)) (node (lf 140754200477928) (lf 828753600967917590) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1261025489527685128) (lf 116555346771975) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161584323) (lf 117661435084876) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 112157703094348) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 8560081971703559094304) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919787536) (lf 94564711235608) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 110514274869385) (lf 8043681230626878980140) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 123152819322976) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 107763548586026) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 94560952975371) (lf 8560289163674697580624) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 7822194192156302082076) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1008906379606097974) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 7231799293808627335180) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 16643981319) (lf 5436219409) (lf 5436219409)) (node (lf 1392794) (lf 1116978477548830748) (lf 1392794) (lf 1392794)) (node (lf 1108007568553951382) (lf 954873078876897352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640652382) (lf 999900282413105174) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 33537319477261) (lf 119855827943514) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505150469) (lf 119861129461846) (lf 55530505150469) (lf 55530505150469)) (node (lf 122610245099727) (lf 1008922871877861460) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 7674737335355692335136) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1116998268757737496) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8265096202707324796972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 136347495825514) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 122057602613296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1071965575314260038) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 116555749425176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 1008900882047959084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638249672) (lf 7231844327605877866504) (lf 15638249672) (lf 15638249672))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 8486367050803601473564) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322191048) (lf 918839883811356736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958565) (lf 93467883945996) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 123157516910646) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 1117002666804592712) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 127553416003606) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 918820090991050776) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 917604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 1008923971389489238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 8560181053094384680996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7674737355146901635140) (lf 872488965)) (node (lf 11745452195) (lf 1117015860944044056) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 9150485880549023481910) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 855785093397463048) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046286980775231620) (lf 12214951990) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 954848889621086236) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 963875880890449984) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 127552744914956) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279848181766) (lf 981896878281670732) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 141300197630113) (lf 136352327729216) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 981896876469731404) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 90170691190816) (lf 3424537) (lf 3424537))) (node (node (lf 35736342749209) (lf 15033171992) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453701) (lf 7527136367765052981292) (lf 44535120453701) (lf 44535120453701)) (node (lf 126459072495778) (lf 1035947767908565082) (lf 126459072495778) (lf 126459072495778)) (node (lf 3490125) (lf 8781559997477323096102) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 9059893259) (lf 8560226107782356140102) (lf 1105927)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 963870382527004726) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 8560181037701221892104) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695919) (lf 819207) (lf 1695919) (lf 1695919)) (node (lf 1107989974287310998) (lf 8486511165991677591580) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761367) (lf 1116998268758032448) (lf 1761367) (lf 1761367)) (node (lf 140754200363192) (lf 828759098526138390) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10404368998033136959498) (lf 1117009264881107028) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 126457528238156) (lf 15235342531) (lf 15235342531)) (node (lf 6510338079) (lf 8265105231896812109908) (lf 6510338079) (lf 6510338079)) (node (lf 3293473) (lf 891813892027105312) (lf 3293473) (lf 3293473))) (node (node (lf 123708011454623) (lf 864791188308672536) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 900814490990870572) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608643271) (lf 9150621011627589025888) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 127554758180906) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 112159246352408) (lf 130857453863016) (lf 900799099506311300)) (node (lf 3154468903) (lf 774704904525938716) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 100063075139638) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 8191029985643268849676) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 1423172670715166748) (lf 112161729380396) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1794139) (lf 8043744296414825070664) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 104463671476246) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164998020239958042) (lf 1117012563415990362) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111478853827) (lf 14362165334) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708973726) (lf 116555346903124) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522861) (lf 8191291205416773091360) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 1008916274136809496) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 9150539918246993887276) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 122058139672670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 8781650074967428808752) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 14899675230) (lf 1138823)) (node (lf 819750800901554310) (lf 117654858416152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 94565517000748) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 8191075019440519381000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112709673787525) (lf 963856087935844363) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124826914795126800) (lf 7527172387765978988572) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322158224) (lf 7896161332227578953792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 12349177868) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286277) (lf 963875879145439243) (lf 1286277) (lf 1286277)) (node (lf 11806208975238779502624) (lf 12214730806) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510321755) (lf 954875277900152908) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8560009910810986151962) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1035913683047514136) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 136354877866086) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153045214564942032) (lf 117655261184086) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342661) (lf 130852890460196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 111063828348996) (lf 4630618117)) (node (lf 33538393350187) (lf 136347495727128) (lf 33538393350187) (lf 33538393350187)) (node (lf 8117504253868195217548) (lf 918834386655871030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 12349145096) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 12886040640) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 8043744272225569259548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569923) (lf 8486484164185122619456) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 8559982887014198624278) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 112157300195339) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231053472) (lf 119860189937736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305037) (lf 1008918474234003532) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 917528) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 8265006130714777223212) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678058756990325784612) (lf 1035947768177016922) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342673) (lf 122056931524646) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 9060614155) (lf 130855172161606) (lf 581639)) (node (lf 97318390243469) (lf 126454307012636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150548930943806783542) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 8560226073697495678984) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 15436144742) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 1035913683048103964) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419007622332438) (lf 1116998268758081600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 761917) (lf 7674638250666331865110) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 117654858416139) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 963886876006727764) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 1044936279357980704) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 100062672109592) (lf 123708011454609) (lf 123708011454609)) (node (lf 936859236700815496) (lf 8043699245025388494892) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805324288199) (lf 126451354222692) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1044936280431722544) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138699) (lf 123154362794008) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 9150359765465805717532) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 100063075188790) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1008900880973791243) (lf 11879587985) (lf 11879587985)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625001034) (lf 963880278534307912) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3187075) (lf 107762206408726) (lf 3187075) (lf 3187075))) (node (node (lf 10805813403) (lf 9060614244) (lf 10805813403) (lf 10805813403)) (node (lf 117111478853765) (lf 14630551642) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 1035944470044786772) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 127554087092256) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 954875276826345496) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 963864885371519020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 999903583229689918) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 13154844740) (lf 286725)) (node (lf 11611185315) (lf 112157300195352) (lf 11611185315) (lf 11611185315)) (node (lf 51132727140427) (lf 8486484153190006341676) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642341) (lf 82472499068936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155211) (lf 9060614168) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 7379562406379015110684) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 8043681241621995257920) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 828750301761896460) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 954863185621057590) (lf 3422740499) (lf 3422740499)) (node (lf 106115691372703) (lf 136350985551916) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 981894677446475848) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023))) (node (node (lf 14832378013) (lf 7517061131) (lf 14832378013) (lf 14832378013)) (node (lf 954873085387358340) (lf 15033204832) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1585320401457348688) (lf 981902373222563926) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309885) (lf 93469494558756) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335435) (lf 3375481) (lf 8560172060188781084734) (lf 1335435)) (node (lf 1400875) (lf 119853881704472) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1116987273641852972) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 85769423388683) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 7822338307344378200092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 954868681635692608) (lf 5704933395) (lf 5704933395)) (node (lf 974903) (lf 108861046964236) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 105560230330379) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 117660629778496) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321741) (lf 8265105227498765598796) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 12349292570) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 12214255640) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 7896026213243641315372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214430625952) (lf 1117010363385987158) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 122058944790596) (lf 13221568645)) (node (lf 26941055082509) (lf 136347495825432) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 954863183272247350) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7305793433487435923464) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433739) (lf 14227767303) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 9150548916650155622428) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531287651155091538) (lf 8486511185782886891584) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141303956299961) (lf 8191075027137100775446) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143619768329) (lf 116557293060180) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 13422690376) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 1117004865827799116) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 7674638256163890004000) (lf 3473693) (lf 3473693))) (node (node (lf 87045020344130017658339344) (lf 963864884028997656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874249) (lf 9150449846254446313516) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 1117012562409291866) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 891813892698193962) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 196619) (lf 122059750096976) (lf 1122313)) (node (lf 1062946280693907596) (lf 7084324429206577840156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 9150566945342316298294) (lf 14966972619) (lf 14966972619)) (node (lf 62129722695761) (lf 5682272791614206427148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957257) (lf 1106032) (lf 5435957257) (lf 5435957257)) (node (lf 1556650) (lf 1035913683719208988) (lf 1556650) (lf 1556650)) (node (lf 122609976533143) (lf 7896161336625625464904) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181802716) (lf 882806692101259286) (lf 17181802716) (lf 17181802716))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 14227947604) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195679) (lf 981901274516242516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8191237162221244547104) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 1035933474257109016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 9150503889449974857772) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 126451354255462) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 8781560002974881234992) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 936857586492899398) (lf 548899)) (node (lf 10846928735012479320070) (lf 116554944118808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162629) (lf 1008900881242652716) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 84671522357256) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 774704906874748956) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8043645193033766928412) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 7822338327135587500096) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 100064887128118) (lf 1728659) (lf 1728659)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 1117002666804543560) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 8560226081394077073430) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 136354475212896) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585320401323032608) (lf 9150566962934502342742) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440961) (lf 104464611000356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3473785) (lf 114361960628286) (lf 1597603)) (node (lf 96218878664867) (lf 1035951066443415576) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742765) (lf 93467615510536) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 11543863340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1507492) (lf 918820093004709916) (lf 1507492) (lf 1507492)) (node (lf 14430150867) (lf 963875880085143616) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 8781559983183671934988) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 1116998269764829248) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288670369) (lf 126456722931776) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241755165) (lf 8265123241897275113548) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 127553684439066) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 14227767320) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 819749697698054188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181492323) (lf 1008926170412744794) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 104464745218086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 3473791) (lf 111063962566726) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 109961632350236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 8781532959386884407304) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 981870488190664732) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 1035933474257403968) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315186360) (lf 91269531746326) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 153933775577096) (lf 116555346771979) (lf 153933775577096) (lf 153933775577096)) (node (lf 15235326147) (lf 119860458373196) (lf 15235326147) (lf 15235326147)) (node (lf 6510338135) (lf 1117004865827848268) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 8781442900588476366880) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972785569808) (lf 94565113888792) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 128107132035271) (lf 8265042159511796252716) (lf 128107132035271) (lf 128107132035271)) (node (lf 65427854647335) (lf 1117015860944076896) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424599) (lf 108863060230186) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 100064618266648) (lf 8781695128555888640080) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 7895981168451274506268) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150593966940080570422) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992432) (lf 7453160222693544607756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731940489) (lf 16644104312) (lf 9731940489) (lf 9731940489)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 1108003719927611542) (lf 8486457146985404858440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014640652350) (lf 1044936278686892054) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 51129505521677) (lf 119853479051275) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042021381) (lf 123159664394326) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099679) (lf 1008922872280514644) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 108862389141536) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 918844280247222296) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 954857685714108460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 10738376736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 127555160834096) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 13557497930) (lf 1204357)) (node (lf 127005338427555) (lf 1117009263874179096) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 9150593961442522431532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 7305631303900850290696) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 918820090991050763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 864776897476165660) (lf 62126769446957) (lf 62126769446957)) (node (lf 8265082710607389065360) (lf 918839884214009920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 8560054939110678544396) (lf 958549) (lf 958549))) (node (node (lf 1286291) (lf 918839882200645643) (lf 1286291) (lf 1286291)) (node (lf 35738221944865) (lf 12214632502) (lf 35738221944865) (lf 35738221944865)) (node (lf 990912328639266970) (lf 1117002666804641864) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 130851950936086) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 954848888546885656) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 16643981412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490593) (lf 1008923971792142422) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 114360215797796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 108864805060676) (lf 2483101701)) (node (lf 783720904639398026) (lf 126450683117592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 882806691161735176) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 12885426183) (lf 385055) (lf 385055)) (node (lf 11437260579116744491030) (lf 954848890023739420) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698602707) (lf 9150548936441364922432) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 1008918473160097803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194036617376) (lf 112163608428616) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853197) (lf 9150566957436944203852) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 8191093047033168429088) (lf 3490073) (lf 3490073))) (node (node (lf 53328528793625) (lf 819224) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 7822284272944942678060) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 119853881786458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 114360350015526) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 105562176487435) (lf 8781587036667273412678) (lf 73735)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8486466144289054965814) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 8781541966586139164680) (lf 16040902830) (lf 16040902830))) (node (node (lf 7600842271574581133446) (lf 1106020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107986675685179542) (lf 1008892085552283676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232641372183) (lf 1035933474525855808) (lf 52232641372183) (lf 52232641372183)) (node (lf 958525) (lf 7010555464011580047382) (lf 958525) (lf 958525))) (node (node (lf 10671595675) (lf 981902375571374166) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 13691076684) (lf 14161633475) (lf 14161633475)) (node (lf 6376087639) (lf 963886875201421396) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 936849888300892192) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 900819985864507416) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595131529) (lf 9150485875051465343020) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608643239) (lf 123152819372128) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 8781695107665167712298) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960357789828) (lf 116557292929048) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1116992771199893558) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 8559964867118130970636) (lf 958563) (lf 958563))) (node (node (lf 10805715081) (lf 963864887317676076) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 52233044189259) (lf 8265105225299742343240) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 7305793441184017317910) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 123152416636939) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289283) (lf 14362214486) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 116555749556308) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8560226086891635212320) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 109958276907032) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 8043744281021662281772) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870067985174806694) (lf 13288513606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 8781695110963702595632) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 15570763880) (lf 1204359)) (node (lf 1035923583015338118) (lf 1117010363385823256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 1116987273641754668) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164705535475786) (lf 8560009900915381501960) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 7822320292945868685340) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 8043735284817523802176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 1044936278015803404) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474309) (lf 981890277923356679) (lf 14295474309) (lf 14295474309)) (node (lf 1441187619047604256) (lf 136351656640566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869909) (lf 954875278302806092) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 93468823470106) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 85769020735512) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 917610) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714698912) (lf 1117010363385938006) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 8560199085085080240196) (lf 4630814725)) (node (lf 26941055131661) (lf 126450951569432) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 918834387058524214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906472108) (lf 999900281473581064) (lf 15906472108) (lf 15906472108))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 8265105201110486532124) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 981890278997311552) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 6493974572352735019030) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963857191810515078) (lf 112159515033676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1153027619828400288) (lf 123158724870216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304989) (lf 9150593979034708475980) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 91270202834976) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 16643981336) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 864785693166534700) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076771388835266596) (lf 1035947768579670106) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 127554489745446) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 8781695123058330501190) (lf 1122439)) (node (lf 130304007577765) (lf 10469851164) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 8265123229802647207990) (lf 14027448519) (lf 14027448519)) (node (lf 131407076245678) (lf 122054918258696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 85769021325340) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248573974) (lf 1116998268758130752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711431637323710524) (lf 96767089967126) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698127515) (lf 117656804786262) (lf 14698127515) (lf 14698127515)) (node (lf 55530236715075) (lf 119860995244116) (lf 55530236715075) (lf 55530236715075)) (node (lf 6376054815) (lf 9150548947436481200212) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1071957877122252832) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649808) (lf 900825483422728216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8560226109437932765320) (lf 8265060173910305767468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608413863) (lf 1117019159478976612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178845) (lf 107763951239216) (lf 3178845) (lf 3178845)))) (node (node (node (lf 106507) (lf 123151744958475) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 1116992771199942710) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 7453178237092054122508) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 94564711235595) (lf 14027071633) (lf 14027071633)) (node (lf 12953575607) (lf 11543543852) (lf 12953575607) (lf 12953575607)) (node (lf 12765570287955625000986) (lf 963880278936961096) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 8560172038198548529174) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 7517011979) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 126458467762266) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690051153) (lf 116555749605460) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359031) (lf 130852622024736) (lf 3359031) (lf 3359031))) (node (node (lf 1017906985415508131) (lf 981896874993221656) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981896882577490058) (lf 963864885774172204) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 57731273498697) (lf 76974940848136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 1044939579503476798) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 999906881764573252) (lf 548869)) (node (lf 11611185285) (lf 112157702848536) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 981879283881033772) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227529) (lf 8781325793804024987656) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1269899) (lf 136348502523928) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 7527136358968959959068) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 900825485704495168) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 87970325725196) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5570224147) (lf 963870384875814966) (lf 5570224147) (lf 5570224147)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 9150566955237920948296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795))) (node (node (lf 14832345229) (lf 136348502524016) (lf 14832345229) (lf 14832345229)) (node (lf 954875284410613892) (lf 126458870415456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457348640) (lf 8486484176279750525014) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7674737351848366751806) (lf 1597579)) (node (lf 58827026571307) (lf 119854284357656) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 828753600028393480) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552835717) (lf 1116978478823964700) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995960976) (lf 8043699236229295472668) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 9150539929242110165056) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8560181039900245147660) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238247673875) (lf 105562445267008) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115691323553) (lf 119859653066816) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321693) (lf 963882477154910284) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 1044936278955327514) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 12885426200) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 8043600165833586163756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 1117010363386036310) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 1044936279760633894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155205) (lf 3383707) (lf 127556503011396) (lf 1155205)) (node (lf 33538124849165) (lf 94568469331996) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465227) (lf 8486457137089800208438) (lf 5436465227) (lf 5436465227)) (node (lf 7584211023) (lf 7674728314962298044424) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 135802102669463) (lf 8265123215508996046876) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531287650685304900) (lf 1008911876761583680) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905775456441) (lf 8560009908611962896406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 153933775577110) (lf 116554944118795) (lf 153933775577110) (lf 153933775577110)) (node (lf 13356277955) (lf 136352864600136) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 1035940071595622476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 96767761055776) (lf 3490077) (lf 3490077))) (node (node (lf 87046200935750735069642768) (lf 981879282806915096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455614661) (lf 7822320301741961707564) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273252903) (lf 1035951066443448416) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 1044936280029069354) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852209157) (lf 1138712) (lf 127557308317776) (lf 40133852209157)) (node (lf 1062944631225090188) (lf 7379472334386467536924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 1008906378800791606) (lf 16040714443) (lf 16040714443)) (node (lf 62129722695729) (lf 5903633720499123699724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604689) (lf 917515) (lf 3288604689) (lf 3288604689)) (node (lf 1556634) (lf 85769424027676) (lf 1556634) (lf 1556634)) (node (lf 1108007568553951430) (lf 8043735289215570313288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986733119) (lf 936849887629803542) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236557) (lf 1008926172627337306) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 14227996756) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162959) (lf 9150566961834990714964) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244331) (lf 8560172043696106668064) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453062800) (lf 105560230330392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829174317131) (lf 7896161321232462676012) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143297191) (lf 1117019159479009382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 114361021104176) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 13289062470) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1035944469373550616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 8486511174787770613804) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093896) (lf 8781343808202534502408) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 8043699256020504772672) (lf 123709085556881) (lf 123709085556881)) (node (lf 16510632146) (lf 8560027917512914272268) (lf 16510632146) (lf 16510632146))) (node (node (lf 10403111059) (lf 100064618741814) (lf 10403111059) (lf 10403111059)) (node (lf 35738356260913) (lf 117659958689846) (lf 35738356260913) (lf 35738356260913)) (node (lf 999920078253867210) (lf 1035937872975020104) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 8781587010278994346006) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 864776894657298456) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 15435874404) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025212113) (lf 1008923970986836054) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473729) (lf 107763145932836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 123152416636952) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 8043681236124437119030) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 828759097586614280) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046280383705464964) (lf 12214919222) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 918820093407363100) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 8486466149786613104704) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 114358605185036) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 109958276907019) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 141300197695665) (lf 12885770304) (lf 141300197695665) (lf 141300197695665)) (node (lf 105180088500219139439820828) (lf 981896875664425036) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3227927) (lf 130852219371546) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 14362001432) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 9150404810258172526636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1008926170815397978) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 107763280150566) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 3506559) (lf 8781560015069509140550) (lf 1613957)) (node (lf 97318390292645) (lf 112160655638556) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8043744286519220420662) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 7674737322161552801800) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 855785096552431766) (lf 9150566931048665137180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804037) (lf 105560230625344) (lf 14832804037) (lf 14832804037)) (node (lf 140754200477880) (lf 8560036930209727168534) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 116557561544788) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 123158993305676) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 1117004865827897420) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 855785095008075808) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 94565516541976) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147913) (lf 900814490185564204) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118798918) (lf 1035951066711900256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 111062083518506) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 105562176487448) (lf 127558247841886) (lf 79174032212100)) (node (lf 4228259887) (lf 8043555121041219354652) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1035927976699265078) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7674521151578461880332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 16643981323) (lf 10805715085) (lf 10805715085)) (node (lf 4362575901) (lf 105564659515436) (lf 4362575901) (lf 4362575901)) (node (lf 1108007568553853078) (lf 954873079279550536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 210014640521278) (lf 1071957876451164182) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10478020867438799962124) (lf 119853881704459) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926090784102505085681668) (lf 14362116182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926708973774) (lf 9150593983432754987092) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391789) (lf 8560181050895361425440) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 954873077803057176) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 954857686116761644) (lf 113813212455107) (lf 113813212455107)) (node (lf 8781695141208057757862) (lf 999887086058979360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 130853695766576) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 13960151120) (lf 1335429)) (node (lf 127005875298467) (lf 981902372551442456) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1035922479141126188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080093896) (lf 7674566185375712411656) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 954848888546885643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 864776897878818844) (lf 62126769446929) (lf 62126769446929)) (node (lf 941365585509941392) (lf 918839884616663104) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 96766418878476) (lf 2023543) (lf 2023543))) (node (node (lf 14295474323) (lf 954868679756480523) (lf 14295474323) (lf 14295474323)) (node (lf 1441187619047702576) (lf 126456051843126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999919527894007962) (lf 8043735291414593568844) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 8781695096670051434518) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 963856087935844376) (lf 4228112407) (lf 4228112407)) (node (lf 113812943986883) (lf 15435907174) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709890896033) (lf 9150593984532266614870) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 122056797306916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 1417261) (lf 7114358808) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 918834386253217846) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 954848890426392604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 8265123235300205346880) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7674539171474529533974) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 1008918476045942860) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231119024) (lf 116561655005256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853149) (lf 1008918473428697164) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 8560027928508030550048) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293663) (lf 15435874328) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 7896071249239915102252) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280644) (lf 119854284439642) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211601) (lf 8191291208715307974694) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 117656804573195) (lf 122059079008326) (lf 188423)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 963870382929657910) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 111059801817096) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 819211) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 1008892085954936860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12618104422856248672326) (lf 1035933474928508992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 893021) (lf 7231916392896497319958) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 1008923973335646294) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 13691125836) (lf 15235375299) (lf 15235375299)) (node (lf 6376087631) (lf 8486466160781729382484) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 12349341728) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938193) (lf 954863182198259736) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407277777095) (lf 1117015860944175200) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 855785096081817648) (lf 3473755) (lf 3473755)))) (node (node (node (lf 109960827576454) (lf 117656804573208) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 774704904928591900) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1035927976967716918) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 6272586616372495335436) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 963864884028997643) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 117659287601196) (lf 4362592311) (lf 4362592311)) (node (lf 51133398212635) (lf 963880278131654728) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248821441) (lf 7453367393773962166294) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020038606860) (lf 123152819290123) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747322053) (lf 136353804124246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926440472734) (lf 1117009263874310228) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 8781587015776552484896) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 109958679560216) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 8265105209906579554348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 999910175803162698) (lf 1908841) (lf 1908841)) (node (lf 3506533) (lf 891817192172601406) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 15973417070) (lf 1335431)) (node (lf 1035927981061849222) (lf 1008926169741606936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 1035922479409578028) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355938164705535475754) (lf 6272631650169745866760) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112710479126669) (lf 1008892084880637963) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 8265042150715703230492) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1745053) (lf 981890277923356683) (lf 1745053) (lf 1745053)) (node (lf 1441187618913386528) (lf 109964048269376) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 954875278705459276) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 828759098794573850) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 85769423388696) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 16643981418) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 1035945569153761366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 114362363281476) (lf 9463472261)) (node (lf 33538124898341) (lf 126451354222616) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 9150503894947532996662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1044936277747367944) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 13422911560) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 963856088875843612) (lf 105015777091735) (lf 105015777091735)) (node (lf 8043744303020015894674) (lf 981890279399964736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583272) (lf 828750302432985110) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963870385950048390) (lf 112159246647372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 13422592072) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1035940071327170636) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 8560036935707285307424) (lf 3375389) (lf 3375389))) (node (node (lf 53328528744465) (lf 864785690750451736) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874309) (lf 8486367059599694495788) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304034852) (lf 9150621008329054142554) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391829) (lf 8781695105466144456742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 85770966892568) (lf 122059347443786) (lf 1237127)) (node (lf 130304007577741) (lf 10469900316) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 981884781036519478) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 127552476479496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 1106026) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 85769423978524) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 7822338331533634011208) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105581) (lf 8560081966206000955414) (lf 2105581) (lf 2105581))) (node (node (lf 14698143899) (lf 117655261069323) (lf 14698143899) (lf 14698143899)) (node (lf 46734412128323) (lf 123159530176596) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 8265123246295321624660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 104464342564896) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821505680) (lf 963875879145439256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044945627757707400) (lf 918828888695078956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407143526599) (lf 7517061220) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 108863462883376) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 9060515864) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1116992771199991862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 84671790792716) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 126455380754476) (lf 12953575599) (lf 12953575599)) (node (lf 12765570287955624935450) (lf 9150548940839411433544) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3318163) (lf 8781532967083465801750) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 136348502524004) (lf 10537361549) (lf 10537361549)) (node (lf 954875284611965122) (lf 14630600794) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 53332690051105) (lf 1117009263874359380) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 8560289137286418513952) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 1008918473160097816) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 9150548925446248644652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642343) (lf 6272568599774962565128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457383) (lf 1071961177267748926) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p37227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200e401883b23e7212437551f188be15e28f7c2b3001547b606082a6a3d700cc04a51e98f6a12028f3c701012147962338658a3c70a1c32c472b8e5602da8f0c0bd019e0a8a8efc721016d45e68b4820e903f20ec40f86868e630154398477981a2033c32c475f8e221de2398c03500d104be0a280e104da002e02a812f0fc21d7c106800b000a45e2097c0550e2a1cc409751dd817a033c153517d801e02dc8be86fc8ed71f843b5479990461e628edc10922d91e963c387a48e031c0405b47238e4602da8ecd1cd063d07168c681c4a3af015406c809100d64756388871aa3a7146c253854709f94576030915ca3a336cc1f48d3e8453020411451c58d22471207ac05d008203d28dfc05d237d473e07d82a68f771eec3c3871e80930214078825b00914736414878ca39709f410d46bf8d7e472636e8827107620e28cac0bd01924652360c6910946147436047078e0e1f128aec27d22b9471e24e8586a38b1a6435f51c390921f4e41d87d2905320ac41447298e5202da8e0c7cf0fd6213a3dfc83b0f7d46fe07b9194a37b076419d51bb8d46153437751b98bf642928dbc33d22c303bc8b051b588c219628d9c46101a946c62368574a35f0a3432c516d80be06ac8b6476390661d8a3aec8230eb946363a7871190461c42037c0ed00dd1dd666a864523191c6641a871885371dd414d51ad908a1bba853c691229e211636e90a7108946ae84687ee8093012405551a98eb6461e41a87648eb3076419e47018e4220cc38b46ff8f4a02dc380872a8df71d643af86fb0dfe1c343d19186a34f1c9405b5187a30e01b28d2c0b7072a1c948d1c8230f4146863af87e10f45467e0c181dca33b28fc3258a40825f01a4001812ea337010c862519981220a6438c9197906a1dda8cac04100dd464e045919188b603528c7d189016d1cbe411872ea31b33643258cd6a317190c4dd51898e5e208c392477b8dfe1dea8c3c00707294586042818322c11cb6419872ca2c7015c01a80e1028a01a405b91630e191cf6406873ca30b192c57f5183878e0e0a8bad1750eb146060c9812ea2ff20cc3ac4739906a1ce23cec8330f3945f641a8722838f1d2c0e3517b821204ea8bcc12f00d245de396917590661c3286fc08b21bd45ce37f875ea2e321248b7c83b100545b615f813aa2d703c415151698ebe02dc37f8728a2cf07bc106516585321dd605b877522c720cc3905161808e02aa8afc061051245760f8821a80eb017403a515b80c20a240f8821c902f19b4382c705102d456634c86ed211e1af2038c04500e103d607a806ea1271a64849515786ee1e0629f84d08e131c243c041f983f21a3a88cc5432231455630686ca8d8313143e286c10e0f1c1c41751538a4e06ec2c35151813e110a385c8250e1621148a7c6990ddd44be36e8589225e20e28a6c6b122970b6c36751498d621bd416e86cea28f1a8437751458fd21c1c8a1c7910631450636d8318a27f438c017513d8f1244ee3858845226d44e60f98049041144de35286ee8efb211c3be5135835e0c2a899c58522631efc897c83b0fc944b6069830aa2571a4436051298a6a1b92893c12d05711f0641587c08fa31f44423873e8e6b1c1c39a5125809a0822891c7bd2243211c3e847038e061dfc15c47c9908e1f2288fc68f223b00a401585b2a237150c04f81d7031144660ea809f0311445e3559115825a1362889c2830469444637986caa21f1bac3358845108e2042886c6bd2217161424ec82910561f9a249c4930182127215bc6a505ee0ada884c6950942130a883c01500560e02882cea1048a3f72881c1f305d5440617382eb011207cc1428234a1ff017407b806ea1fb1b8429c81e103be068419b50fb8116118c1a783fea1f3174c34750f79cb20ee472850f58de61b4a879c0bd018215d2878c0c101a2077a877c06307521acc1d350ed875243ae2e985db0d1d43a606380cd005d439e31786930b7e439636e87f3105620f2871c1f50d1d13a635984e900c6118c1d450e180c6118c1d350df88ca0ffa86ec0630d961ab435783aea1b711b406a50d9821a12fa86bc53b087d4356344868d09d5434e37a86d2a1a31ab436850cf8a921622866c0f52197017403750c98212048a863c53b0885079e05d80c903c507860f380bd03c1431602e83d700e5430e31d86e4a183164c22f849aa17f0a9c06781e2a17b186430986ad0d1d42ee07d832d054d13be277868b09d142e62cc85970dc942de2c8858f0dc942d622f849b017a15d2859c4eb09d21acc2b950b181160d24858457388ba018c1e38347075115be2b980d10add0f4e22f857480e3017407c83d300e142c620d845b07ed42be36e8317107220ec3c550ad8c7642ae2a186e4a15313ec36e87d1214f211c41b50a58d221afc2dc90a3904e1fc641d87f084930924850c6dd0ee2206441f509f8c76427629d86e4a137147c1f48500a133146c27e50978912124406a50958d221a642f885f50bee18fc849c6bf21231bb4847c825211b211c422508b8d221a7436050898226058a145c68d0d1617c42f5828b0435421e348869f0d81421665282ed17e1420e17782f11785420654b82ed14f141fe25884b3005d41f631982950ce1088e0fb8283044541ee28d8547094e13ea83cc6310a4a104a83bc2950c66092235ec6910d7941d623b847b1a79) (ReplayFast.packedGroup 6 0x4ba62a484fea5cf20bc89552e58faa4b8e3e084c4a5c31a6489552df8fca1f9c3df92dd9052131433e912aa5b707042c652d988f210563188414a5af0d6c2db52bf8a4e4afa96ac7f910394b4e2378584a5a312bc28752b38a3a4aca8e6d1cd06314b3e0eb81d101a94b364149086a5970a5412552c98c4a1b92963c1f304694b06041807d25814b160418081256d4b0e4148804a58311e420a52bf80fe01f417781bd02e94af68e992b90fa94aee0d88338a57320a489552b78b56188a95ac6f70dc94ace2518500a5631ec43a252af8106114c3d352ad8a86446406a808503114aae29a8514a553012c05652a787f60ffc1a490c6a54b1c643cf52a3868a0ef48fdc39523f601b2901c1a301fa480a950c0dd081600ec380529fa3f601aa94ec3b71fb94a6e01f80aca533118432b52978ad612d428752958c761102284c50921114a4e06080bf0cb1168e2d186e10b394a460d2813aa51f12d429885610a1d4a361a384e524a14a2e06f803b081e0252944c19f064e0792943c1a103c94a160d785768bcb03fc15145df8bbe1794347528389e615e2940c5b30d1d49fe2a086e4a4fb0d4c1a8868ea4f709fc190926ea4f30ccc372527788ba0ea293ac4ad09a149ce0d0919ea4e30cbc372526f81fe0a9a936c469075d49ae02f81ab01a949a607882a6a4cf00cc03452658b260792396c1ad0275071e39681c6a4c7033c0ee526181f6125a92fc53f0dc9497613f82a6a4b70c0406a520584fe06bc90250db835e436a92cc4ad22ad495e1a08392a4ab458c1c252538066059c0e2523b88da48ea86dc28d21b5494623483a6a18b03e4862524f87aa01d2926c0f92195492e22e83a6a493175c1d7524781de0772421c0ef108549160798187086202b2921c347070149060168382a47f438c104523d8f4e071a8f4c7a723d148ee146865aa4730d1c1d75237868e0ea291ac043219548ce1a08394a45711741d75229835645ea8f5c7930db9477e0d081dca3af18bc3f551a1868e0f241c251998f6a11fa8c0c347070545e636e91778f260c628b1c34d06961a3a87ec06922ee4602876c28d061542fe02090caa10709b4840c0dd0072091441d507981fa125283bc83f02791e863b3875d0f41211e0a291809087126c91584969083011c0c19228907f1adc168483da3420e5241dc07d23311c0603e8700907301648bc483580c643b237dc05b0df520ce0c6916289d313a4275482b80fa475a411c54121f9208607d90be825f0634097481980fa47aa036c05500d901a602a806880d7015403545bb8d2616ea2dec6930b79054603f8150841b0164106409580fa0252115c0810455054e03f8152872b016c1ca409180fa02421f6c08307d90e4e02d839284230164108421380b2084a107c059041d04d602b81348267015c09943eb81060faa049c07d0125025e03e8096901f11e483c44c78d2a131a264c6950991131634a84c489871a54261480da1064202403c2ed20ed16fe34985be8b6f1a4c2db45b98d2616e23fec82b0ff91f3641587cc8eff20ac3bf473390561cca3f9c82b0fe51fae41d88208f5f20ec3d7476f90761dba3a0c83b0e811d5e41187568f4f20cc8ef479590661e9a3c9c7950f251dce3ca87728e931e543a447378f2a1cda3f4c7eb0fd11f663f587d88f9f1fac3e747c58fd61f123d9c7eb0f651d1e3f587469003206440347ff90321ffa3d8c8190f611fd640c87f48f07211c3c147f9908e20023f0c8470ff11e1e3c3880e8f371e1c3cd46fd8fc21bf2179c80d05e51f7e40687de8ea320343a8400f906a003a3aac8350ea91b7642186dc906f210436e482190721b7240ec8370db91f7641f86dc8f0b20f436e468790421a1a3c1c81d0d0d14be3ee852e85e71e0c17946fd8f0a0bca007c6fd001d0716070805503891e8602c87a0a303040c02b9180a39701848e552318d5a4552917c6af0d9d444e0449112a18303f486043f781160fda059c085016502be04280ae8437018410d43f981160fe21fec08b07f9087e030821e843b018410e422180c2088211ac08904690ea603183a88277017c09d414180be05020a1c05f028501de02e8076815b021405640ab810a02aa058c085016104fe02f813e827b017c09e407380ba01ca844c0872111058e04381628757018c1d543ad80c60eb21d3c063074d43861a790e0a33703e48cd422380c2088a0e2c1c500d148b60cf917b80be45ea3b8c8190ee148ae21990b8a45303bc04280ad0156077c91181dca13b1bdc84e522780be067c09d52258c76098a8cbc6af0d951d968cb8764a4471bdc84f5221817e196a90fc63b08710ebe03183aea43b068c2bc521b8aea15dc90cc4b50a29485e07e8496a42b15345fa521380fa03741228039012148460158386a41f021c0d49204a41b07c4104520b874213b232ec2870cb9482602e804300e51c9e23485f4816f1c9c05b406f807e017403752078086433287fc04321fd481607f920388be0352900c4d51a451c06380809480f3011403c51ff8cc612028fec3e9167547ee3ce870ca313206c8b3c7950f260c7a3d4cdad0a9a36223d0c27322cd1c9641a87a88e43022413d80d487f7022c1fd4131816e46240984007816e1c84392883310461c343d0806b000e0e4a1ffc08b07fd47e65cc864b173947de5cb8643173147d606080d30545)) (q (ReplayFast.packedGroup 6 0x1322a41d48328ce0ec430c548586460792a41c3b90776017472f51fb8a661b92094c7bf0fca00362918586800b003400291fa824f04a4093917ca7ff1ac416e93fe90f751fc43d548180c6017472e83bb20ad51fe031805f07763c0c0a28f6c90f721eca3ec47b110951ee35882db28a951ae3579474a1db0324031805f1e16414415985cb205a43b48345467a8ce51aaa3cc2f505ad51de7648e21028a3ccaa3ac06300be51ce25684eca8d751ac16f805f1e2251b406480bb03ca3de40a28862a8e349bc7f5546f8d1a455aa36c05d1cb951a602f806328d151aea33901aa8d313bc4655467819a0324031805f0aee15d435784b509d951960a28f58a8c74d143f1546185ee44dca2fc31728bb1e4c4285453a8a6445aa2dc42b0dc9516606580bb054d515e43188cb025a22baa2ac06100be0b52a29c7c90fc5514606680bb0935513e00b821a907309b441c46fb8df6083aa26c68d03f9512e13b820ea86f1504268403f807e50da3d5c44708061e661f5836f0f321eaaa24d0e90751511e23583a8a88b034406081e4a887094c15152218182488209ac0ab215602ba081c193020604d2a20c05703321ca2a1fc32305c950f625b943b86ae1a3a109c273042550e602783e107054a5e29a83f1252d50de0768072a86b47348e254338f821e32a18c59b0576425aa17c7dd10021872a16c8010fad50ae09e82d6a853209c3f885b68fa31f440ba5427895a509635b868ea83b18d4a0e522b87be48ac1f15423808201d2a10c367283f16ac2db45a18a7a1682a0ec3650c1216daa0dc1a126cd505e3138549282e1a0433e941990061872a0bc5490c4e4d34a0554158d021312a09c62f0a46181ca08c36726154cde2919336a81f1b8c0c48047015d503635b84e6a63718bc32185ab26361872a05c51b0a9213eaa04c6410b5a1872a03c63b01520992908c0152421501617b937ca8070cdc147866c902b1fcc40a54018d5a4ffe37a86cca7fb3f1c74e823d1fb54fee3e484d8a7f304b420553f78a564cfa735c08b010e14dc289440b881639bc2018e6a8817101c2058ef8a4a7062c92953f5825a3baa97fc35b25fd4fce9b48586a7e3122c2d253efa11a1bb2343c68727db1f1426153eb8a524f8a9f4c543087d4f9e3f593e5904e47129efc085010e4f7a905c6b324154f8e95c8784a433031c061808b010e48642bb8512a7c316ac2dc53df8a7a07640c452dd8a464b729eec78527b720a497052dd8d2220dc3c287c525b94f661f4861ca7af0fa427d53d5894613129e8c08b010e14cc9e851278d56449a9e9c3e90c454f462578514a79f1b8c0c453cd8efe049415c53cb8fba1c143354817902e1f729e4c7dd0fea16da9e3c8010c3d4f1613293c3818a02e415352a3889e4a8a9e0d2d50c3d4efe42286eca77b1f74382866e8e131a7c38447038e06212a9ddc25d05451c2615c912b0e1220c29dcc49b087d4ede2a484fca433022c0439218a76b1c1c26253b38046030c09d52e3a5c61e1298ad31509851afe34886bea7630a0c0fb821ca75f0f0c2da8b3e84fb09f49d053ad96c22d241b28b36a75718b432587eb10924e529d4c1fb0d1d4e9e34781fb05d54e963e987e50b0d4e8e040826b0e514e860f8821ca73f15dc05e8498a73b03fc24c539b8a6a4caa9ccc2750336469a6fdc0dd01ce37ea9cbc1eb04014e5635086eca72714ec21286e4a723068c06a538fa00a0f0480b538d84f60a8a9c5c45d092d4e26015935b20fe048a9c3c62f26814e168398fbd0b9641629c1c4a309f94e0630285bf26ff428c35e537d85da0c62271c4b709c60d4c347537b873200ba15dc05f05754de625a92ea8b7b16ac2de537780a249529bad36701aa021c17551c9a10e0bb48e4537385da0a5485753718cda4dbe382882ca6db1f044025323a64606840ee817b05d54a7e94f8392a387470c27e42bb80c613ba15ac2b50cfe0aea0a8c193020605429b5c27f061547568ea8090a6d31fa441b536781120a1406a53658512086a9b1c347009610dc1c3413180ae04c29b0c23d03de08a29afc051005d4d760f6824104514d6e2d793598d6a1a3a3b2c26b05321d9411445c388ae170c1ca535781a6030410e801700e54d560d2810f02854c7623483aca31f118c98e4133831a463c09953538c3e4d4617a934f844a0b929a6c7d9109e1f5c40086430c3a0aa633d86ea85430aa405f82a0a6970bf417253498aae19343755343a6860cf29a3c6db267e15343de9345a11a1baa95dc2f525754d0e90285a4a68316a42dc533f8942131299ec5d10fc21fba99bc4a1266d4cee2c393398fd2213a99bd1bb266b13143e0884aa6671bd437253318a724ad2997c53909a14cb634c86c0a65712d428853298c861bb2993c2f523754c962579156a6470684990c28506154c7e25784d0a63b0d3c1d4531b8b6e4c663f9880487134c54264437f86fe00641c4531781e602ba98ac7c5106d4c4e37986e4a6231524987c51b0b0d4b1631492c4a61b0574175530b8f7e1fc42db93098d02130a281c5550a0518863138620a60f1adc27853058d6e0b4a981c6f70b354c0617b82b8a5ff1f0426152fd8fba2004311476d8ff21db297dc545229d4be62a285108c43190c31052f78dee076419c52f585ea0b9a979c53725d54bc63a38836a5df1fe43d652ed8fca1612975c15d0a21) (q (ReplayFast.packedGroup 6 0x4a54752904d08a208d4950823d1f99002e136892d01c602540cc89570e52151400591ef055e0ec403190291bea167c372832310de033405d84970c76216c4424df58196032437b830a82631154029819909aa215c001c0e304da1e9c098870d000601a24abc063012a151415d805f201e2174774492d812a018c02e8e5100be381448cc4d510f71514a34486988de24a4155842f04d223d437285f70d921bdc4b0891920fa4dbc8e2485d89aa232a3c1c27722fd041604a805d020a38ec32383b1019a02ec031849b201e191c2a282bb0762017c1db8ee9200a135449490b928fa21da323c0631c4a403c1dd9016820b0254082832f28b1163e81a83c320b104ce1db83bd208d04162a283b1020a167ca2c83b128a20c842c781330b33151415d805f00ba386472c8e050b0213544ab413388aa151415d806100be014c1dd8f711f6a3c2c81680e1028a135442b81328b1f0ec4a28806308e221ec828447180c6522a095c3bb077a419a082c6e5019a032c06480bb065a07942cd92610c760a9204ac3b101961e0c04a8471020a0eec1db858f0256166480b90bb0b4916661d883bb076e163c23880cd019602ec43484968b1f5274822858f207d04ae04a81050f0611c409583b70762033406580bb00c2017c029801f0dca24a48228efb1f5e4a742c9948d01c609b47b1849720760634200863b0866113c11a8ea110ba3f2a095c3bd076e0eec1d8806100be014c010801120ce3ed481f90171e163f9c37282ab01c64d147ca838328d600d4200863b086e3abc122812b071d04163c1809508e20414723806312f60ec4065805f00a60084008900f1e0641441e080e5206a527415585a51f2200d49a286e521760e0ca358fdf08024e4c31d843704da4134752844722d1041604a805f00c63c0c3c185990b263db40a280e1201e041449687310c8d24b602f80631e06164c7b6818d028a03840308fb101960324389875103960c349378fdf025e0c4c157830b205124a606680bb293521a686182a290bb00cca4c485b852a21a242ac8e5052a22da2ccc06320ad11c637b84710b32018ca2c8fde8b331bdc06583bb0b321644a2c8fe68b3351c483244718762033405d806100be014c071847107760edc42a885b203641148328f110556166424b8f971ef210042178035031a0e3c758485b8dee032c064805f0b2a16447b88f0b025e0abc159830b205921567dd85911f6911c6031900f1c8e11c4031864785563e42238c6470de61bdc03184711c3e07ac13680e3025e2154419885d10b6182c8e2908f226d191e031805f1e0511c637986f708e2409c6fa8929125a182c323502780c6387e82b85951ed937d637b80cb0192018c02f83131bea0c2c157812f1e0537d681385912055191e494892d238a1a6432390ec88e31bcc37b8063078a520422684711bea165449489871eda0c4c84940958f06018c02e8e1f012a39428b4c24502561c0204ace2500c6017487b946d0762032c030805f00a600840088e051c52396472f83b308923924a4e82ab1c4207ac8b485a5268a1b9485d838328d638c420084370c7603ac1368dfd0072091404a812b90d204ac47a516980c2017471481eb00be381406580c900a61bdc379859528b23864718818d01d209b442a8e4306160abc106875d234e217442d866322b12156136818d00a60acc189820d10aa45a2a4fc70b238952760108011099e14ec1c04e2580ba38ea70fc05d1c760ec406680bb1c3e125a3bbc7550eed387e3c1946d293a387a1c7c26d03d6091404ac701012a0e3c38d875d041d387e15584010b2616442c783b1019602ec031805f00ba014c00f8e511c0a38647108e49031a00f4372948d0c7610cc72b82a3046a37f42278e311c4a036c70f87009c4b018402e826d04d63892a4ec42d0f0642dca364e1f847a091470f546ba8ea51ac3074e2b848238aaa4dc42d092d526611e8700a92f057417354958a3a4f52a46c0cd0176107c24b5345804200441c250fd8d7a43b69a28824a107032405d806303be07940b28183061a420c7524e4780c601847d8497ba0a20f1482c4783820a2342394c3b128a104162bd81048be70ed472345cd8b5618a42dc41058be60ec406680bb09360412083c53f020d049e346868909d9041e00e80112156048a082c97b00ba3962007c26d00a61c8c3948839001e45cc2e685c9020a041c1068783024e209435e88869deb051487e45f38be617dc77a897b076252348e2882f0fd2162c2c28527055643b2a49c5a90b6d45fe0418832a1db038406680cb0176018402f849b1e163ed47ca8145031a00d40f58069038a1c34186917f21da0a9c7f350ed80c23ed402f8f0b04da04bc10782af21d95236a3388eca90701847da826d00be3c2c06480bb028a3dc40ef81e502ca060c18690811d5d51d635994748be725ec1d880cd0176018c2f9849b20a117ce1de897b0762033405d849b20cd17be2f986890bdd3bd64bd83b1019a02ec77a547f9dca05147a8547d9dd205147ab4ef58936405a4bdc063290625ec807467f8d0a19fc26b497ba91a0f041e2847b28fa25eca3f49839dea05147b0497ba8ce032405d81df03ca061419886e50c4a260c4c3897b0b5650a48e254918d321baa099c2b304ea04caa47c50b0ae9523603194832917017472854898c7602a422154878a46) (ReplayFast.packedGroup 6 0x12762c3849d0d7953ee2a68d84a9f306e48e654f78c0a181c68954f5900a1fcca0f51cd85ee4732a6cc62f29b14bf631392fca9e7123406a54f18d1a17aaa77c4b7005d47668ec912aa56f18a495b54ed8d4a0bdc37654eb8cf61af2a74c1550311539e1ab83fea9cb1efc26254e38d66139aa70c7c50fed4a7e94f86750cee188ca168500a53f207497e9121253d52062ff94cf2902212aa6fc2d329bb06940878162a9b703f424d54d98c0a4f9a9b6d36d0989535e0a782e6a9ab16a42fc862f2791534e8b794d1902619aaa67c6a10c8a1baaa66c05b0e01531ea638d7ca9971abc27354c98d5a17aaa63c6451af1343e321864b1a1d531686583daa987190c3258dd0a983190c3258d7aa97f15242a68d50a97b1abca1e54bb8946502aa5cc4c309ae0ecc2c254b7a1b21a3aa5ac02f12f712e4347412b825625eaa59c4a322464acaa58d08d2375448e89184c29b2315546c85307897204dc98354af81d647a2a56c2790e0152ae9c78e3aa95315549fa54a7819e0792a52c49d23891c2e385912aa947190c3028eaea94346eca4ed3390019526e2fa85ed0c1a0e9aa4cc0cb005d523e245859aa91b190c8ac548b891a52261bc8442a90b188432194839002213437651cda39a421aa40c829238951f63229394a8e306f441c546d8b565162a35d3190b7151a63138de2a5ab188431392d4a8b31a648525451904e1af2a25c1bb13c55106349939ea853181c9d15421837a05caa0bc0eb05354e7e31485ab25f920ee6f5862f1bc1037606e883a838f03840e34df58bf237d2437c5fb10dd025635080948f570d0c3d5539980b24e629a3c6a3268d4a2622f939ea1fb18a487e50f78d3a43da849c46f2125163e07d9288871b0ef41c641338266163aa04c643282d4e8e3149420a69b189c9a65397806a4e5a9c9c0ff2715140e2538502a5d3146c97452c18c624b02939c0ef24e520ae019882aa19f146c867529d8a6e4a728d3c533234d391e2238e469bf306a46fc476b83521daa9c3c54329114de60cf813c8b7b18a42de53698c4e50226fdc0e31bf54d162fc9386a67b0bdc89b53238a464cfa975c53726f14a4608792909033036440c52e78de648ba284c1a90a1149160239244a54310a412c80afa5364a8405752af87f60fe41aa92eaa543005c00c823501a60fe2002c5cb00094a7e3408500a53b0574289529b817e030411a802d07f1498623c8584a3df020c4ad907b12dd479e147833a8e0f1c1c84551d580fe020c24f84af0a0225922d0c1d90b41469e0ae8fcca33f07c410d50a1a142092a8bfd40d24590026032835b07b9001e257932e8003001c0008009253d45ce0f8821ea2d318bc2db5113a58644aa37dc323264502c607980b0800b001437d421383de084a87ec3690b79350e6a190fd0c6218bc6a050fd9a86377c31a8d4a9a87189c31586291a8543de25084daa067181c81950ed8d6e1ad41d550bb8c5e4e1c2dc85ab1a8d182e30386010c163772849c3bb0929420e5a385ff168104ae09590f6a07703dc153497b9cbe04ae095897aa06f2cfc819c60b172940ae1b483671669211e019884681db03b494d502783e608227e6c4af0a213f2e34791631f2316c40174eaf8d3243f2752c3472495391e1a1840307d538960fb9112908f03648ea8068838f064c0a281c7108d387e0cf80ef233d37e6232948e8cab06ac18546538ca6034c32a4df58b524e1c322933c841b07ac10682030eb71d543ad495d809602aa4abc1df256a0772496c07700ea030400c83a6923318d42db486f8d3616a4a1486bc90d318d4852485d8b96512a32bc0cd0196195a42dc51d10b3128c26148578c5e19aa421c6eb211e44aa41cd3690b1920ce27985708ed7142c0b1475784521dac9d14729863e1634323c7e90f2117ce02f8ee88b3b0bd4a4f4599848a166438d8757272d166612280908b030a54176831e892b12541e083c320a5125681983c5206d11c634e84d70f9e4b9a228c271255d0e3e03180610d6617c21c6c3b90be5041e159812e820b07ac10640958c8a173a033c7072389003e32282f72729002e005801d0022003c00586e30762019c06680bb092a1b840834067801602540318067020a0e348288f6d0b0223421c6c067020a151415d805f0b320eec42e8f0a820b032405d818503bd019e00e8011001f14f429c8122801702542a282bb00c2017c02e81050016191c007847108aa38c472c8e051c5203ac13684d510ae0aaca208e2122e607ac10682af0566390c0338df50b35019e06480bb290a1662007c647001e018c723854500be41447ef8f0301ca112c136819905563e4401a806721063db42c088591065019e06480bb00c6014c2cd859d0dee07740b281831d4a01f412291e6801f191c2a282bb00c2017c22a812b077a0eec7da8f0b1bf23f9c155819909aa038c0988f9510ae019c0f594831072166c1c686c9001d002e08280950762033405d805f00a624b44ab872900160edc1de845110863b7477d80e312520aac85c8ec9092e3b0c01a8401085e06441c78e709087025448c800a88a3151415d80cd0176018402f8ecd1f5e3ef426a84508017018c0308fb100c6017c781810500c6002c7ef4451892e21a44ae400b812a066449687290762033406580bb00c6014c00f826d001605147b690b9125240d4421948d092e)))) (q (q (ReplayFast.packedGroup 6 0x563c9db56798a92148c34c92b90faa212cac893b6acef0f941ad8438aceb4404156567389465392b38c6912add59be8b7908d2c1d205e14a8816acdb128c97293b6acd7155489084fcacd307049f9562383820032ac3d62b005e588c0659586accf32a41768bf487131a541c456658dea598e16f86d2a26744cc42d56618faa1f0442d565f9aca0a545f4565d98923564508965b894e151c88b56598a8a13c2b2bc64329d9595615e82e4a6430bac99082e6aca70a543365167a2ce2142b28cafb052a2ca29a9c813102245bc84686eb0de219ec9a9564f902620448b7908d0c424d44af3564d8c861a9437551f38fd647cab25c46507f159262a292eaac8f190c14a9600ac8b1accb22561583e65852b22c3a10be155ae0e0831e9a2f55ac68b5643852a0c7a885d10b225559062519098ac7f128c84d4d198c8619aa68bcd190a4a146c68b4d199a32147c6af53b789464eda033c067098d58f691690b2ac77148c28e8db0ac730af4add563787e210e2b1ac4650aed4ee6042808b0172031c9dc563389424c52b18cd6523a6356aa59c51d296558be00f81fd04660352b16c51b1acd588eb11961cac57021c01295b6ac53552417e8155027a0b3ab13c5ad0c82187ab12c69127c556c61f495b0ac47032c11a516b84f645aab10c6431d5d587e043808905d15876017961b82b256dab0cc1e50311585e6f5829518455406a808440ac2b09ec11a561386920fe2b08c6432921551e1f494089a83551c6a0560f8b5a192c9a99394abbf577c316862718495836b06862b0c5a2f92b06cc230c723532b05c67d05ea187c84c9569844a55a2b04c2951951581e2a68ca8abe31a2c36555efabda0bd4a2fd45f0dd957a6321960707d257bcaf486a52be232aab03cc9129da30d296ac3e90a3e4b543ee881d044a200484682e505ea579ab02c643104e20948b7908d0c4213d4a4856038aaa5242b00d371238957fe17a95ecabfb19142ff866aabf7085cafcc5f10bda57de23583a6abeb06bc17355f3a9da0bdca2f55b18a36207489087dd10021524974940b029e1a0433e8623235a0894ad855f18aaa1baaaf7cc6b18ba190c31095e70c3a089417a868105d2053c28055e98c42579c11282f52ad257a2af6c6b128570b941738e2502aa0564a1555eb8c861a8c37655e985ee31742818c50abcf190c30e867b0dd9579640395e38ee21e3c18b55e18fd61e2c18f55df9bd618cc61155dd8a46146c6b15555a6960bf4aaa55db8a9a454aaecc3910129575e2938525155957563e687d4aba7574c319862f1831574e6ef86371841574602380aaab9f04ec27855cd8a4a146c69855cb8a4e146c5655327a11a4c9aae4c1bb02e550862939420a9f71524a7d55c78a4a146c69755c58d6a16c434755c3808e03c405555c18aaa15246cb55bfab7e36c42908ad8ab7f146c2938aceab7b15240e095aaab77389417255b986fa110aadbc2eb05ce0a1411a55b588ea1612647c51b0a4a323aad9c51b14a956c617a82e8ab5f15546c755ad829e0baaad5d1c7225556a61a495a7809e0e0aad2cccb0a4e2a62ad1c69127b956861188266ab3f0d6c2de559d8d661a3aab3c6292acd450e3a39142ab370c1c17251cda39a2ac42928ad8a39b14b42938d3ca27b44f418c457f85ee421c8e688250afe44eaacbd5970a4a149c55555998a5a295aacbcd370a5a2b42acac6b51f95564e2a487d510964ba4ac8d14f2b1f053c97a558d85ee42baaa5c64b2a9645c49ca558b8d621a3a552c51f154956262538be6ab0f0c2c1725585a2164712a78d4f109cd4dfe314937f283d55d6aa591712ae9560e31b87eaab030d9cabfd41f27db4fb43fb51518a864542abec21b0be955ee28e85231b5955e61b49314aaef053c11282eaaaeb192c35086eaaae7128c98a557186d24c2aab7c69905da4f8aab6c2ed106d55ae28e85290a4634b2a1ec6b7287955a60a782e8aacf18b45de5565844a4adaa99d5330fed0b769a582fd0d620b74aaa55638a9a1baaab0d2c30c391f863f08824a37316a434d91b8aabf0b9c89582f529622092a5cd45f29d91f3e3f487cf0f8a1a8ca5c555d8a9a46b2a5cc4a10a9a52e2aadc6b505a952862a694a0aab312d4a0653158d2a4c52aabc2f52359444e88992b6aaab38941685553a6a21bb2aa8c2f505c9553e35983a109cd54ae34d952aaa9b18fca76539f86d218ac34a88370f0a4e7c3d987f3082e090487e543b86aa50eaaa3c6292a8d552e2d6864b0c39552617e82e69a83350431b863517c1350660c86391a81551e316862b17bd551624f84c4aa872ae42968d20aa8306f48bc553f85ee310aa9ec2f7063154ee22d859aaa730a3c132553781e602b2a9ac91921464712a99c7c5099154c698593e4aa5f12f40b08510aa5b0234134552b8bf61af2a94c63510dd04a62a681292645549e35985eaaa4b15349f95523869e118c1fc552187b201141f05177a2ee2142a8fc30905c9547617281a702c5546e3a0878aaa3316ac3149517a1ca16e2a17c5ab0c5250baa8ac355022643a41ff55138a7e106c22d84d1096212bc1ff517fa2fe13baa88c45b0935543e35685f4aa1b03041ff550b837a06e451555098d6617d2a83cd8b144e318ca82c54d27e9540e3518555235954061ff845b0885512ea258a90a9ff034418554fd8aaa364a4cec1bd1339) (ReplayFast.packedGroup 6 0xb6c4d18aed0382527499e49d78a361a4c2a182ed0fd620743c591212c8606c40e089d719de4eda4ebc5490a361a4c17687eb10924cf450889d728120b6c30d93bd83fe0ab2723caf90d260bb45ae85230fd61e2cb2181c11361206e1768e4710354db62a4851b0fd6207442491210ff21bc49db861f05ea55a2403caef165e11cc08f8ced164e1524591851b0d26190c40387eb103a2124890967b0de1201e6768473164e15243219353100e459e2d5866d0476090ca3596d8900f190c2398227023e33b459385491646146c35785f70da20b6c58388072c9a053c42487d32c81201e17593a7044a127c3b9d36d2db1186e1f2829505da1a4c36e8773049a023440387dd0fea16f430d835b2d7a4ef2677c14f05d60624112808d2d99160e3f5878b2c8511ceae986270c5a18a460d422799de053c676822729f611cc6688db71b361a8c8e987d9109e4cf437795ff18e511ce1138ced19de053ca7d84730b06146caab8c2b0ce619dc84c87d9109e4cf437586ef0c860bd4af68c708b0753ec6018a211b6a361417682950382190c35191670dd511cea7d8cad08e632e218dc08d06b60f94b5e422799de053c6768227242a0c6c2c18bfd1812273c8e9851b03824e922c1d2152aae1b6c291851b138e2fd460381c10d4616ac32185830dd6212442787f122de1fa430e858b08f619a4a0f85b9007a1eaaaabd21528c62eac4e28bfb0382190caab8849109e1f4c3f493b72132433c5f3849f08f6455c5e45557a67a1bc4aff8ba497571a8c8e987d9109e4cf48dd86eb05ea190caf68baaa8c748544e38bf5180e0704513c6a30c86285ea318586863748545db8bc308e62ee2113c69319de053c6768227144e146c5c0851b05da0a542be95571b12285c321858303821a9462795ed05ea1bc4a2e831aaaaf15f435195568b07190c3758849109a21448b787050f265b6433782250b06554418d5557a5ca047caee52e5852a0bb432193530dd619bc42885831c8f1e4cb21457d852a146c2a6857d1b12190c337881b0f262472513c2ed0fd620744249121185632a499e8a2723a6426462c867d2aae57b2513d669144d32a62a4854d1b1530ae176881d22421fac424878b123a4cf461491d3213219f48d686eb05ea190caf68c5698530a5417687eb10921e2cab58a171856289248ec29505da55acb6d4227844e146c5934227923a581c34982270fd620744249121195211cc84c8cb10cfa30a2654cca9197a30ae3518c298c861baa113c227123b581c6598cbf13d2129c8e987d50fb21f344279117237657fc6154227ac0e089c23992e5023e326a239c6a3094e474c3ea87d90f9a213c8dd86eb05ea190caf68c29222e279a113d607123a32a465e89e1123e1a8c2d586430dd6212442787f122de1fa4b6c861d0b0e161411f8227036a06fc23985bd0e461c947234c538d461a9462952158a924852b6dc5490a9a285ab03c5492c0d3fce32182951fe533beb6d854305ce0bd4adb802d002e4404b7086ad0d624c8405e80d10342047c15683af03121b1436390cb0dca10cc21b96d5025633bab70cced023e5aaab6dd6d10a860b9cadb82eb03f65b6cac593210342062401693a70d5a03441d782f5044a005c88080bd0d5a1a5c2a182ad0d8a1b1c86586e5086610dcb6a812b16865b7e68796dda9065b62b6dcced2b6e00b4014811f097d5b662d5861eadaf478ca4d56d5a32a0f6a676c0af02ba33b4b63c6af096a4e9e9d395b699db0574b6382e705ea0bac71282252b6e005c88084bb095e1a34345849f2daa14dc15682db264210a403a80bd01a257d4855849b074e144c36485f107ca04ac6768cef99d64cdc67b4cedada233b429184c50f86200495b8b4299db33bcaa58cecadab5b2405756d38a6e057497985152bea58d2057c15d05d6440405782ad2bea0b6c990555d9aaa1a8caae56d18c52574ab67d0e5283d5b36176829521415b260ae96c922025b2e16d82acad935b2429b815d05ce56dc1759101264200b4712828503f60ab405e80d12bea068432c86c50d9242fc97585130312526c213922aad9314dc21486e4ad8f057495592f307e257d42bb44298a6e057417393212bea0684289842903115b16291851b1ac95b0e291851b1ac146268c48670ad8304b476f56bf8c0e2cdab5ec46f0875504e23d8607282653429e3c7dd0b564f1ab5dd5d509b15ae665c82ed180553ce24294f2ad6f4accb5ad42d0c394b9625192e5213152ce1f4836910b652cc3e1814f1002559417556b3a2c60e0ab19c3692c655ac66228a0d025a3552b55d5b705d600a4b5556afa2421fbab56d27d075d5aae01684bf27515aa63499518ad4f53842df56a586d255fab51c4eb09da11a42ba567585be59d2a19d43309914a6e0608576815f14dc28992af015e4a6c0689618ad43336423c8c94ad3f4cdc5ff556d8c5a55b2b4ed33719694246848912aa81f14dc0ae8301064a0c8c372940f01824a6c90d929cad371c143c756998d2a148c9f352bd8d3a4af2b4bd39d01fe034c1525695822204faa29d4530b095a4e07e81e52d23034424c5673852a2c8a976d67325d95516aa2868ea77b0a5417693bcad1f0a54593568da5aa5a2e57d82ed16515a261769668ad0f1abcb42c2db0da15a0e23283faacdb053cb365681896e1a3ab3fc45b07f559f63219600acf7)) (q (ReplayFast.packedGroup 6 0x150c05781350ade0b7437a800d05be59d436a82ad029e07fc08f817b067a0ce414782f513b61b6c126851d1aa6310ca548a0a849b30042be824d1b5d276e31489db140a31446ca86a50c861bb442487f127c217dc8694a058d46129c2aa91c30ddd276e6c1857d17c2357a3b7c0292c350c6e3499372849b190c2d58629109221343f8876f22de1c142de824d0c3a0c6c337457d9b0657ac6d74135823e04d4057800d13b628142be49db98022f74a598bea8afb003405781350afa18a43498d1705da20743fc908d2ada1f6461493732bd2315a2bec9db193d04d608f80af001a306450281350afa053c6008beb17522fdc609864329da128c28e85552385281635895ed05b60c24b5582ad02b20134502457d801a02bc60c86d5026a055462782e5044a314c2be8c570a3a54fa62bc2f718b915f62be8d8318ba287c6d7812d052a0a8476a457d8a3a354c2aa857c98a70bb431486930fba2074400908d2db2190c6144c4f8ade0bd4185828d04fe313c629851d1aa635b42aa8ff298a7360c62e8a1f1b5e5a3c09686431dc1313e17686290d2620748469373185331ac6d78d950aaa4cf209ac543015e18a499082e72d560bacadb9101017a03440d082f50d2e1ab41128017005a0ab40c483af0d8e1b1409a8433086e01bcb6a812b2dbd306665b8cab193e332428e86a30aaa190c3758be190922f7e3df933e97b74dcc5c549db996e52cc64840af82ba5b1c0ae9675015d206e3f993448afb18a46b68643044d02be08f815d2da656dc00b82eb1c4a440405784bb0d1a1a2c00696c9070a0ab416d93210852034485591e32dae1b24a6190731f3616d4824400d801a275c2be881a8b0715148d6457d801a0b7437a82df2cea58ac36a82ad02ba05540bf817b03fe047c0c0856f067a0ce4372828f04fe0bd431285830afa362499b8d6293af1bd416f922e9037003416e86f505be59d436a814f02ba047c0bd856f06720bd440d94fb18a61bbc42487d32c82474c6aa481b98be28846c294fb27e9201e99d86ee8dab4d5409f80292b6d19de0968aec8b07003416e86f505be59d4156814f03fe060408f817b02fe1b9419c82f50cee160c31e46778a9219dc424884b0fa61f34b20965c8cef46ec89b8c568b071bd419e828f06720bd42a485830cee21243e996412c6119de8dd913718b1160e2a494090c860f9437893530cde212423787f12b3e10ea2bec63d2a0e16ac32185830de24d4c424866f0fe245bc237857c8b07190c2d5854d297e255462794130d4a33cc37694f310921fc48b7857d8b7a18741ad83e50875089eb6c91710de10036676800d100e15f433b8d4113ae160cae3811f044e1b5434a881b1ae91b56ad88be1146d089e5008d1b0a92089a2c1cd41023e160c6db4677ad7219dc1768bdf1832551c60d4677999e1b54649457d99da00346a088072b8e15f42b789d717b653ec61489db0d2a19dc615c11f1ae519de33b83e92aea502c6fb87d907fa0d541ab884f0d1e562c99e86ad18dd276e676800d1a82201cae3857d13ae2f6ca7d8c2917c2276a614ca0103824fcc34a811f1a352f6ea7d8a2103824fcc34a811f1ac1275e6678c9319721b561f4940919a115f667688072d721b54006857d19a20bb45ef8c191852272a2bec807001a33b42be8ccf1926551c65c4807900e1a4c0068d4113ae2f6c08f8549191e348c5208c2b2b61348e3498be105da3084a598bf0991f281c28d869303824fcc1768be298570bb44e749db8a92146c3f595b11092286c99e91bb2bfe276a614c1c10a920fa45fe851b274a41ea5f0c1c10a92146c9f94bdb99da201c5c04bab85da47aca0249d7900e00344eb811f19b2325ca598ca4942f01349064a05827a483416a49d799da32fc403c00d1a8233b4403811f1a2e391c4eb8af5140a2f844e6847906d20704ab590ce940b50241f48af293af1a4c17695570fd61e143c587c12c8607045028a11094624761b484c28afb00346a08ced0afa146c2a4891d13ae2f845fd8479264e2eaa4ebc5490a36190ca0483e913822f640e086a3142d24764eb8c2a8afb15f45ed852528c515f648e85252b9a15f469186a325c924761768c290fd61e2c48e49d7829e275c173483988f220e2403cc8f023e2c9c2a48b23100e3254b508369226555ae898885aa64f16140a787e3264e0b9a403d40907d22c82006cced08e6201c0068cd11b6e306c2a4851b05da047c51c8d75044f070434a93f2801b201c239822719da047cb618b2b0b06206c34a800d183228dc9b6c5492d1100362a4864305520bb400689ca8553152434a87eb26da2124154481b8d5e2fb45068d73052a0bb42a481c10c86206c33685f70da20b6ca308c448b075b0c6018a211ac20bb40e086950b05201e67688071702152408f956b139e2f0c0068bf0aad711cc67688071702152428d86932ad63364b448a40aad7047c67688071702146c349956b2ada1f14abbd49516cd55ae4038b30aad3204c424866d061e1bc2aabc51b0d261fac40e884922421fe4677c5490b56190c378960b0dd5275e17a9372900f201c2398ced023e391c2a489d715ea33bc4e6800d83820034a4ec7e528d71efca4a4cef88e6089c403811f19da391c2a489d715ea146c34986af0b56190c9b6935319de19b418786f110921f4c8b793b72aee187a677c5f70da2) (q (ReplayFast.packedGroup 6 0x3b528e4c2f714093b56956823f1daa1b6c2918ca10afe311276ac23f255a3b543168bed2cf212ac6014ed5847e4ab434892c325ba4b9434f912b27c6472441296b91daa2fb2972cc452cf2317a96ecca12cf232e2961d2ad047e057417382f525ba4b0c2558beca5bb1a4496e955ca58708fc17684ab19414ab611f800d17293e46359868f0f0f16bc7c845bd8c52212442587f10f9a4f843c385bca3d7129c41b95030fb20bd4a6b84fca383571401751138f924234253855509b21bbc0929478855312bc0ae83ed055108fe08f823f22262e228b3d1b10bd5444e889823f22ce2d7c57d851d18ba2e2a8b3d113181608fc5bc4bf78aaa2fda89dc51d094644ce2aa8d2298171a640ae853705ce0bac17a822518150fb688082e7274e0fb416082aca227003411f8b8ca1b71a8c096933d2147470426c4ddd9a4644aa62ec64318b9348e41388250fa64234ac884fc99df2f7c4134cd3844a45bcb6c470b8d321c2a660c26f01d64592647c52316b930b68dd93db1095302e8958827104a45bc84692b7229e0f942a2851297534d6cae2961c93874fec41243ed82ba0fb4975494bac56057488095b705d638948514787876a135a1f6c56d26410aa625796d2847f047c15483ed0a4659e4255823f16fd1cae65a82ed17fd194666082ed181508fe29184ab2cf21a6431486512d32258c35e882722de2be4314823f2db2190c5c046518c0a2e02255c69902ba0b9c17a912b104e20943df908d098a323c8a743ed85522ea461689c317b6334c6b1894b129a57746248549210e209c412882f10521f4c84687e92b26453ca4885870b0a0bd417c82fb089a03a417387230e56053c392878709fa12ac1f68479080621bc3284cd3985a2ea41548cd30d321af4412908d104e45bc3e98b5d19de2d9a669c60516cd31461f49592938730b41548c5117521a64591967117d256f44e14c518a362d72616c2a90d32057417382eb220256dc17a8285055a007c6168c9306020c8c956912b07e2209494e908d25f530b65b2815d22020ab4175822505ce0bd45d48699185a1514afa949f044e4c842fb85fb0c7e0b046288b62985b14dc0ae851307ca444a60ed2c3256d0aa60068c2d1aee37341548cd3183a36e45ed8c751daa1ef4a4a4c1d985a00346e682a919a6348c6bb42a99aee1a546f08c1d0c5a148c17687eb103a21243fc960f1bba436c6dc82a90c86378a86dc15d05ce0bd48dd8d9d096a1acc9d350a382ba0bac0fd802d05ce0c0429b92eb096a15ac28a962f22320fe27f9c2f5226d3e6e1d083d89927057417382eb2202503c1564c2d801a2e346168c9317b71dbc5ed4c93801a324c5cf4ed58a92148c84691212cf644da649c00d19263b54291966d0a9233b417382eb05ea089411386430a9252543de908d226e31fa76ac00d192630b46918b829c8f12dc2d7959c9b070da4a9990fc9a4758ac006815d0a6e0b9c17591012b6e0bd418082ff1c4a0ab400f81fb0646503c1928189255a4464855806f07e24a5c21b843325564a7434590db08d217d41ed861102564cdc67f4c2d9926148c0068ced185a348c5e289d10382360c6058549293a161a6c1c00d02ba0b9c17591012b6e0bd415681fb05821a3c25a969e9a47148c0068ced0d26348c6c18cdb1b864db45214d838a4600343498d832ada1f14a4a8b829bef12dc9ad4d83801a2cca691c523001a0574173910105ea0ab416093a7266e12d4b4e8d23143933b631b8629184530b6649800d19da30b46058bc5175e15246b0d33d28d62122616c00d192633b46b08c2d18fa3194176955718fd35865cf8ced0d26360c17282251bee0bdc6b04df78b5633042a48cd119b9360e676869305ea358629186a51ac20bb42af91ad038215245144d61998252542a4913b0f79348e0e0855e99db148c0ae853705ce0bac99082f5044a57d4975851307ca5a74b4f8b9f05da51025edd34b05fa0b647128bdb0d6e58a2668c6432c9a45c430f4cab8c863602649c00d16d1323e2a2849f25e531763028c2898af0d6c21d4c5386d21322628d3a705d61a3471285ec8ee70bac1128772989f4ed48e24c298c6e1a4c61487eb103a546440987f90cda310e11c96d89853459c40987f122de4f8411f96d8981f53d4b6c4beb83de1d5e135875697bb17ec5c34ba98c6e18a45f749638d7a428c9f047dfa76a1af22afc2ed23d64df209ac6ab02690f9e17082ac85235abc2de4135825a04d20d9d4e121f904d6b5d84fc81cf4fbc40840b785ee0c5a057c2f70c8652e2006c0af001a2e12057c0af001a2e22057cba9026a02bc3148693001a047c4eb80b718022f74b468b8a816f345c35786932d1602dc16d82ad03fe54642fb86d0816f5a2c26980b7171618a434992d5169d02de68b86290d2632dc4b289631a5a317462b8a1f1abe0bb49cf86a5235a0f9c5d590af01ce06cc14880b70fbe157a5edd5bb05a12f3631486930c3650ba5d4c135015e18a4349800d023e275cb458bdb18022eec6098beb0c861474251881d13b642343fc8bcd29da583c5d48c0f18330b6c30690d097b72e2c5bc811f0a862f6c16d82ad03fe306428e8b5e97b72f6c28e8643193e310c14a95f297b718a43498b2917b60bdc5894c198d2618a4594861b0c8650ba4edc629049b181cac04135849a04d437a9675030215f631e86e4849b) (ReplayFast.packedGroup 6 0x303c3f787f1044a423440982e50cda0bd437686a32c122fd2214c6db190a33cc5e586a3052a57ccaf78c2e87d71b6c17b917729d90d761ae864b0c860b746de435d8de614f4a4792cd034615e4234846d08ca111424583b1080215ec152906320d2416c075834508fe0fac39287b6863710042bd81650a5e354464e8d650f2a597c32182a519ce181c336881326a6593c3f8855b283e0d741f542a58de614f4a4792cd0346075c2bc80d308da0a947f742dd8d5a3eea158c15d08520b9c18383091da904d6006853d08e61bcc18d858303b20b749669675029e0ac434384a3026a0d9c26187c30f7a1fd489084fd0a8a15542d08da317f611bc30385bf0dab128c26187c30e0a55cc1218670826b33ec618813513e91a1e6ac8c490faa2842158c00d0636160c0ec853d259a16ac16e84730d261dd42518ba50d2e1ab436a8bc306ce55fc26186870bfa1ef46d08c79211a1f242aa84d9056244da5e1ccfd1a1e341236ac4a3049a190c6828bc90daa33e25d2c4f323d504d62aa81348eeb1dd434b86ad298234145f38d571ab51dd616e84f32d56053c3ba8d5b1896284c3eac555094e04d23bac64319ee2f9c67286071851160e18d84730b061a4c0068bc3174a1a5c35686b10faa1dd46108bc117a22fec60f860706ce15541548645261655a23bac4a30d26315c6418367029e55cc26182e705da1ef417a877527dd2e963498bc3094613ccb55814f18aa320c5e88ba517f5320e251869318ae0d9cab984c305da1ef4b358cb098af321c30d8cfa98ab0034379914b0fa92f0e6518bef0c3635625d2c55506ce448c27e4583801a11cc18d8d030b062f0c34b86ad0d621f545d28bfd230a34125d2c4a30d262e941b395732afe0bb42fe8cd68fab128c27986f30a7a122ca4792cd0a8a068c9908579029e05f423284fd08764bfc3ea4bc3801a11cc18d85831a06128c27996ab029e055462b8c5517fa2f0c50282f505ee57b45d64c558d262e941b3957305da2cc25d2cc8919fa186e17682a88b07340c25184f3001a1bcc29e824d0c361a5c35686b10ca6190c6828583176e2f245d2948f259a0bdc0d19031225a15e22c1c6f30d261b5467c8c55195e523c17b82ed0b05186e68184a3049a16ac279800d0a7a5aac0a7815518ae190cb5b8cf719062f24176861b185216d4ab94c578de614f4245948f259a1b2c2bc817d0bee119462b957e9f771bcc8aa4d038d26340c84282a91ab5340e68186970d5a190c6828be71aaf1b546ab4d058aaa33dc375814f1092334c1754d0389e6003437996ab029e190c67b8be71f7630a267bc6a30aaa129c602d1c30dd50c6e006853d08e60c6c0ec89c723d61a5c35692cd180a340c6c48d631b8236ec1b38607072216a4322930b0ff6173a602cb5d180a362c6de8d05094233da602d2ad17ea30145e584a10bf25602966c6f327e14ab636a8b7ca3d70034b5581550bcb076437982df06720cf417f85e505461684620c0c10af1271e0ae82e705fe0c0476a431b801a14f423986f30d2631044e395ed05ea0c1c1848ed5164e0c6c6c48c070d46128417691ad262a15141b3948f1a050c6e18d8bf51812190c35184a1266a1bb218dc6f30d260bb418d8d8b0d4612848d693150a8a0d9ca478d0498c30bdc422947c938f003429e9313085211cc3498b27138e301c6308dc105ee4dca4e3c00d0a7a4c4c2148c4116222c9c34989c70cfa12846c5966705ee190c9df49c7801a1bcc29e91eb17ea30244e389db21b62f2c2a2948ea3d71a4c88cd56d0f8a13127ddc5f70d953106006853d26261a4c62095ed060e0c245ae8ed5ac5600340ae95b72236007c06a83f10ac64a72620c4291aca358c5f48c9d1882190c176884529d937766ee851d0a3e34826eecd670a5234d215ac4db0b960ad26aac36719c533de1b385fd2afd324e6bf8cdb1a9a0bb4abc4c2b9b1a58cc69a4ba9894656224b5c4a3094e357236ac5f90c8230a22bfc48f090e0352154c55523d508fea16909a801b08fc5c2823f055200342918c2a801b047c006823f055237846b9857f001a08fc1548de1095635ca2bfd6791b690aa608f962b05524ab411f857f0a461494b618d1b02ba252cb69910105ce56dc17591191aaa1a2c34683011c4a58bc2a683f11aea4a74b1085ff08da11a42fb85eb1ae115fe1548bdb055215fc4a592ad047e4b9436a96790a92421c412908d2c2235d236ac2a90afe252c11f8b7a8aff0aa45ed857f0ade08fc95692e50daa53ec788896b226e4b34425496b85ea0acc1728e251f7515fe0ae82eb1c4a56dc15482e706025b4c34691010a6e08fc956962b001a324c156911906460c94b1790bf03121b941f8843708664a7423483db0c321a64095912b19d633bc67b42a9a55a08fcb158ddd1daa1b6c36b851b25ba0aa42568cb912d6047434c857f2256317c413882522de4234b078ba91b654b7611f83ed2d853b5608f8ddd255a08fc1f692dd1daa18b4ad14ed597da59e460143ed82ba12d41f64ddda55a08fc76a8ddd0dae146c99382a91b0a1a648958827104a45bc846960f237636cc17a86b528554c9e291823f2d8635540ae92c38d32557a6eec11f255a08fc96193270c5a2fb45fc8c0309421a6490a8ddca64f1a449ee92dda5ba5ae4176967917d94b0e11f815d05ce0bd4961862d17da4cdc5fc4ed5823e))))) (q (q (q (ReplayFast.packedGroup 6 0x252e84694ec8ee74c943b9481f8d6617b23ead2c705c91f3635584a707d2147c2aa824d2baa13ea3e5c4ed0e5a139a3dbc3e12a42432a3bac5ab28391dce29e83770916455c25887730dbe110c21c81830ee91e5630c901c8eeb437c2d147738a7a16942cd818321be10ea395c2250e551dbe0ae851485230a4484d472b87ca188a392c0bf017a0c2a36ac34707551a1e2d5861c826b047c09a457d8bfa37a227ac51f14090a963519112849718243028b44826b0a94006824b0dee04d429e86e50c7a271c255c69908532d943608b7e849b155412642a58afa092c5ed800d0dee076409a8429054a1a1c28e84f509562eb2343c6290cfe3022152c42917b6003437b81d9054a1a1c28e8c5d16351a1e3148c630cff1814328d48d2cfa0bd48f342a588520a9427ac69f0d810a9634f86291702181435e89632cfa209c32182a488532f6c314800d0dee10a45f88ba30c0a421c41687052946190c2a2866b08de1682214cbdb0c5219445ae84f50852312a27acb5d0ca2421c413916f16ce16ac31494a30c8613d430e465198ba2d9a2becc0b026914be0968ee886bb0e841ef42858d6a17b2125c473026a092c142430f9aca147c68f4285850a0c3c28e8b810a3a2dfc321860522b2471417a882719a60b92187c52f061e2c0c29786932add0c3e302830f06ba15f4603430f8c0a1a4c18744ab89562e9a297cb310c0a14bc65e857da38a128c9da452f98ba2ee4255c699094618143ef428596ca16ac14284ab17d22fc430294a30c86471427a9560895712ac5b386052c8d12ae64e8ca5085310a430286990c8647144b1866d04725812142c693050a2fc45da8605061f190c9f3948d061e5802142c6932ade0a121aec2ed0d265362142cc5d194909362539114849704d4125824d181612ac2948b54849b302c5b2424b82ba440415682e705d60a1435d8ed506120b8210ac3691aa904d6006853d026a08546a0824b047609341ae8c231b86128c1f6823b1bba324a1aec00d026a0854125823b1bba09341ae800d0476350429794b316b114be34986511a6a1e143e08c52849b04d410a824b001a350429e8bf31afe348412683ed8dee15f2126cca705da08ec6b3869325aa360211dc56125d5085609a821507da252c676800d047635fc6118dc31bd61474343846f0916344ca7b836710b61b54b53423b87da252c676800d0a5e19fc28e84a30d0e08ec245824c84770034676894b0cfe128c28e86930d0e11bc24584c50f861f143fa88010e0a20dc11d9429174108ee68a86430cde08ecb6c46878bca003233fcdc50c861794237848b1a0e50a4303861b8fe25342297cbf31ace360432185e508de122c67886070a5e30a22f2c6f70b07076429e85a487db33b434983ed16d2160c6118cdb1b860bb428e84a325c5160e5b483ed0b062c122dec5450b45160e3498b33170614742519118842b275c00692e705b6085218dd1051f1d0aa6b1582e72b6e0bac15e81fb2c5d08560068583001a4b9c37986af0d9614f43b7962b259a167c2d286130ace0c6c247813b0552046c155868d096e561c00f962f042a15fa2c1c1d102f64c82297c4290cd50aa634784ed09c6174c93b424d984a09345ea4135801a04d46a0824b05520d7637b853d0af90aa6154852f1bba160c4b5869306ba52cc6498c2286bb2f946958c9905da0d722c1c651185514be154852f184636946a684a10a52324a297c15d0a5e4c8415482eb1c4a0894adb81fb05ce0bd488082ad05824e9c24f85830ee65b7429486a31a55160e31f864b0c8637a46a785ed0a5217dcb52452f801a14f40688565255e4a72154c6931aba2fcc65382ed0a5e37741548d668a5f35fc6ae86a302ba0b9c17582f5044a32acb6e424b801a14f431e9312826b04d4125431b82aa57d2125c24b138e14bc6bf8da51b8615545ed8a43063631f2297c24b001a1bdc676852f12d6160c6d38d5d0c8614741268cff091616842a2851d19da2f6c3b9817d029e30122c1c5550d4633b45ed85830a3a34143218a45063631fa2c1cd81142a3134321812d09ed14be4e38dc50c86271c6b38d8d0942003437b81d90a7a2f6c5148c65025a13dc27ec5450b3d13de35190a30dd50c6e28e84a10d5604b426c94e50f95092e6768693063635fc6118da519b60bb41ae824b1b850d7628e82a88497585c61182ed19da003429e815d05ce56dc17582f50466089476a81d103120234af1824a863733b4349800d0a7a2da418d8b830a3a25ac1ae8cdd184a186c6d3435d8a3a190c1ae86a31a090d765ff8cb50e562f3498a85b518510c6e0ae910105ce0bac1428ed506120f9a0bec6a30d4a316a09ac135138e59d40aa817c85630b7c19c417d8bca003209ac13508e60c6c28e8b650a3a003429e931305622d9c2d5851d0d26190c0be8607085219b4335835d17522f9c35185550dd6212442587f1103e1f34a0f83b30cfd0d761ae8295193510a6321935309ea593a1aec6070c861a8c2aa84a70dd64d4c42485bd0cda0a968b78c4282fb190c28e817d190233945e38555052a4d4cb5f866c82fb147437984010a7a15ec0b2848b291e4b3415281a30af21194236844520c641a427b80eb1e5e11fc0be87b71d6a59cc38c80968637003429e9313056204d42398b7f001a14f498982b106362e04006835d0c8610a41b394290c0e) (ReplayFast.packedGroup 6 0x1b942168f0882db50840b3879b03621bdc18685390af6167c22f9331023205b419c833b05b203fc47f872d231923fe0d4941f05ca032ca21416da8424cc421686250a721bdc0d8859f08be05ac0b681670f3615ec47f89291e120cf416f894317a93c2607f849697ab0c348ed918c92870bd42a2808d010e0b8c902833d17aa0aac13048ff8a721bdc0d8859f035e0bd408c9421266210b4312845f0a8a05ac0b681650f360f4424883c711fe021c0b1876b05fe0bf45d3928f24d63c2485380611286221c489812d12c13c2616f90f49287036c7028f031d9a3c4c784803324b523fe0d886f70b3e059c186857b28c646340d786f700be45b409d90f5067a4c7c902825d1286023c47f54638dee06c42cf82f50c4a15140b5816d214d2f568538bd4868b0d14227839480d700cc035518d81b6383475c8033031a05148c681ca979f18cc3178bcea85f02f40688496a857116cb09542183621bdc29c85a497ab2f540478ce2a8170054a05541f8e420b92a09c1ad0281503e0f682390ec9502e01583828f3706c437b853900e2169238fc79b0e3d266e569899b03822a4aa01c6f30b490f4e0d683d283ef07dc141821aa33f04248ca813a834b467c02180bf2195043e08781a493bf118c1a783ae932f277c0e081bd132d277e4ef81bb1515116622c844d0b094fee084813ea7eb06ac0a053f38ac654ec287530f8a8e4c3a9f7c44709014fae3799196a7cf149c9f953e38d5e1b429f0c52b09914f762d783a30be14f6e2508c4ea78f181431793bf8d261afc33d9516a74b1a34288851506ae592a1fbc46507ed4e7e177953ca727190ca48964d18d94e263229341264e1fc417a8813280542468489328a6f3100c335509185ea42429b7c53f08854db683f84d09983112c0cd8cc084170bd410582d0a6a71ffc426533b83360be48b2533587421acc995c4b909d94c9ea3e91ab26894c7e16c82aca2cb03ac2259164a20f16ac3fa8801220e16e298ad4d30c394bfe3f288490b0a197c37552e58d264f1a96ecb41168619045a252d580be0b9c087802e8b8b172c2e29010a59b08bc0065191833a021c07e9190a58318ec15051ff81d647fa957c17f02c54ab60fc821e915b0224042826111594a9e1d796ad005a0b1410f4393889e0d141c9528d878e4a32951c32b0dc93af67a48f4309aa3af27e6c5331f994a760a28ec8a4e73e8c1598ff8a4c3018c02f8ec309aa3db292dc5c725451c0e3518703237547ae8a59466a3cf14943f54e3d9dd6519471e483d88ae07ac41e51c38a4a49828d9d52910fd46368c6806aa30b0edc820515591a215342a48954a297153443b51238a9a241a88dc5232b5544669b786bc9f43018c0308fa109aa3e9288ac06100be1a2416a511381c6038418e5107a0de07fc1128262a20b1efc88450df8d6a5152848c28f066d42161779420a10714eca474df58d4237d25e4c0a9179141de29d92cc8d0f18a4343476f8a6e1dba837c6292db1168637b85a0a0c718a4a0f4fef879a4e4a7e0c52525813eee19192729a0b14c4682415b8a6e056a7cbc533263d217608493788b3300b49c4443d81b2166221dc43d0dc610ea41ec5cb107a21727c4c6932b053e162c293390ddd3b5634987ea9d6b0a7c14e80d49d63147c3c24e8d809e441c0914ddd8d3a1af26e9d24504d10e0602783809b8b03f48d94dc3837a149c2c34dbf8a9244da67dc087010a33ea62ec08501161102099c1331c92317472f4dbd89da32142754db1826e0b526d2d06f20ae0ef472e472f85821a3a081c15109aa1cec39781029b1b0314a4c4d678d6a17c26abc0bf294d301eae08c071b613556017815905cd354635b96809a9b15246914d1382f6343e17381a12641341eb3094ba9a0b1584995497b8d6625ea681c08701120baa67eccfd1ade14946904cfd8a4614a469e4cfb8172030cb0c4c9b8116326a67cccf91f823a5c1208f8899f333e411c82451d2533e6746823d1f0933de7cb8eb1048a3faa676c45f0aed339e291858c99cb15149954bad81f607920adc15b1759336e25a942499af011403a4cd3855640720d2c1a5027932d693e84b709cd32be19182e6994f44849744c9b869200ba649c35507ed322616a82d1035604f2620c0bd1881321e144821c990b11a41d4412f9ef6397c7f68f13025e3ef2641c69127cd32061f9843898cb41dc1674c5d876a394262ac53718a9316e80d86e9203d315625e815b18aa315eb25851498ab14dc5e1851107f2056c874415782ae1442629cee91c763f647d1812f1ead044616a81110d1d310e1dc83c51c6d30c608a802e985f03441d44c2ba0e640bc374906e983f002c45e4c0b8d324242421c6991085000e02c8002980f15346c64c058d6e25ea5fac117005d2fce37893951b7e15246e94be781524fa25f2cff91fb20c4c7ab4bdbadb6287c2aa8a1896d715342a48b6a8003016c0004bd18a7a4c4a5e6c10d0d1d05f634c817c9797068c2bb4bc98a864a525e3d08316892f0e29b850e813b02740c44bad897a14425d4c69127d52e9e17f925a974b0044010805d00c60e1c1ed4ba3a5e64a7425d83f8940b1a649bf496388d20f82154c00d02ba258c173911b2202121c18482a905590fbe1f790d692c705741738963060e3b524fac6f322990fbe95383ef21bd271e20f86e492c70034afa81d10b45)) (q (ReplayFast.packedGroup 6 0x3e2e07980aa97cf18ec5f3419b8896066c3d34f8782164aba120c4f9240108f611e8fc304823e2a11ec245047a3e1aa81c1f126bd53461a383a6a92300dc1e094d08a0b14140b15357892e53d424d863b256945760fb915d04cd3c26784803522e9011602290ca80e701cc9ab9490a9ef0f5ca10524f808a493a919c449076648caa7ac4970a76126aa72c4f307fd17a62f185e90d1d495e1d99256a9b311ac1d754af8cc652ba8bad17500d9535e1e785dd26ae0ea29afd16326bd534e0d6813ca9a30394036450788ca141aa15c41b285552fe28590faa97752ec72483bb207d52ee1d983b71cb152e615694b3809a048a5f9c6ed0d322fca211c42324e152a609c94a38d6e13aa0abc53702ad52662a18438a8ff51fc71a45c38682170aa48c01907514fbe02883868f77100c9f744818f761202394c2ef0a4e1ca2a47c15f05cd4db6177936ca8f30bac0d382e4a8c75194a3154718a46149c5285465a8ca07040dd8a4aa8cb2ca40dc8a56a8c726cc4d381bd1315510e2ba921901a9508607c807694cf0bb41778a66a81f0eec1d98e4aa71b0efc82840f781ee01da99cc4ad2b39433e99c90cea7031a745d448398a4a20e24b3c4790b1924de41b874702e524ce4b389370a3624ca4b3c51f0a4a259a9bcc3e90c565ad427d53738dc233ea9aec63326e53d3e7a781451dc5037601980dc892b17dc1de84948d9b1ac406280b9010a022416d82a726ba1b329b6c52728e14d7636f8264a63718ac29687eaa25b4c6c37c85770d6244b298dc6af0df14a76050863b04ce09a411880ff2b7200ba55ccab90a462b62946c5270a462aca935c443087e0d6c1f2931aa4cf455c1bb84b12a01496e902924184620b92902c02f02c20b9a8c6c37507e64a5288cc32b05cd4436133910781e202b2858d5cb15aa14846d650a78c4e5892851c2f10a4e1faa840c36920c53ff687f833c9e1307ac1084ed1845e0b92764c62f27013b1630883e09d730574aa4479d83b2167a3cbc79d0f2d3a9621792a89caf18bc718c5a9279138b631496ce9c571ad416b481f903e54241d086189c474ca48d585cc9c433e9c77682b31ff9383e320937926d1383614791068a0f0d5428383fe9c172f340174e09a6165142702c23105d5380e102863c9bff005c9204dc5808e02ca649c2ed062d250e602802e925306a4afa488f896a324a0cac19303160654762477780aa015c02d8e028533038c13581ed006a08e414c877704011d7e189826f21011cc63af8730911b1524a4848458d3a151c886479b8d46428c377477b89421a8c8dd854d21451d8e298853d02c51d5e2a0936c8ea714e43a8c04f09a11d3e25393d68e9b190c30f474b88da46ba396c5f90c8a1a84887471781120a1c6e247138d160b42002c4570009114606c806c889f189c22788010c3a579c33a8844889f21343ee86730dd90e4e22e83ac839b0d9448c41c98b3603f42cf416d8d2a14ac3f540db80d22e545d085f9173502d688c867080d301a45c985ff171d01a62fd8605173100e608f879b072601a41e3816d061a15ec0e68237089e036c01c80910e2e1c743b18751039202d40c7818b031a250c9ae8ed105c63bca0e6c79b072601a41e381cd089d0f1e71d81451dd107362bd830d01b61e6c0b681b10dee14e42d2859f072601a41e380390e5a090407f8451039a05149c68e2c839b07349c68dfe839b0c34774832100da3bcc389818f03991cb606d888d111e0244902871d0ea207240c7818d1de50f1e034839302da1e6c1e3471585560cf2228c1b10f360e4c03486f70a7216942cf816d08a20f1a227c2ab089d11461d8845f11fd0f1e03586f703620c342bd833d05560f1c227d29d1c410f1e06d921321021c7405a81cd8ea20722035cedd028a38c2034d331023e01ac186857b02da036c0e6874d0e321ce41c981b10dee14e42d2859f08be1e6c47f833d06760bfc15583c724263b740a8845105c601a422743c7885a117c24b873901b60f1c171845102a23b221e3c719011a098494983c7012229dc53c80330c86388a1e3c08d19f101ae38a830d0af605b406d81cd0e9e1c440d886f70a7216943cd83b107a20f1c035857b061a07343a791a313760ec472f89b50bf239441a28e568e2b14e437b81b10b3e1694858816d011a142c0c4898a872714e4266816d0f360e4a227c039242638ac048439383621bdc2d2859f021206b409e85612162134c39686b7251a117c02780db061a15ec38a844f00660b64807833d202a0e4c792818b03910e4e3a7874d23461c6404984011e120ec41c9444f889e383238ac05f010e058c9a582fd2752458c6aa444f829e55220e5c4f302c505b6494879b02ca059c0b683b1284206c437b830d0a7215ec2cf845f035e23fc37282ff05fa0cf48ed845102160b8c0b1876b251e3a9403480db1c0a394472b8e311c5a015c0c6844f047a1d5c0f481ef043638a2034d1db0e9600cc06d875300d2072c38a80b5031a1dec76e8ed1047a0a623a9c1451dba3b44155940f1d911d2e01991db01b61d3c3a987110ef601a40a28ed11dba08f4135829888a3476c06d857b1d72250c02b818d03961d3c3a5871124ce10b422f8e092856196470584511c1d1d7e3af829897ab1aec30c49439c1a051475c492983621bdc29c859f0dee06c429c942102da0ec422f833b11ff) (q (ReplayFast.packedGroup 6 0x257421c56bb815218eca8056b98c6e5ad631a8af2ad5f578c2fa56ab8d4215243774e2d8d2638b2b50c62f2bfd5a7ea3588268ce311e433854a988f64db28d0c5692951067e2cf819f2d3144f602891a08e030bdc89e4407880e1c02b4ec4ad265d1c06223870080db0ec40365699839207742cf50b3895a42cc99744fd836213f2aa0c5272a815a362939624ad1714942968ad6ad130a9c1305681837a4e7a9cac6452b0d3dde84693949e8b5a047a286611eed5a06334865f1e9959ee639862918f559d6500862f140d27a69548260933b26746638ad5037228ba4cfca3113d206f44cf56738ac24fcc6f556538b1a44c4a4352f9829e4be226bc4a70aaa135ab17c6332ca558ae299962aa6a718d4b1746038bf24d4a300c6010c054d861369360aac71a8cab1540f8772503a3a6c6270e991d3e28f874e8e5b18bc3965265834649929f9c53127e547fe22691fe98ab00a462a55ab81fe58623cec6f70f39495e2249256a25318ec894516b84a245aa89cc255227111460198450a7bb1acc9ee446788ce478a841c6f321054b4629992d0ab43060cad0557f82f656aa3a9c4ad0ea53a960798ea48b33009c2cc55158c525b72113c629044d526e314957e99a3189c668548b8d221b729f8c6ad2935315600a8c54849b1a8c1264d838a52360a640c53519014ede29d93f0a5b3149496c4c0f8c52303a680c51d276d143628695148137026ca454cf399e6153468040ef81de4aa289fc04d227d59c6309950f0c31109e29d85a50dbe10e2025c04b0692109c1c145058352042c0c085048b870ed42e155618d160b52a5dd4bb2ac240d2b36c5392cd71bcc2cd54eb823a045c3c354a587ae0f549c3519b9c76466c80b5183868e460a4cec99d0376070454a499d933a279a704c52506d23822a0ed4a522a55036a0687e50fce1fc441494eb283952662c284fb08de0f94a4c4729837a1ca24b3c52512cd53862d495210bf25384ab956698a9a3e12b33d0ad001959862a6945c9fe304b47f8565f885649c28e3d1c7211559762a09274ac9f1914b0356478a4e57fab21c69d0a4633bc895563d8cc60c7ab1dc3e324720f82a00c60d280155ae0d1956a8f9f148c3e756358c7e3abaa2ec1bd28b958ce28484ecab0f18c4ac35631842e07f2971c69525c54d0e3f885a70b6d4bde37b853d26864bda4e1c9c30d794dc69b886bca9e31acc1d094f0ac5f14a4ab84e998d2a3a62b16c3a10d6612b4273479d8a7a1e72b15cf9728564b42b14c2f10c661e12affc2ef0f094396aff932e839b1a4c2fe85a90c6a43940e647078a561c1c99f56278b5217f42e7545da67a51749cf5621811e05d2b0ec12d1cd15586ab09050ac3712bc7aec04d247d37ae0e484970b3537a6313967c9bcf379c6f4864b1bd5379e32186451bcd3d3e7a78e329c833d7477781451c815866230849aac2f1acc276561398ca04eab05c6290c6e2f020abc56d02ad33ae349869519d5223e357888f0d1d582631c90a2a6a716a4a6793530129186e31786430c36418ab03c0e70cd558163228814ab2b12bc9e885611a0a4a3c3a9810b05760d24a1584e90b4648b48bf9595231d557628f955cabff166cb1e859eabeb13b408487caabe70574adb4e279e763b2c0a28e26abdf07dc17282eb0512069c18555ed85be0ab2af5c4cb0dc908fe1f4823f0c390d362d49572835b12b4268804f070600ac1a6834709ce13b40d69427027556d62a294ce8e3f00ec1b7871f0125052e02b80550295200e3218802a81b1494ada4dfd828a37f20e2c145031a0712158c6f505614deea51940d026e4deaaf4c2f105de2eeaaf3c40b1ded40ae81593ad16a1578e93e83a6abab005c0148122a4c702fc93155d3805a0e129d6d3ad20560d8c59f55cd823604543c355cb809e4952815d02b2759571e221853507fe10eaadec64320dd56ee0238188a9df0434a7755b988ba13ba8e0d35b238156c60858162aa6f011ca9b55ab821606740b155a181de567e02380acab2749f41d5559183c23d5a305c60b2b1317e43008b3e8c172d043038b8e8c0717f45c9457d978e182c2be86090c06376a2bec60b1bc6182c2be46ff8b86115c37f4f33805200541044075808601d22dacf330b6a3d8aac3c4790cd5560e1ab83fca5cb18a4972558196fe16ac5bd5579a7620b5aab9c369123155be3708442a86b013498f5305855a4c141038137005d4e460dc83190f2614b436e506b837250d27f8d1c5028e1cd44174e998a564b8a649c29519253a561d084ee9d1f022c2329390847b08f474c8e8f04723a527f4c48b218d36ae6d5906b0cc23fa26d5c65f0cc63fc26c3cd870a9a36aaab6cca91b5d55ae8788576aad3033c10e5561a9760f04728555f8c76125aaaec3e9269a13fa40ac62f0bf216a433588150b6d555e0309502aa7f0f1c7ab553d8d6a1acc9fd553b8c4e589a899c4a72265282e08f8a0a9aa73ef41598f129a470d6c1f28bc894171acca9d8a0b0d165b4c3598b6d25c254ec691855516f1348e25088250f921a5c26c812d143e14746914a0b8d2e354ca9e8a0b1abd54f634596d28e1304b43844a0ba5c220943e4824d141554ee35a8b12aa431284a8cc3690a52130aa8bc9292c69541e1768f88a31b340c8c6863b024200bc957c2052b412ae655c852b0a4e35ba900c63b00193f0eb1d962d1add) (ReplayFast.packedGroup 6 0x1a14185933d29da154417b82b71c6609dc0008ff692033e8476548f580c6017c02e8e0109aa38da478c5ff11091bfe45b80cb01920abc17b830b1ff117ce9398ee88987017c02e953f1dee307c14980c90176018c02e81e503ba14f40bd86ff12a617cc4b08d0505760ab44b992650b2a07fc28e84a307b60f84372835b0bee189426196a712fd17ce1498ef70dfe254c0d888b700c2017c2f9812d12260b3c86f82f5130223c43e2933f0db645dc4c348f1909e51f44c346ff8dfe0abc06480bb03ba05ec065830b05cd1bfe06480bb03ba05ec0f28ef7183e032c00f86ff057649942ca8ba5215a08d417546ff819202ec0ee817b0306079429e81b11dee307c45b806100be1bfc167956128aa437c15682f50d2e0084895882710621efc3c9831926fa1b6436d88f10d82132499f895506b623d428a8511032a592a478c1ff129246e44a246ff8dfe241c482912b0942209c41887bf0f264cfc263852906b624040ca88f10b02243a77bc0c901763b8408f81dc9dc3017c02e953e852751ec1498c1e9dbf1ab43674edb803a00445e88122852722bc45b8edb0c1a032c064830b11ca033432d80bb054e0ec417b806300c201747eb8fff1fee38cc7cf8293052e001276dc8b70196032405d806100be017418590f527c62344a339123229607940e08e271e9e0acc75f4ed9837a528276bc06300c24e1275dc5390b353ade2e58f029cfb018402f8e2b05c139a60318061071e54242fb96348f7716a42fc85b68f3f075404e47398d26535237fc69d0d3e241a2ecc5d91cb64614829449d8a9a12722ecd093281e394a2b8d08f0cd5113e5e684cd227d0d16831824ba6321a1a120cac70aaa2af20d2c6f70b3d06360c6824b206e2e4a0c6cba120662d1a021c04300e9025e1da938c80e7411c82c83b320cd01c603e80831cf9015e321844e80870aac0d28043219602fc9d086b501f2035c06080b9055e465403790ff01ea025c0928071076207c4032805d1d6e01cc2ea8e75241a0b4c2e1868f1c160d5419f859902ca015c081cc410b45015e11b85d90b8215c402b82571cd2466c7ec810320ae41c482286630f75040e0cc901f068a403a02bc43b04ca0b8c0c682410206020c37f805720d20d1482846ffa09240d41a2c27100b5040e826905f02063caa02bc05708061ce41a2905b04e21bfa39cc79f23461ce43dc815123fe3cba120cfdf1fba3fac7f18fe71e42100c1204eb78086432c07c80711d6e0f623ddd2330f3e468c38c87b925161eec7554e75824e1c6a736c6930d2a35da734c08100fa020c7484d5181be03a474349c78c0a2cc24a1c34100b51c6e6a889428dff4144794905b1fbe01fca5744579b9a378c6f094091b71016e02d84572349107620e89c68bcf099436f85a48b871a3c223c4bd097600ba205d01f0cc63f6204bc097034a010c86580bf274202e40f8805d02125b646fb802e83170d549ad40978556069402190cb017e4e8435a85c101f2035c05c806f00e20ec40f8805d0316102c03985d50bb2483411b810b0d1e00bc19f80968817010c86580bf274202e402e840b02161e1a205c0432196069405f93a10d6a03e405c807103e2382c1cd83d88317010c86580bf274203e4038818b0bb2179c1ec418b9d6e170c0d28043219602fc9d085c101f2035c037807107620174906823703160cfc9ad80978b320d540b28e69012e102caf3840f1e0d025e04b8f0b088e1c6c8d183951e05062e0d28043219602fc9d086b501f2035c06080b900de43fc90381f11c16175477e8f0d1dbe39d47638ebb1e2e3c14736803b0316113413894cc8b87069402190cb017e4e8435a80f901ae030405c806f21fe481c03883b100ba17dc75b85eb0dfe16bc3c38e6d022a170a736c40108160fe477b840f1cd93ade0d28043219602fc9d086b5017207c42f1839b1c15170e2fb81a50086432c05f93a10d6a03e406b80c100de43fc9038071076217ac90682d30b5e1bfc75b85c30c76571a2e1cebf07f2170c2bd94629d6f0bf40d246ff9cde01f437f45c39d7e111c23f87b92346170c3348b31140e06e455745c39dc23b642e18ed68dff3b047878edb1e023adc77c827100b6062c37f41958c763fa2038c04300ba340c0d290cb017e4e8435a950300e204241558ee880e30ec4038418d824a06340ca81991e3101c60d28043219602fc9d086b500de43fc9038d0300e20174a818bcd0bc20aac08c921108023d5c02b818d203e3f6474d901704e201f4a57504f85ee0bbc8bc444788921134223904eadb72e84582829516655b66084919502795a2e7c18f6f0b963cfaaccd26f01a65afa0cfc5310de612d43578561033e13aa9b8c5a50346166a86cc4cd21b108e635e882722de4dc411c861ea5531fc48b787eb20c610249b44435886a4aa2a6bc5252b3109ce6e5854d1b3508ae0f78273045534eeb458aaf0a4e34ea039c3cf29ae17740168073017e0872952d257254a4a2a06cc0d900095b5e05e80d10935423e20684030c393b3e843908f29d9016602b80591d9d382e02e80411c155b568159008ad9f14b42948a9cad9b12d4275460f8afa183c80e49fb8a5a27eaaa1d5430a5614a455856c9895e12f409154af889a52bab63c37119015afe07f849aa5e3421429392f0ad7b14a41b495332ae524de1778936a2ef45dca3e495d887e)))) (q (q (ReplayFast.packedGroup 6 0x4e2444241e78002006c37a88530dc614e476d40d984ee03620c2c34106dd03361a0883c803723b443181e711a203344579087104e20bc3df87350036232ca2b9323028e231c0dd811f1111006e0c281e710c623b406688af210e20bc3f4869f0036000400e80110576048c46386c1119a14dc1c7855b0652525a2adc85305590e3e4768863019a22bc34f81e711a2421c41787e90576231c36088cd003a00440918537104e1efc29184c5093e06142c542bb91a20aec2a2811f22a622220c2c1e711a2218c47680cd115e421c41787350d3e032405d81b103be06140bd814728ae0e3c08f88c6871f1b0488d8ce51199033600d800100c2017c066832d064e0b3a066c1e711a2218c00080cd0192017c02e82d90dfe15dc465854d1c79079e60f886311da006c000806100be079c463838f03620cb419382cf11aa22bc472855b0c0a3fc4465438f83ce231c29c80010dee218c476801b00be0174a9f88e524e2189446a867f11bd079e00088ed0036007400884c10246079c19082d9115e1a7c36094971199079e000801d0022130409181d91dc2218a065c4a125c5006e60f801b11da21e400080cb03ce0b64457869f210e209c3d787bf11a211bc031805d07be0d6ca4388c706ee2354460863510de149420988db22160f94a3a854525a245520f3c87911da006c06588d108de032405d806300be017443183df2a7e0f1c1ad81df023e231c2919652819711bc2fb83d1019621d443188d1019202ec02f805d2a7e0f1c35e81df105e047c3f48ce7118d032e2fb88d100020b6443b86bd105e1fa40658f97119a146c422887b0b09032e2fb800105b221dc35e88270f7e234446385fb2646232a00dc8ed000221e4237838f0bee307c24583d111ca2304431863100360b6443b86bd104e20b4382866b0196231c9a988d4819718fc0318061265e2154345868d28ae17d40f388da8037000437b80cb0192018402f805d00360cf41e385970b2621b4a18932f119655847f888ae871f307c031805f11ca221c46582bb024e15141c7948111b5221e472806300ba422c41387f107be0d6c46a860520c6237a43cc06300ba307c1f088d5183e23b447285f7000221e444382d910ee4dfc46f459d8a8a1672443c87910ea4ef4764487980c601741ad83da836f16fc0db8635127d21d634b945510ed17ee43188d1118e17dc15d85fb10ea151443b84a30d7a20bc3f48863119a454c444859d292d21de34f88ae90eb23442fb8523189d172e8078fa30b96407a439c6e106791bfe88a86fe90db000400e801102461d6637b87588bf71adc000806300c2017c43684ed0bf65582436c00100be017416c953e90bf15143ce44fb8c564f62201c40309f52156a3a861090a7000406580bb0dca4eec19e46ff8002018402f82d92ac25092323c2f5292d17ee19182d68b1700040ae876f05d6525c0c492a10abb0c94372455b8a72000437b80cb0192018c02e801b286251d42c98ec4880b1fdc047874702f10a4e25089da83cb0004b3683d12cc5008631b855e80171514421400183ca17dc000800b0042239446d8405052639f417a948d11bd130e0e0858a880b23b4149c60d1179079614981e4868b04b476142938196018c03085ef019a19620f2c8db0043235401080cb0b82033432d8ed70bf22392010c1e511da307c2fb8001116e032405d86c910c623542d482931152008485681dd111241dc0dc94670a8a0aec93088ca8527239431780cb01760a9c43188b700c6017c02e82ed10aa0a4c03591890f1611bc3f883db06b645a2010cc1f11822354472862f116e000436385f70b82008400f88df0b660d1436d82ef11121a3c24f811f2d4a231a1a2c62f0d26018c02e86412552204c335846f07b60d6c72b8405068907960f288d4852722dc02f805d052a01ac2c041e583ca23920f3c06300c2017c75b8ecc83cb002c45e952b104e1fc42d485fb22d20d6c35d85c100c6017430883de83870d6c7cb41b78c5e18c449c4199815218ec134413189aa3b72029c6470639000e31a8e088003307c14988b700c601742618001110e21d4348800300a621dc34e813107b60f7c7cb848b0bee221443c88730d7a18c428f88292bfe047c42f41318526130c4438c1f000221d41ad837710fe21cca9488810986018402f86ff2ab621b2029d2592d3a51d4439835b23662202001c4c3000221d445b806300be234400184ad0576049ca12811f0a8a21b4a2e885e8007130c0008875023e0a4c261888711a221dc845882f0fd21a7445b885f037a000c6e1400189860a4c44384c3116e018402f800100a60bd416782f710d9014e260801d0022048c0cc8877211620c43c98825211a04c4429806100be014c0b281b7229e302c47a855d0ab6444c91e8277120106de2a2870a8333018c02f82bb024e1514734949f11e22202098d08b104e20c43df879322824cfa000c4c30002017c03082cf05ea4454ab09425185a21da001c06303ce3d4c02f8ebf09aa130c45b806300c2017c02e81e711323afc7a98f3b1c220bbc09891d880030004b21857b116e130c06480bb00c6018402f805d10a607944368ebf1ea63cec708869f210e0acc88d883108aa06643c9800306390006b2188b70986070c0db886d210e209c41287bf211a1df4261886d0a46307c1d888b701960324031805d098a) (q (ReplayFast.packedGroup 6 0x1c2c605815d0a8a18fc7a785108a972dd425086b5055a046c49b84c706b64e1c9068f0089af20943e4908d2266580c26b851f0c7e0e2c5ab946f0bd50a6e35d80db0cca18143048d031fae05945c58b7513760a6c78389c6853706ec34e852711ce238c38382ef21162d9c413882f1062471c43691d90e821fa43c985450a9e152c5c0858d06323f34075826f029e0a6cb1091e89fc70bf4a6f95489faf19943028b8b14be2dd4b218fcb823e2d9a333c7bf2645199635d80db0d76063433286670d6e340c2fb83a10d323f2c6b3c53924ea1d4ca398373026e00bc3c38d669f9719943338f2b16f61b045b04973826e25ca795c5612ab1199e35d80db0cce3cac6cd8d0315be1c1c6ba908b1f5a36dc29091329f5b12bc7d0d35b1f3f57147c8c121023200ba333c66700d13a662508e988ccf199c7958d031e0f0b64783931e9f1b14c42d2859f0aca2202333cb6f0d76063434e8f2b14b22cac17789b503721c1c8ec8b610cce568c290852d16f64c945a84f5fac522bf27a7c68d0bd93cee09281469e572e4c5b7908b1e563cbe08f8b609e572094846869d1e56525c17a932917213cae89d8b7a9e433c8417346658cca2e12790c10f05ad199635d80db0cca1aec0c68f211e530e8468185f7023624dc49f8d67842e359a790cf210cca3ca46cd495587421ad468185f7095a585caa789550272336c8b34f29a586053c0ae92bd1b6d3c863328d0300d2047c49b869916c2148c78c8b6f19b62dec2a48f0f29293c66291854d267e3c3e3df92fe9e1b14942918d1a974f146c34c85491086197c88548398c6220e2332cb85172629645d382d90cc92e9e0348d03055a3c1c332cb2b0cca2e9a783c04d0d6a0bf4aa4934b05a6042c0f994dd0f0e170a782c447121d3c0e08482d49e0304446444ef985ea201a77bc30501a93bce2a688429dc34a342958ad0974f2e9c5954edb85de05b2762c18d1d8924fe49f959c9daf12dc49c4ec59d8a2d12674c825211a209c8b795bd19bf4d449944a9d8216048a33fc67f19d22a723d0c7a12d9e337a205c40b202d3b2e81590469d9306ec4b34ec5967e4714412908d104e45bc34c8ec505ca0bd49948b429d8b0894ade8b429d6f190cac34eb58d3214f40ec86f71d6a342c14780b508de169275ac2f510bd3a3e46382e49cfb0574a4b80c91ceb06bc99044fda2f213f48d64e69895a14e48724e578a624ad2674c67f0a4e33a2719c2f11f11384635985612d9933d629d85a499e733cc2a4855519e93836054854303111c0e09687029c131be48554d0b8dee46f25e7c6430d0d0e3e321838e92a707649ef89530f39217e42f949e908b21145e78d0a819b40c48118fad1f1a03348144e019de6390c0a28f5e9aab537416b4d118d264f22673c08f2c39339623495e29937149c35f4c4fab6244023e8c7d10a0130c688b8685224d307e2a293e697eb1fbc3fc906e97a712b449c47298dc609a2332c6670cca1ca25d8d3bd28d92e9e29381bd0d220bbca45936d0f2619a418f4ba58eaa1c8a54dc0c101a20772542d3170b49299e2a3912e80d701ac7a349db8c32261e0c6901c9303098c934826692ff0a847ed444f8d1a5aba0edc1db0b490006000844e92e7000473a45c38002170a223c001088d1c6e000871a92c3000489f4955800253aa4a9c00125ed25260008e8e928b0004982493f800253ba3c3c0010f0d24e60008f90926f0004ae6491380024dea487c0012381241e000918c920b00048c9490180024d7a47ac00124b523c6000920491db0004a2148e580024a7246fc0012969236e000941e8eaf00043ab471780021c5a46ac0011d6923460009190919b00046aa48cb8002326a463c001174d23060008bf48aff00042bf48bd800253ca45bc0011f9522be000941a8e430004390459980021662454c00126cd226600093749113000496748878002480a442c001241d035600080d49103000484b402f800200ba43fc00120fd0a2e000828a8ff745bc3fd487b85de06e418f4879a3fa2d0a43bc10f05a521d6177939090db151c8e345979a2a338c14285971a11218e314862f1a21215634e92b890a7299c54282f11761211631b862f17a520f686181348f4314ac2948a9a8dff07fc2e6467f8a56148c54f4657857e4fd22fdc63b2665000e2948369000619ec33e93ed1231165e23c903e8b174d4ca28455b8c7602a4133438f8e0a18bc706866c86df4d4c9f24329837224da15dc46f0a8a1682142ccf1042a3432064c11b0191079e2c0969b2c5d07968a2858c836f08c42a180a9036e0d2c1aa9294836f0004086802e8193000498692f30462111a05dc19d02f60772031c2bd03ed01861ba878080bf1e849b0405d89aa4a9200ec001023630c200dc21705090046084813c8003006c00895ed00010046000801b05be004400e401f8bf24e2200ec00100361bd491788ca802307fc000801b0dea032405d805f00ba004400f801d03ce1b3c869953f0d161a5c2fb811f03be14e499786e506b601840f291570a8a082412e833705ea1bbc42487f1036e2352030c00100361bd486986cf0d5a1a2403180610cae59c20f3c4d30036079c8f588d083cf000400d90d30bee1bd436786ad003a07fc29c86e50c4a0aea00ec01d11a2006c2a69466803b000400e801103ce076409142bb8002006c37a888110fe) (ReplayFast.packedGroup 6 0x42345c880090db6452c3868a59174e5934b248b7a99430f9c102800a8e1b421c41787e90e6a209484688270f7e181446b88d30d3e06ec8a989670b1a2d4423e925916c24ca417c819b09920534386949098a31a7c895882f0fd22094846882926924c446df886d036a06fc17c8c5123d1109e656933f1941002e49b893e8013002c00480698c0a0a6c58a400b8016047c03490a7084e0022952c6432ac5109e3028b850a4e2962034c00b001201a408f914b0c0a17dc213406980121a442fb914b00164a943f588270c0a0a6c03492112573422c5b74427884e4a2a4f1ca372cae278a005c00b001218148538b610c0a148c5c2400b8012002c853523d8c863b3a005c60522962d845c8852b0a5229645a8848b0c863b3c0058b2aa14f1a7c0048605214e2e428cdd2912479448e2a2954e854b14748914009854a047c0044ba982ba4c82263c985258a25f2004c2a51a061aec5b380db24e600245c58523210e4ed424f84a116ea1acc49b868e80130a9435d80db2296340c2fb800916ea0e84263848b0f6e4a4c49b9526898f49cc34f8d4317522d5a004c9bb24e6452c843882f0e6a20943e488270f7e1a7c2fb84a1025a136c1c5919b0916131c0048148a337350c9c08b56851700b41a8828a854b26ec52f919b054a2e7435d80db22960a6c2fb869124222dd4845882726362d5c213c48b084d0a96939869f22962e2c29390872c4a20bc6a182a50fd249641399152a5531e1c7a752a58a7218946a1848b06ee4c9495283d8a3371a6452f8b670a5658941528b92884f0ddc99283e307b243ec07a84269a5f466c2968d2ea54b43ec21c49938a52264a950d33f1b354a7625a85612a9d4a5629a863b088610e405380a107e2231c47a528da51a4a54527529b8a362aa294ac51f14a94a3629685211699459e8b38ab50a522ab28b3c52b0a5a3472742d1671d094a2e52c852d16a149ce14d8b1a9eab2acc99f8abe9ea71a7434f8c589ea33b4406a4e859a3e14b455b405d9eb23d547428f511ea6017475f51eb8372413a8c9c2e528f20c2a822d4fb2089453e17382e502aa4b3406a4099840e0264134504987c20f8c1cd83869b2347ac8244d879b0e15246c8503789464f5a786cf0d206e34da824d0491565424e849919315212efe8a78a4b05da291a549cbbf14ea0bb45494bbf85de0bc45df526982c256da930ca4905e22bb2627cc4f0559496e0158019024548f6a9184eea4231acc1d0920f895a57d2902c157096a056cae75203805647fe25b87ca986b06bc0d584ee94ff29fc293852d186947f6a6b8b4f0a4e293a8f5c52b0a522aaa8f3c2f718594766254805aa3a3582cab38ccea383470415651c7819e08d454051c19e6652ca8dec6b30742049c2f84a8186020b9253fca7f0a4a2a0288dd5d715a9445e88d852b222d3b869468ee11ad146ce5aa852d14b945568aa947116bd469652d852d16a5468e2b08e6887130d8c1c44ec58d763b12332d6110c4215143324e4f85e2568a722c63b24bd34ce6998aaf0a3e2b32699c52d0a4234ca24ac5691cd10e3624a838d1c8a0efc7274c43988638e41de900ca343042c990519b9592147c555519385e22ef2697c5211a5d46468f8859ea31b0aac4a9518594be0bc458151678a5614a455751558a56148c52b514f85e20bbc57747d5819e0c043ea514b8d7606328a2c52916a145063c385eca27f2f34091513ba51e548c795512781ea169424890bea24714a4699511d89be167a88dcb490a5a294288bc529149d445605f80d30931444e9499618a217042c17350e5895a468286fd2750a66437c2754bb997720bc45464fd79fae148c2928b489faf3f5c5af50df835e5a8a84bc9df087528b64cd81b9037a28b20f1c0c101a2078a849c2ed05de29ca847c2ef2d1941fe8e88dd8980b447460248c186e6230282fc2f525f5416e31a91e6a0af00b400c8208a09b153488550498a5a346a005c00b0b414116ad78da8a06f14a46b44fff90ba0b3a0abc4b502ad3fde16c931f142e0b427ebc5230a522d3a7d6c0bd25353d3e257868e9e7753f43d44f298ea200ba783c37b00820f8a6b3c3071acd3be60af830905cd359e18480d48b3300642cc4c1f821e0b9a4e3c5770352145243bc87705cd2556a2283f890db1a6428d8549221519961f292d089af1174af1429b8d76036c14d86b70cca181435d8d030bee135c0c683a110da359c5b3486d8cca181426b829b0d7606341d08f2b265a2e022a7c4912195135e14d86650c0a1aec68184d7031a153c5b389551e0d153e332860517160a6c26b86bb031a26ec1d08d030982148c2a78a5f03760b6498f94b92baa1a640158f33260e25142a28ef88a9f0a6c35d8f290319135e14d86b70cca181435d869109ae06345c58b3114be0e8417781bd1376153c5b384ad24b22d5c2738635183d153e0de852725be370c2a286990a971b048958b81105e12d439a8f3b09e1135e35d829b0cca18140c68b8b166225545b386990cca181414d89bb0382446c2a2854925d62e0214dc6bb0536036a0edc88103b60352152c62917390a6e332860516ea1aec0c686b50d32340c2fb908b05362d9c7d684d717010a6e35d8665053606343028b752116209c3df88251a0617dc383952114be2d5c29e848b0a960a9415e949722762e02152cb750d6a3c8415282f51702))) (q (ReplayFast.packedGroup 6 0x2972493c8cb00121a7c35e88270852249c3df86bb05c20ab41038ccf1762328ca4a9353197a325429a8e749763232c004869f0d7a209c35d82e1055a333c10381ff0fe233649a28cd521220d7c65844298d760b845d8811f0d3e232c156910102ba10a25d8c8cb15222ec408f8b65193a3fa65c8862f17393276004869f0d7a2094846869f00124cf435f85450a3a03245bf4bb191962a44004869f0d7a047c64e8b910d760b844658b65015218ec2a186db0db2209c3f88009261650441ad8ec51fd2317415681ff176216e264ec8cb023e2e4400488cb0d3e1af44138b6526a62d525d8c82f0fd2209c3df88cb0d02131464e4a91965e232e00488cb0d760b845488bb116292eee0dd8bbaa47b06e454b49e3825a2bda465d3671196002434f86bd104a42344f18b2b247a499c56f48cb80121a7c35e8825211a4d9c4f1936d247a047c9b388cb00121a7c35e88270f7e1aec6ba82e1292a36dc11d835f1b354d9e004869f26e9232e35d82e111960784a318f569197002434f86bd104e1fc4465936693c7278c51c53678d764d9c4da48cb823e4db4004800d0d761a7c35e882f0fd24dd45c98b8516c2070429189670b1a2d4423783e7023604549c38be7040a232a9bac6bd104e1fc435d9366a6db002434f86bd104e1fc435d8b2b26cf17340ff83e6a0d70bbc8355361a70e232c5f350a78a4e320a660c6270c8637a4a469611198219aa05bc0090d3e1af44188793105a1c1405b80091482429c573535f808e2a7264eca111ad639f40e093111ac5323664683e919394d26a1083b71c7d4cce0969314a63307fc1ad872a932714ac4c9531785de0bb45355315a7f63c4a983c62d21454c1643f823128994a6e94d8aa6a4cf0bbca7c4a97952e070456b4cc3872240424ccc9992a16512c6614e6ba64a499a064ce6b019120f62a1883ca1cb1824a064495a1ca125200dc5b100351eee31787baa1b30d2c86c526581fa499262ac02b18a901c603f80709cdb1a4473652ff8a36526297bc8c711b5239605c88e4887b00cc21e52f38d5e06b296fc6352d49241e29a89068d9b4ffc36652678a7e499a96ac627262908fe315823ea59f10049d652cd802e574a896c1af22594b0e28f937891e3587c478473181c61cc2002c277000931c6b0f92d491eb587c47a4a91acf618bc3138c708e57156c3958bc893332a444cc81c115a14af68049011076640625dbc2f117dd263e4c782f1137d2a2e5db82f115152ed60dd8ff097672ad499f8ac093cf331c54a89e719621534a0e4a89976a0bc45444a87a57a2a1c1788bb2a57b0bb41778a6897834af45e082f115294af617682ef14ed4ae6345844ea4e735648998d62a40f0dc47f452058032029c02795009ceb048c015810b2a5e39d447a51ff83724e7a8f4d1632297013c1c3512ba38a0e3c416512388c2125a88dc1212d654426499932ea1ef12b43a981191271429e17b906aa123340c08c8bd2816f002417b80b720fa29dc83589cca10f42249904ffd99d247127f9c6432a2922de68188b69f37146c2938ac8988b31142918c6699df55ec67743a380560e8c8ff4ecfad8635a2677d5dd1ad5329632188131092424433640b7816e198c7674ca19ab204b45084acb98a22b2c28f8aac98a314842968d309837575c88d852d1a7124ce1b98f9091ab3e5c28c89330f9b13442c1c4b11f21153e9fb8af68a9729441788af488ab481c7fe435d83b214f4085818880d32adc1778ca4801301a45ce854b08aa1a6400486db22960d7408f8b672256209c3df8c1b0a9601a48a5845500122e741ae81d90a7a1bdc68193b70f3a160c95a85690ace124431e88d5118e342a1aec9bb24e61bdc36d8d0314be0d745ba908b025a209c41787bf0e6a4fdc5b38539230a430c0908b570f9a2e047cb8373028e23d40d882ff1f190d7614d86bb01b61a642fb83a10d6648445b3912b104e1efc26284c9093e0d6c3e58f9b06ba00542a74455801201a459882ef14be1a6436d811f16ce44ac41387bf08aa306e99f8b7488ab0a6c03480090d762cc41778a5f05da036c6818ca1026a306a1afd3fb0a5d01a603481650bfe18142a580090db6452c1d8829b162a1a7c628823719de0c3437b86fd215a26d408f87a316a22d848958827104a1efc3e48ff316de04b4250910909b243dc1af845507293fce11d93d516f533be35d80db0536340c6508b6f023e4ae46778b609943046c6504c518c0a152c034853d0012452c57e82ed16561bdc0ec92b5276e18f2034c60500121b6c8a586bb00d21a7c06d8b9118a22d848958827104a1efc846933f098a58445b7849f22453146302829b2296152c35d80db001229641778b2b0dee2e4436d921125722dbc321913310862dec2a2962b1d75152e2a592730a9601a25f1caaf05e22f8a5d3cad105e23032559cbed05e22aca2a5c6bb0a96036a386c17f04c1152e681870d13762e2c8438825105e1df43e487e90a962dd4b2d8b812bb62e9c52f454b8e1a26ec5c59087104e45bc263882f0fd220948468b9d05361a7c8a583b107421acc471854b14be31447f98b808a971acc1d081bb22a615142a5962d16cd3fce9028c31a92e15147f9470d9a0618145c289b5210e2094417877d0f921fa43868b6f2cb62decaed8a59174f0034a4b80c905ea1514618470d8c0a26d45c29087104a) (q (ReplayFast.packedGroup 6 0x30ce7628e4119fe34246198cf10942148c2a694529c6b124c870845d0882027c24d4d539d8a165a671c039023e0c3467181d912a60b6430c818d1cbe411c7bd80370389338e67196670071338e01c811f0c32063476545978926165a51dcfa514760efc1e08e5e947739641e1906693ef345467184791a11086e2a0854306fd00e6a11803883bf3bac0ef821a92bb0cecabf82e68f0725744de4461aafe56c4a1785a484a32114128403980721182128cb3515e22d1c526852d200500e698a82ab007104be8178d53025d00e6128931505b200e4014813f05be27dc2678e350f063a946ff818d085a49c413489e39d663fb47cc8f13048a278a3c1ce3504a24c5401c802d13ee133c26682d9005204fc16f812b21c21b54afb8a3b074e11142f4818d1f32397c789906120e63dec3c18fbc93ef00e4016931505be38d40c6904702663bbc72f4039807211824f6c9f713da11e44f94461a62a0b7c8db4039a62a0aac1288d031f224c54882803905b20b7c35c9162807309440908251262a340c08c910514620b7c0c682d9005e0d1c1ba812b1d4a124c26788ff256a00e40fb82610c7900e609584930dee17bc2308deb1d66430401c8f7aa20b4c5416f91b704a2340c2c1878104a2340c2c19104a6cb14b47195105a62a0b7c128932f09264cca518c2df0c31043e08782ce93ff4414518847713fd46de7628b46809301248db53338c3206347d28e5f0782419a98ad3910c1e41b44ed51cb936626ac4dd95471361441623a847b140d434e267837527723e42864c53f088141b637a8edea0671a2c1ac501f8ade40ca06ccfa31d36403c06c901e9c833b144fc4e27a03240242078e9c983f39042e28e2697ab26b41b389b4838b4fec7898145038a26bc4d68bd51379195e32b8c1ea06733cc80d433d85be1bd419e49e395da278c4d150139ef6397c0a28f129f4b411c81f83c51c913bae8e5936506753b86027913e9c53013c7d84cd3809e0e12140cafd1602291c1408af494770e9c51d90f0995332a47144c779ff63bac1598fa484a3508c128830d19a657b498f8ee12026397c63b89b916322dcc98a81451fe1404e66995ed0c31400e1788c8299a7094471a966519a63b860048b9e9c6b186416f86f527592f5629593da84a3508c1284ac5a08e397c09983c10726419a128ce3517aa09447628ee106fe427429d842d15893b86128800917aa397c82390031d8938d6128800917aa397c71a931f1d8a1a647709047200704cc1e0906724b6492a770c6bd104e1efc1ad937f1dc24fec26496b11e253ec61c2802b024538d61558e349ddf0f0492590669c6b2f54128800920392f565ea825099533ebc1db8fb083bf02fc06781de98eb340c2e145d9849e5852125c24b0b990e361c685d891ff1bdc19688ff1887117c2cf4ac5a60604ac23494d095730eec8364a3b88d24c0a50ec4b109a1255e8018957078a0efc71a49579c7e0f04804432b98860caa3cac6432c0d0cae71f901907764042193cca920250a4e2d785b11f2109461288327168e0944193832b0f2a0b64819861912ae4fec149479586560944193879492bb2c740968b76852740cc1498f13143a04b44ae4a1d95060a0463a4a1596b20fa45c1495d958a0a046ce42939342287451d852b0525255e50a8d5d266631323cad0330f290ce69e29004865709445d0832785be434c16f86f727590a0629583672a664e8a128c25105be2e845b48b77171a2984313828084a34e343138eef04a233fc5518cf11a120a0632193471d3109469c68eef0c4e0c9c7fc832b06720cd436f86e10c86407c94991130502405c8f2907512ba10fc12882e4865743c4ab594db2036405c83a847b15b235bc6cb8c071d320bc462d8535182a4a4c3bc863b12ad0c9e55c8f57064e0cac8644ab985ea2ae4321901f222646bc2359017201e11ec1d98d6f27921a8c99491051091432619e90f1235e4324205538d9dde375c5228aeb1b4e36049c693f6a79328746cb81bb15894eee23a8d4ea1935afca6d833ca02736542aa956c98ef2cbc63b93ba9b3f0ab402690c898f7178c16a4c77973e0b7c37a922f280231ec8a493fb0ca63ba480f8645147a31dc0968d9e9f53404c7d485c720414f1671d83b7201d4eee5979391173d31ee52086f505be452491793fb18f614bc6d153b5a1e2536a801d0191c720f0c80153ad8d9e1ab4309539185be3bbe37a86cf0d5a184c8694ee79dde3b9c3318ed2a71b1efc3f295daa71314e49f584ad0d5e49d41e495f4956f17e42d496bc861f35942908ab6854b0a9418747e18fc21af29c2c5250a3e14b4563538194d614b45eb5247a6e2491a9bdd26722754de652a851d14a14dd63f8916f20c659dc343536d895e232c1a485148f33148428f8aa888a7295c2908b7886874adc837834308a61e6273ac561251e12d473a5367811202149e25319a67e34a297cc089010a099a933d25923ff5654b4e50918b564dfc98c85cc9d9f14c4682928f0ac20584a91859f244e13ba73ad52329c5370e76796c30a3a36a266cd53707c532c6060959e993b36a42908ad098af370c97c9084882f0fa420b4bb193be0f6a548c231124f0baca3c95b0919712bc62b8fcc88530bbc176898c816f232c58c88cb1372232c2148927178202dc5484927919610a449380090d3e1af4418879323fe) (ReplayFast.packedGroup 6 0x279651689e49787390c1db902895730ebc1ed4a31ad5a0f6a4edcc2305e22ba247fcc2505e22baa442cfff0669137e350964e888b0dcc1cc83de887b35d4a4a8db6886b0da46c0442382aa0c021aec6e106660622191ce3f1eb60514776430186020b9a01cd42300710a8e93e84ec85330ab4128c2050039085688d969c81c3159c2d140518c3206341bf96d48073014401c80e100a2276a0efd05d1572398a0e2d13f1b3e31ea070c6f5245d027e249902b038a40fa028c0511a0600e4070809f0dee427c0ef91f50dee07642a185a50b3e03fc2b492f683bf0384028809f1a06342c37b81d90a8616942478487118d027e0708051013e0cbcb33409f813e0b7c0708051031a186416c80391fda18640c68e5f023e059408d82ab2b960e147cc92cd0d660d1c8db821f02563ef4217843d1d65027e16f80e100a2063430c82d9061a3fb41558619031a397c0b28f99053246dc7e98a3b026607dc22e8fbd093610f404f8eb281e74b745e3907281c30144671805101c203cc196832f0a7a065e2d2859f01fe117c24b40f380720144b2e82df0c320c8a070c05119c6014416f811f01c2179451881de81c300e4028811f1a060b7c24981d90a7a1bdc685859f035e117c30c80e10266137c24b80f306ba046c49c84e324ed038602881d905be0b640c68e411d8a3434678917b042a278a028c19704a2014421180e114620c84197832d05be0b6415182370c760a7c861818d086a45748338f7b205e397c7598fbd20c235440c78055006609d420342a3832e094402880e11462340c16f82a30071108e21284228547013c714811906ea2f4c8fa8bc281c310b4b2f405184a228c40cb832f065a0b7c028909f031a411c7bd8e5f01c2015401b8bdb065a3dec190902f031e0a7c11b840126ae0a8cad584451d6652b4839457d94720d9c50942a3886610c49384051832e0b6402891e122f501460cb95c304a215f4190832f065a00e4028843b05ce042c6d2918f069e37e423186b32d9a0ffa028c19701fe57440cb8a3104a215f422e80ff065e0cb416f8039061a2214372841f031a5afc151928f019e0142442c45d032e03fca7a457d86420cbc19682d90072221417282e72522042c2778da51bf245ac21d42519462065c190832f1a060b7c01c8d5306fe37fc267895d1f221b942be834711fe04ac172825304a123fe47f84929aa728c40cb8321065e0cb416f80391aa628ec173810b1b4a06347208ec513ee342455181bb1ee936962d285a30ad21d8a6a9c19706420b6401c80ff2716221617282e704f64a4444284ee942b28545cf4cff8d6643e4afa495d82321cc60908bd28b2f0d1c87744e99eea0eec7b744618256490c51d4437a4ee04ca1c1d1010faa56c2191c49303bd065e155819683bf0dfc67f4197832e0b7c37b81df213a0b6401c838324b610dc191922d12ba12d42b084e9251d10de29d818d0c321bdc186833b0b3e16948ed85690ac210cc028d5b100a10e0e84e853b0dee0b6401c91a3092a5a74ad8842d195e16920efc1970dee0b6401c83832baa077c19186f705b23b3c4ae41df86fe0c3419d8eeb23b640ac0ef438385be18640c681970dee340c16c8039061a468c08c84951cd214e43a9969d17a611848bd83831d4a430402841df8e62165c02382370165065e16f82d9061a10dc19283310c3206340cb8e5f1fda3e6414c91b71fa607dc097917b02125b5c091804f2665065e16f843706620c9436f819705b2077c869818d0c320b9c1728231252238940974bd58c52189c5c9443797aa013c7d88bd5009e0b7c0cb8d03007204641ba843721e2497c5e9842d0c322f0e1d48bc2886f065c5ea8375023200e402782df1a060c3419d91db0c32063492f8bd3086e10b48db812b0752034494b816300a12f5616f8bd5276a18645edca3b236d2f5616f81df0676476c30c818d236e411c7bd8e5f1e2605145ea41df832e00e42568780838b071423a847b16ad07165c58477169d065e5ed81c521e241e4ad082d9245a0c8c16f830d1aa6575474681df20563924750831b207e408c77d8fdd1f5e015403e8275032e0acc8b28b0916162c4c58e90e51629354e5ed81c521e241e41918121023200e468182df17a60e0c7cb895c97b7340c16f80390dc2124c5ed8e8d0c3233fe51d8d5297b712b408c812109a224e41c1c61707060d1c5e1c12b236d278e7b38e4b028a3bf20e2c33b23b60b6418681c52baa3a340ef89e3008e02cc11b902b0b2f3bec7248faf1fba165c7b149e39d1a476c186902b0e633bec7248faf1fba3d8c18d85979f1e09b40a28730838b048408c8039095a340c16f89390c2e07121a4d1cb137107162568493236e0714095918109a107162678a3a80a3397c7898f7b1d663cb40a292528073508c9c880390b2e278c08f81c500a20e14013802b06960d24487860e86932f6c2cb81c500a200e44f1811f070a0d241a3834b12a61864720812b2dae2f0a5edc03919fe278c4a993fb2a7e05ec88c9666978733b46d28bc317b5278e15581c5855a00e408f8619263e33fc0c68e5f1f3200d418693fb038a3dec19681830332278a67fc5970072338e08f837e986739c46fe8e86930f153459e45978c3200e408f8ce30dee261c51d8ec50b2e4e1c00649878072047c67186f70c321b7c3708e35026611bc61982d9130d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3431a852520ea11644e2898d14c629b437e812d0a9a1e8c26c84dd09520e524e2d1c5105e1fa44e2854d2bb6470c4e749c5938a3b245fe47af8d321a4435e8827105e1fa43d789cb1402582452c4a0194022aacaed8d269397565c69b8ba726dd1ebe60689cb14e6576c5fc454b848e1ebc553800d0a951ebe1238fd715fa490c178800d14b110665059046848f0fb46a08a5b154e152c1238eb516ad091e2a591c5104e1fc46a08419048e2b3c2df44198a522aca123c54b238a209c3d78d412486091c20c8acf86d22ace75a8b668833106423785e48a9747144138699222e490c719854b0b16293a553caf306de2bd252dcafd1a82340c52d885f156636446414a5b8ce2340c6a08a5b10bf00e442f85e50f3a0bd422f84911a16108c97b4a5ba38a209c3df86991b22320c5e382f10d823d547088aa6939b0da42df46718d76036c5678bdd023e47f46a091c5248620b438289cd05e2296452b8a4f14b646e41218671230927368e2882f0fd22094846882722de268c57d8a4715fa2bfca0e89cd0a9214cc57c49cd90de583c1ad92751822273453b95db17f52f7656783ed8a720fb2567c6bb01b63d7c34c8bdd271635048e288270d224e34851800d159d4e36579858b15e94e2e8e2882d0e0a2e3c5a8939517253d7e6a091c5104e20b43828f5f271a4e449a98b5727162d4a9c8cb6327162d9a9c6cb8f17264e2ea4082bb2bf93d7e8e28829104e350434891171906152c8c28f5f2ae24de6527962915e53d7e7af8a58a58f231c963444f81824a4c227485d90ba534c2cf4c43988616929b7c6391905038654d80e0a6af4f7c44085e4a6674d2caa493b12665101e35b810e80ab09e402a80e5031e101a712c2fd2696389408753498aee0fe49685333a9ba0b3a98bc3d10b354c5623d886c9abf357c75b8d62a5af06a406a45bd85ce32bc18082f5110216f4a4f4d559aaa0b9a966c0c1217d4b1e97b8d0aa57b08cc74752979102168a940d3b12ca90f06a3183c0a3674694b0791b2a4a71524a0e52438d32471435f882724863e24b5a524395fa18e45a85229822a081400e890103162f228fac0bd2d21472e57d852315e946a68b190f893871a744e148ad810a22b27f4c8bd08852f565ea8fe8a31f174c09348ad99f222b266cc06f19b1460603794f7087545ce044808501720314b44515d80de46fc13051199d8a508a514d11524dd08ae8d4822a941328a41f48a08a21b29845ac808f160944164dd84791355320647a8371190136e617795409a8b35146dc83e91bc12fd65fa85cca1f3438c94050f196562c845948003164543963608db49a6b352431a8dda959f296452b8a510006293a558cd35159e147c5584d358a5a148469a4f53a7a224cc7cb4a079ea6281c509858b1471435e319862f15f9434e5808b89214629726ccd3f71b3143068b982aca14f0a7419690a19102169268fc6351a3d30f631a862f187941fe15682051f2141d685396250a4a29a25efcb6717be2dd2833d3790a4214ac5ae4ec581ea3b148654bdd970a2d3c5af8bdd0b152a9e564858b154d3e6e6c58d6527ee2b3264ecf9b193935be6b783691a7941862a196baa08f24dcaa240ef83ba03ec0778260a06b0a545fc48178c66205a819c57f21ad320631d8d0305ca23d4a47822f117a320241dc83b0c5251a2220d43b088140be57085271b99206e40d87849aa74044804934925792aa6147952c92c7354c6d9436392c658ea142c363050910d621a8d4e88ef11ec23b8aa885230da414849ffab4254dc2d2439d87c60e7424c49ed93fe27b2814cdeb01a25a62811c04702453ffe2d392d69fa715141134fbd8b6652da087c10f05cd343608c8121005e458c3e6420ba64e082c6fa48438382210a5f4cf8b08710c3e187852b0a3a2b32535ca6b0a5614845f44bb1976210e2665c5830d1d29ae535851d14dd2f16b628daf0a3a35b20b9c1b902e5210e0dc8a7088b311642a8884295b318d436e49eb999627ac0e08ad8812f343404b8bc49f63249c0fd8dfa9c631a4c7184c85a31e4b4464284e3263937eeadb8fa52b61001670c8f471efa3cf47b68f631bf60edc00240979a1a025a4f5c9eb19962a627d7c37726dd3e96067823528f13e3e948932103560b9a40bc2ed102d3cb6494850526413c4e054837103293bf696391929ddf14b404790a09dd7492c0994a4593c62912765cc3328ee09140354a459486190c5224a338b0601847c849a1946626821e0cf631ee20f0470c4ec589221692759d37103ba1692750c12118452f0e5e19022947b418ca498a3c9d1b078ca6d4e878c5e18dc53c4e718886390ea8884409c8349f487496ac9c6b034ca7f49d3aa7e274a6fed4c1298d354e83f8dd91bb650246e345eb8b5e40cc2f546898d161a241ac4c25984a34b46f14d51a36a0f725f6c5a90b75025e1778a7a80e7025c0394bd797da18d431b8bd6812f025c81f83b9206934b631786351a9d346e886826286c734b41b18d7697db2fb431c8d1a86c70d8c1b38d449a5b0d941b38d2093ef41d44fb4a89a62e2a22506c6930d2a2832686c2f105da2a62665c1bb0372332a63dc62f18c13096318862f1a89308e43f9108946728cc0de89ea97cb2a749904bdb8de61b3a5e9d6750c6218d451c498f8a4e34b2214c429131d274e5f285f313a52f1e948922905cd) (ReplayFast.packedGroup 6 0x47123d7d69d1ffe509a2dbc7af024204646818d430ed216dc14d87df1905217e64a8ce9192d1f463e88aac8fbf0a6c8e28825211a209c8b78a4f0a4246cc35a87871e9e2d323d7c7691a861eba3e8cce9155d1ebe14d9117190516de2db91fd0f5d16de3e887af0ed20a6c8e288270fe2147c296863514aa1f7c43785b70b4e3d3c35a91a48fbf0d6c00347d18fa21da23d7c7af0ed11f4688b87af8c6a1ea614d8c828f4721bc14d8a0505362b8c8e286b5104e4d0c7a747998a5a4efa3bbc60516ad1da605a80b68e6b264c4fd89948e4716a4aec470da70214a42958a688dfb0edcb134671a70a4a6a332c533119519460d580108c9f16c4b18464d8a361e62030c4b100c108e631682388b7b12b486f459d8c62383a2c5c2ef25e115c63138650803f18bc00f454b804e3b5a26ecd031cf910f629587de864b14843e842f38a7e2392139c30d145906de04481b684c71a8cb3441ed8a524b7a0dfc0e9128506d62d592c283230b8c9e74169855a0b94190843c816b00240df80b50072047c6a191c5104a4234413916f0fe24c7c34c81b5055a340c08d84a9022a0644131822503ee08c401781ed256e41bc8318ce92c1e0f9431f835b02d224dc1cd86890be907b668b8d03238a209c3df869903da24dc49f859c84c70ab417282eb06421c320f6c147238a209c3df81ed0ae234720f6d1c5104a423441687050d32162c6af8d6b1bfa22320c8c4231a0600e429e86f726ae429c17f8d0a816b06fc05a91c5104e1fc401c8699036a1aec6818263023204840f6819119d2306c19282730f0e0bcc548858312663e441cd835907f60344ad882e705ea1374a4f42f3836a06fc13186bb016a07b48e288270fe20c9417980388a0b24a42bb42f38a663e5c7a9936d06e608c40af934919620982139c1b5016a098c35d81ed1a06350c01c861105e609ca26ec7a90a9244cc6c942f3a38a209c3f882f2864b1aec0f68d031a8600e498f92110c220bcc139ca91126609cc3e642f3a63e2f1c15680391f2e3d4c1ad8231147a50fc8ae901283db048468182ad00724c7c1978321237e0b9c172825303ee08c48fd9305126656c4068939d07c60f6c8758610832306d40df82630242046468180b51a86471441787e9104a4234413916f0fe200e498f8325065a418cb07835b072a1e1c0c88927152210646654191836a06fc13181211a06046498f80b5238a209c3f883251a8645bc412908d105e1fa4196960f072a1e1c831835b0b9a34ec64184c7178e1d0401c8237061a12bc2998f4f083209841728a8105d64574046959f05ea053c06080d71f5a527c8ac93490a1e193c326834f07ca1ddc95b81ed04521da48c382f30e4606440b844199a06089411892b71f220f941cd8688872b368463c8dd1147e2ed4572432d9baa2b9c52095db1b450c9601c931f0d7612b49088611173a418c1ad84d104e733643944263a38a1a6405a832519d205ae5c48b5500062d920b4cdd11bfa000c6a441479baa352c0018d7c816b06d40a3829f051e1bdc6a1931f0d320ab41968321178e567c17382e509ba042c1298e57256a56c4282877902d202d423785a282d3471441287c9104e1efc34c816904e61b047cd41699b4a13bc7f78c2a828f1bdc0da81470a72152a0a3d31f036a2f1c68182ad0dee350c8e2882f0e6a209c3df80390d3210f4117841919d2459c64182630dc609641ca91671766051c2c59318828f28446248ca1028e06c40b5816906760b8c732459da4e6162c2b8d4951a6110660da843d055a4714413931f04c61b8c20c443d84c24d7c17544199d0a340c37b8039045e2f7c1cacecf08b2167c85081af0675098e68182ad0072098c134822f008e2a742de43258d322d9c2c58b5684e7281c6258d65049a356a123c6430ae106fe004931f16a206fc123811f0072471441687051a860c948e2882f0fd22094846882d0e0a209c8b7859d2c1e0e5475b8a391bb650749088272872b2094846882722de1a6435d8dcb2726371c994921105ea411417282250cc9091e0df81b5048e3c348e28825211a20b4382882722de1efc68184a9087a350c1ca8eb72c1e35a420c8962872b209c3df8d73292a36d2123cf0d007247144168705055a350c5e38247064b2b4456f8eb715b9091e8e2882f0fd22094846882722de1efc2ce960f064a0b9c54e80470ce20a3c197967d048d0c968e288270f7e0bd4192948d048f091c1ca4671a38a20b4382882722de1efc13482610dbe08941ca82471d6e1d34a0a8d68848f372c51c82471bb6507435983a1096a59622cecdc91bbe3b2451b41bf8dee06d40df8539023e152e4ff84dd807204841568d031d4200b4548823111ea0c8413041bf837e4f7c42f44a981921674a4b41bf836a350c15691c5104e1efc37b81bf1b222094846882d0e0a08dc18683951d9e091c46988d719810e561ca865108b355fc65743958d3235d43608db6848f4a846ba41bf8d3235cc56e8d991d9e43920dad31f001219c412380390a96047c90887af0d321a448e28827072a18dc22c90a3149e471441386910c6e428c41287c9076217042928c8313164984529888b1fe206fc0968ef30a9a30b40da89c309ba09e48ec4459969e4d9452b4395a38a20bc3f48039023e484457d8395138229a4aed8bd8872b471441787e9104a1f2401c83b10b82)) (q (ReplayFast.packedGroup 6 0x4714413882d104a45bc84682150c760dac314937f071e0d6c01c84270a7e046492c8c5d0242488c126960f124e2a441ca8f9110fe10643c3927d28760d62213c007042a0dac8e288270d324dfc1ad882d0c760e3c3df8427049a427421e8d651426494c6b6443da92a2e02213c007042a0dac8e2882d0c760e3c52f436b842a471441787e9000e00e452e9223084e49641bb824d21622e241b585492266507450d436b944a576c6c4424d9a0600e431d836b0499109e2138699087a114c6b192531421114eb3c8b7e887b36b43608d6a884f340c01c863b0a6a0dacb63929506f2320417a949f0a8a54bc091436b9a0600e4242848d118e523c7a8424dad8e4a5210ad1c5049a085434c8ce91605093658082158072085423991c5104e1fc400382f11c6605b4290824d0b5617340df8b67264a2e02126d1c5104e11cc34990d3042a47144138e330a3211cc01c80070dee122c12685a5264a4dc422c8c4e849b471441382f102da2d920dfc699037d08568e28a5d0d3233a452f41bf8c8608e20a3c4530a4e56ca003c1470eee02dc07781ff049a1b648dc86db00720ec410a8207040a051c0038699238a4294413882f0b4e1a042d587f10fd224f449d8d391876351c2df893f1a5230b4779854d05f20bec2c28587037e11c2126c0ef03fe001c6a1824d277d0cb61ad8bec842b051c3bb8147000e0852126c0ef03fe51b460d4215949e47f457996b92005051e00480ef06d6081c10281ff0c6a001c8dc8699238a21a4413882f0b4e1a0434185ab0fe21fa42df835b028e2974681824d042a24fc19691c312ce15340dd8a1a842b1aec6f2821508f221b46dd424d840a081c681887f0d1e07fc8e288270fe216fc1ad88250f9220b438286992372373c6348a2f1baa24fc6c98709025a093417a84d909b636b447a82e50dd20e2ca9e86890bb208bc33582ab23ca11bc77343ed8a9a2aea0a3c0ef03fe18d48e288270fe216fc1b4882f0fd2001c34c88690b56169c1b58207040a46e44a781471af235ac49f8d590a9a470a1b5c0ef000e07fc31a86910d32471443488270b56434a10ac5331e9e49d435c4007800e1ddc10a80b685730d9c42d4215807203bc10a8205040e109c00380ef03fe350c34c90a50d0216ac68e843d155908561f680070d22471441482150db64de45f1421581de07fc6a09117277d001e05b8009042a1a7c01c863501de07fc8dc88690d7a169c34185ab104e1fc42df835b06d20dac9df8007040a081c15c84279a06308a15cc207040a20943be869f1af2253c49f92731cae095c17282f519420ae2003c7d5220256c40038bb715690dae8b380071595085601c80ef03fe0854102820706d50e0e015854a86d718d434c91c510d2209c2d587f1121a16fc61183691891085631e8e57070507b69a08f770fdd03be0778b51038707b405a80ef1a86070c36d8d030d3202dc00486bd104e20943df916f211a0dac1778abf15ba3d54899960f02320484564821515b50dae00486990d7a2094846882722de1efc05b8d03195a333c21391332c1e04640908cb9199a0856b64890e83db03bc94580b5016e0a6c6a18c828387070c0f6821501de02d405b836b0012046464182ef1a062b748e28731104e2094b378ada86d734bc9bd9596842b03bc6c881ed0012070c64182ef14b107b600481c301de1b6431286d70c56350456e91c5104e20c451b87410f2606e443d8aa902f1070e05a8b2b01df03bc2db80b50ed20a6c0e182ef238a1a643e841c38d32217c8e240ef816a1da42db821501de07b408c81211196340c26082ef0db61b6414d8699238a209c412916f211a1dd41d881c3093a33a49bf960f06d62b0c899888d158e16f4569449d8d322b0456a899d0939070e6818ea11522070c3d147758ed216dc14d91c501de0bbc41387f10d32297467487751541232e68182ef05da1b6c36c8bc114da422c8998827104a29bc8b7908d095e583c4878a9283db16dc4a180ef816a1da414d85b7042a03bc4f381ed0982232c1d88d030242046436d86d90d324714674937f104e20941b5916f211a583c6599133111a331465b85bd895e243a077c8cb1a0616dc3b481ed0242085414d80b50a723a8401685bd152208c447a8ef91f2e346c07783070dbe42822dec6db17822a2c6ee85ab226654d40e18bb886cb1a647fe41ed8b6e1da436c829b016a471446b8827105a16ac0f687f122de1c14831824700d108562db8769055a0a6c47282ef12c612b408c81211a06243c940821506ca29742de835b140916f635b85bc86cb509c681812118464dec0fd8926842b02d43b4829b0b6e1aec47289631a06046409084ad121e1adc36c82150c2a078488d899306ca21bc1398f66932716dc47282ef1499258e2db88e512870bbc3b4829b016a250c0f68699238a33a4034494386de2ad2472c7690d6e0ab414d80b511ca250c08c8d030e624a045978a0506b616f67cb8d5523b616f24a1c8e50b6e1da414d80b5238a209c41688d726a61c1464f8eb700d123963b486b70b6e1b6414d80b511ca12b408c81212d3a0d6c43788b7140a3352472c769053602d489d8927044a235c0f68c8d183a47120f6c36903da19f49bf48d786de328a465c769053602d45978a0506ca2c7a446c825211a209c8b7854d226646ecac287ab05ea4d3c95b47dfad3e) (q (ReplayFast.packedGroup 6 0x28f48158efb1c92041c7ee4727a84600e4a5d89f10bba174c1d387272051077615595d500720b8403c942327f61ab44f989d5025e123c1508af11f4a57440ee8ecb135127ce01c82e12baa1b244f8940324c6464c4f990c3046927ce01c807905c21ab4ae593fb043527c62988f2d0b4655fc68743c183c20f024f7c0d323d92776a5d8a1b21c210ea4ead5cb043522b606280b901120a9c45640799a0601e24c8c9f3132227bc4ea89dd13e20bdc76c4a3d9ec63db41db8e1889fb16ec27e421fa88a41e210dc9a916122ce4815812d1df502ce5268b0923d62c7a03cc079043e1b5466b861300720b84059821b023e572c1bf86c50dca10b409540b3843600e417093fb023e572c1bf86c50dca42b496080b31351087e10f80788c172eb406791ce843f184ca11821f0c022b1210fc21f00720b849fd8d130c16137432992dd0ade296a305d423023e04bc3098b45135240ac30589e2843f26a401c82a127f602ce5788613168a2c2458f8b390c160a54b604079855628f403c80b2825f1bcc84f40798daa335c309803905c24fec71484cf02563a9454f812f043e01e4249926f085a09a210fc6d50c26335c095860100721bcc989859f1c8a117c6ff8197043e557a097c6d50c26335c0958e29099e18041508aa100f25b5c110830b025d2a8615086d50c26335c09586010de64c4c2cf842d08be37fc24b821f843e1c940974a9f83c22a6c85c842d242d28f601c8a4d168a26a45848b1f16820bbc0dc82f722ed28e6172827f232528be4c5852b1359214e349869516c11806300860b17311e86589812d16d902ce309803905c2508c059885324b60eac09987a10de6194c96e8a3c8f43508c309925b075604cc67580390f4219fc51790c322523cb4679865325ba41c2517c039145d1e866758039213e1e84517cd43149a2d145848b1f16820bbc6304853816600e41708f9710a61b843628a911a19214e7cb80b328460aac309803905c21b2c722868b265e07842b78493145e33cc51c40b3a8460aac309803905c2214c7cb80b30d16564c888813303c233cc2b78a39a8c62a7a429d4230c26496c1d5813319d6214c4228a4d168a2cdc5848b1f168214ac63040b380720a84a1182ab02424cbc7cb84d10a7e15bc0598493145e28e45784a9f9eca3cd470d93af1efd2a065e8800c94df5114a6d4a6d801a57cc7d295b702f64644a014a5b99e641c251ec1e11479290608595b6947b518c7be4a3999e633da517ca3b29761b1cac94a2d8d4a13f2512d5b12641286e8b08cf51b89079e5a28b1f03ce2bc2439cb07025a2c92411c82310e51c263458708942743641ed472788da1c9a508c29b22b1282e57e82951725281e7a28f751f06198c7a544579a8a115a502c6b10faa046443682ac8c9f08c432749fb88ca15d203cc0bf01a6126c0398079025527de9d88c8705c90fb62a483ec88ef2a7c23b8ad693cf152497649d1a1c619322fdc5350bf5273ea4e931093971adc6d849c58a7242824e1d31d13be0eac1a8850e93831ac45ed47fb8ff6187a4cac5ad2781264e1ad92fe931f1514a0c496783722af24b1c0db0c225b6c1508942929f2ccc1778a609287194c6f38ff4927f26f45c68a612bb62dda48ec69320b5243617e88e5a6661ad47f1482ba70e2f9c1ad83e51a0d1f5641587d511af081415648cb91962d7c28e8b789197146c64748c18c36348c96a42198d624f8c156893705321a3c780835506960e6c10c80431aa217aa446c54d0d46549495d91ac9057217c415486d9912456c9d082d3019e04f242fc2ad023604549068c88905757543eac7d5190e3c0c64447d585a60b44ab480108fa3390c24947a3a64e2d8a3cbc9ab06d226b20f6c64b0db207b49a88bf484eb1b642fc93410c8a4c9c6fa87ef0fe209d48468813299e19ac336855322c91ddeaaa86b71c491dd62fc869e8ce30a141bf8671092640fa3b4d43b07f91d5e60a89d1037629ea398c37117911c263468f00836706cc48e46838d2618bc34140e781ce58ba35cc53518ad1a7e32293ca8d071a9c32286828d1346ac3dd46838a9a47ca338c9f71bae4eec68a464da752346a2dec53f17d243222dbd3850b6d16ee4c58521136116de338864d131d16165919495164d152e060848d157106163cb818484bb18ec12e80ee8a0f02240428264893b03e422144718d6a52e46cf810d2ab617543474459814e0de40ca44538d6e0ab4102925b1b3e25148ad82d4887b085c644442785fa0b4220cc8c10ead0cce2dd85bf0b5218bc69a416b81ba02da052c543014a522206ec009000e037405a918d000e047c06e80b503fe471441387f10b9a05aa06ec007084e471441787e9104e1fc49118039023e037420c81b1215a0ccc0cc940703fe081410380890b9a0074015837126c22f2423783f319de16345c44419a44602a42a180390312021c948841905320dc41cc8bc91bf213ba06ec039015218ec11b854307620c340b2843d294a114c372833124f24a8c74d8e3b1fb203747fc4453815208dc0b2841927f638ec74d953f105510f620c901c884f001c01c84270dee07649db4427801a001a06ec26f01b9106631d854324e20aac0cc43958dbe0cea1c7c0f922a10dae06a88bd2c6d001e05b8009000d09361f29564842b122c29d83771d764cbc2d2850722c210ea003c0070d32) (ReplayFast.packedGroup 6 0x12a414180dd22aa05742fd831b0a3248648aa8fd7239612a4706879f039e48b40ea894901a60a7490d9407045a27761f9801c929325244438be6850745547eb91cb0bf627cc62280090d321af4412908d02ba38348aa815d245a30c40eac4a922aa073c0ea8fd7239618ec28c851321560fc493c92a3066203542f98283280d266e32990208bf717ec8e548cb85be41b22fdcfd7095217ec46544a9a2aa266c4ee89e5141a33f42548d16941b266c4ee863b1c124552505cbc5225633ba4f9cd770a4637324f2d155001233f431d8e0893bb00348aa49d5855e02da4cfc29b293d266e8e588cb22aa3f5c28c921909ba045435896cb05b60814480829907e62f222f8c5ed0be211ac8f147d58d620b6c91787d4897f12fc4cf427384e627924c8c6272781066e0cd919891cb1ba489742498c664d749a88248814b18ec45e80a526c1215645e8be68f9f06ec4e744238bca1e7422f84228ccf0bf49a586670d6e0b6498f93b10bb22212333d34b05fa0b649d882d0884700e42118491258d130e5c28b6f0a9a2e4c2618a59136a199c8a944c397262e145b784c30ccf1f8c846899089872e4c5c28b6f098626445ca8b6f10aa212a261cb93170a2dbc2a684c323862d42261cb8516de15343338b3f0f9e2d8447286f517262cac23d8991109e1fa426189b493234a945c848e58c7649fa3e7c667167e1f3c5c8884f254a2e4a333cb93015218ec5c88e6b254a2d843338848915b0bdc584487389ce13bc25c922687ef142c1fb4845a7d6420c2458362903706ec293858c89d313a440d83bd0772385a40dcf6b078a3852213c4f30add059e0b38e9c880f0bf420384268ec7047443f461585fa0b64472441d8a7a4a3c2b0841d0b3503ce329861501e51d7e16d80788e6f07fc05a473580125162393c627001259f234fc72524b91a265058b2a89d313a470e467f963e5174526467780720b82082c26d020915f636f956e856306c4158457989da13bc25a90f284e7266c13981bb198912fe54b81bb247a3322244d3cd09d5121e60681bd1779113e681890e886f0a6c9df4433886e28ea083c107076a0f0c70a43c18c5e206a18dcc4d0a4631b2188c6290d2638b4b5487dd06b607fc400872a854f1a24a67421b8a462f84ab141a587421accafa41878ac214c40d2414d8d5a2f6a0a4c13f0282005405e90ca819b511491094a70cb5001636480790c1a0b7c1558005217e0f3c1ea80bf044201048ca8065076248843929321153a057424381812cce1b940c386251a2e15f40668149161a0bdc5914149a67e032c3e38737029a05241888872800b4fec15586c90d8e01e430682df054e086cb338005030f26dc4dd89b5135a26bca7089aa800b599c8f483c12326113c0068d1302360454af782310ca63904002818704b21b92002c06b28ee05941348c33000a4f3c3af82e31c01086e10d9155136e26cc4dd89b5135a26bc32293470d05086e92d95d508660784af785f70762518c244821b08de123425f95d106363b0c765867686372dbcb68831a897f18ec6e990c28437086c4ef83c92d5a10ec068804717c9086e10d83da891315f4a3b806b1c323b0c79e80e3025a3c2458a8b0d16362adc5854433854227bcb56843322523ef2153c6c905be01e4153853d1a26500c2cf848912522ea42bc42a785be340c15586c90d8e01e430685f724b6575433f846f091654dc24885b5054e12fc3938bd30e6a10a450689b70d3e26ea393c2df00f2124415385b5091654dc23793fb055618342fb8d4310a6445c5df8ecb15fe1a7c581431b961e2c9417b831a897f09842d9822f179a1a3c7c684be8cff27c4145821babaa496c10d42a7854249ec76882a68b6b02ec687457d96962d6c5b88b6f156e2dd2243c53d1d89113e15089ef215a5ab4219d1e914520f6a1e0c0d3222a28c218dcb7109be2dd2145c3db0b3611a4b564281932e286210dc5b31dc1065e21985a4826706e44d440b39476135c099409f95ee2c9414a8b7480f302cc01c82e100f21ab404f86cb0dc21bcc67d89370d1e0a2caf795f8813f00e4170807901664fec15586c9032e027a0eed6670925065e01c95ee813f086c08f86ad2b96065cb33809e832f047c35695cb284614f41408197090e42b40ee41978d5a508c08f95cb0a7a065c140d4bb19ca166a10dc11f0d5a572c59f883d04350776536802d0b6207f48f193f0832f135c5e8863d0d5a00e48b989370d1e17d4227912281670aac01c88ad0165041e7b083bd1c2502ce01c82e100f21ab405986cb0dc2041c1498d0d1e9e00b4afc81f7124d041e155807900720b8435686cb0de6508c92d95cb020e3bac51d410783c2508c9fd899120262cfca3185b4816700e4170807901661ab408c81210f0e1a3c7a78039124e421c0fb80d10ef24ae2059c03905c201e4a1186ad24b6572c08381e101660f049259463147902ce01c81e100f20b8435695cb0d92508c9fd8ceb132219fc10d8197108a02ca0cbc039218644a47968cf31ef239740a28f10820f00e4170807905564fec36481dd0d5a572caea85f7284600e4083853b025e1b941508fa513ba10ccadb857f2d32498c2a285090d1e169c1408cf906363b2c112857d137233444d24107ab96496ca1180390e4e492ca17932102161d8c814926508be14240cb84970d1e1c942ea8bc31952)))) (q (q (ReplayFast.packedGroup 6 0x3ba0e2c63b0332408c134405b80b65b6a0a8cb3b168e4cb459b405b8d124b8441387bf0b0a016c14a9507170214745b3405b95f2525457a4059806e19dc15782ab00a3508c9408031031a185c01c805100b22e5c5cc8365171d016601c80310c2e06340288bd50ca61a6c35e8827104a45bc846834f1f3a0164b078b4280b31a6c35e882d0ffe3fd47318fbf04da00d410686fd10dd014632989631bce250c11b8f9d1cc63efc082875b272d00dea118039055a0134028803700b23e3c02d8a9d1a1e18640c6913902ce0c8c4c5405b80b20ab402881f3009a340c7c8805b0706043e01c8f8f0c32063477680b70f05016e028803900b200dc11280b7170629845ca8b9f1bce253c29092e480b300dc156805103e6340c02c8d9f021203c47c8405981f600dc156805103e60134a1180311a0627dc2e086b50b320b4c7c882e308e2071489f85e1031a44e492a90211fb638fc74e8eed201240446a98f2704e2038c03e83410326016a01bc2ad00a207cca1180311a06059408f8115003a016407880372afe060c17380fb0596240493e83391e4a3a6c71d8ee908a2054207dd55b0c1d03c615681f31a06017c0788df70d6e185c0c6890124fa354c329840f168103c6328810e80bf27dc16482cd1bee21da01bc2af055a07cca118d0300be27dc35a8df712020b4c01b82e31e4a3d5c71d8ee90af6071a02fc2af18a50166156805103e601340b294230072344c7c78619031a082489c8e3f1d3a0c8c11b884680a30ab40269423006200e4a3c82eb124e3e1cabf8165023e014402c8f8f0c3206341918e3f1d3a4ff44234059855a00c415780558c3206349068fc71fb63a7402f848080a300c4a0380508063340c01c80f7054247744f78031055a013412d824f040a0b941758a390c3206346b3810b0e423a7406b802f20320cfc02a80592b62059408f837f2012389c4ab82850e3e4cb46704059855a013468182050216057478294b90ca63214810832b25b90156175810b055a081402693612972241c4934031855600e41508d0323ba27bc33b88db01e200c40c6861905ca0af416082eb017e1c8407b82670216196402a811f024256c412e91411bce321413b4055807227bc68191dd0cee236c05f82a101e2196401882670c760bac085818d0c320b9415f82bd058203ec39080f706fe27e402a80ef023628248a0838d08c20ea202ac37f050a2912018c61900720a84129824f00b20b9c085818d13de340c8ee867711b602fc32c823101e203ec390823701ee19c40ef837f058a007401783f901de00c41429041204a3d9c7518e4b2096015481e42c59a0600e4150825300b20b9c08589ef0cee1c848ee88db01e208c433881df06fe063405f865901ee006492d949707f6118450482c513ee49f42f54a0993f24b7435a914088c3006423049f986fe40ac82541df80720a844f787211a06477446d80f104a6093c118810b0ce2063405f865901f603dc08f85831f2256c4077935b23f632145cd8de727621be4b4581df13f119c66818a330ce200649b0925a8ce3334cae34059807227bc68191dd0cee236c05f82a10cb2093c118825301e203ec06b8721055e0b0415e82bf05c618640c68039054208dc4f780f700b2296c2f685ef0b5e24dc1d38f911c52571c07783f90ce20a14947903d13c6282252dc0f7069e3cc47ce8e631e2e00d477a427783be2d1a02cce1d1e6e01647448f831e363dd479f8ec700fa11340c9939704ee2e9246dcd6711b51c864f791dd01fe49bc390959a946300e485c86f929b6124c85581e2893b00fc03b8cd709391c26a1a931f05b2257443f81f10e11252e1788a30801f1eec3f888130fde4234317864528fa5814a67800f267619b2408c66d129620422ffc6450bfe5802521cf6f1ece0edc70e4a3d90924a920e1c401038527e64fc8aa303724cc46454a099412290a0b3cf2702ce3d6a3fdc5ad0c561fec2e74a318a5a18e43c24a27805249a250dc0611e5128367168b9e94174aac7028446938f08bc052431b8c86150c31d831a92e7153451348d791ae3a82174c22f05fe0ba22dec00926fd02aea8080ab2a1a16f23f0c6b12d09174634d87e10ba11eae5d08a5f25ce06f45c5469d89ce50ec90d44e7a4fa139a1a7c34f23f100de03a81d5055600dc23789731672407c3d5869d2116209c3df933f209a2d7a4b9ce3b200a0ce41e1839324960d44875901c8f5700e459c8cf11a12322c0949337037a0bd44b940378556401471d8037202e52ac3d58b4692e7525c55147aba03e13cc59c81d52116209c3df933f16be1eac2a690152a2e406a3b5d29128265a5428845c5a1e613ba231c023005225ca207cfa30b8a3ea21a7c6450c862e5a0b1c9c70add044e1a7846321c243bc089876b2d9a058a089c34f08c643bc8708113297e13aa049c449081e0ecc04949f3a2fe168a39dc46d01a9120630c818d1f4d061692b803b081e061206fc0391c3d024e06f848101251c7e207871e88a3114439d49e5825a29f2228c71108a1267e0b182e691831a4c317881c8953457c9ad915a863716ac054926b08de2302141c4dd292e032417a8545133d07568aa81d5046e0032116c6a905ee1914a2f41d59fae17ec8e5863b03aa08b47e18dc30536282a116d15503aa3ae425441d583aa12a42fd8fc301ba370a0eac5192432) (q (ReplayFast.packedGroup 6 0x4c845b381d11d7e04cc170419382f22dd4298830d14be0bbc9cf87010f161e342a287bf10524fdc8458b6717423f34379815f2d3105e618682af0ac24bac0cf8167816e2e820a9c2f70d4a1a5426088e711c62e2c0ea81c12942201c5ba85450a922e0425a815325d6297c6dc82ef273e13240f2878b0f2210343a087e90d722d5a0a9c2f70d4a201c2a985510f7a1f1c3df908d0f261f94a76831d280a1634138941682a312d43798531033e1074b394133829a2cc417b82af0982134c250812d21b61dec2aa8b8b170214c43b5813317321ab416e80af00f22e4c1b395cb1dc904ce09684a1029a2cc417b86a502661ef4846877d0f920ad4a764133829a2cc409682f70ef62e2c3798132829b0abc4eb803905be232c5ba93fb1732430409686ab029a12843e187bd0fea1f2426c84db0a8a15345c590f521063b342fb8b570b9255cc5c9414d93ae2dd437a8133a7ee297c5c99521107a2d5a087c6af055e043c5c5938905ba2d9c099834f29d904ce16e8b990d5e44442fb8b9305ee212442887f10f260d345ab853b091641dc0d8937d069e2e74581863b26e9043e4dd82f7055e043c89b945d109e297c3f4811f2c462d9a087c9bb17261a4c2a28549170212d4b6692910a224e6c29b8b571a8621d452f410385ee4cda07dc5672b7259aa057d1b700722c7c59f80af03fe2d140878b09115a1a94081807901f64fac2fb8e23168503ee07d810f020601e408f89a916121a9401c8b1f115a2cf40ea81c1029a201a081c0fb020626a40878b090d4a00e458f88ad01f613040998b3d03aa0704a508807167205362a2854925d62cea099d1b7015e07fc5a28b3f00722c7c08788ad264e05345a0410f968a02bc0ff8b3f01f646dc45f86b1023e0b6c59b820b023604545a0890f093e043c42f9229166a14a40d98b42821f46dc16d80af01f607fc59f8b450d62082c5a088bf02360454487811f166e26a401c8b1f25ce12d459e8b3b0382273a02fc2d105a607c402f8c70815f2d148db96cb015e2bc40878b35167e2c2401c8b1f01f62d0cb2b8643109245bc34384dd10f1043e0578af101f646dcb658b090d4a00e458f88ad167e156c1128ff3168502be8db96cb161200e458f82ed052a02bc5a14103823e2cda07dc103161203ecb6591b6820700e458f8a4d021e2cf40de91b70d4a0bdc0998b3702a22ce435784ad020619fc9cf8db90a8a1e3433c848882a329340878b3d00722c7c4c3945c826700e458f8a4d021e2cf40de85270d2a040c827410f935203ec087813300f20ab2087c10f166e14e48db8039149a2c7c0dc86f305de1254b4c85450e024534584410f8072293458f81b9236e1bcc17786950a56043c59c819f167604cc584939f209e1e2c31287410f7e1b940bc88590a76104459a413393ea46da087ca4d0a5600e458f81b905de4fdc3e387930e920c64ac7817281f703ec081c863167d03ee01c8a4d01f617dc08182ab163e2d1452682ef236e4f8c87a8f5716722cf44108e8d03c62f2c35189870a4e36ac6f991f2820700e40998b1e81f700e458f8a4d026600e458f8a4d05de07fc8db80fb167e2d0cb5485270a5a2cf40978b3481f72d1407d81e6820318a484840fb8c862d0a079c0eb0896066a078c29b2389039e2d684fa81674d343a740a18c564f4a02cc6a90c8a0bdc07340558a121a3a028c37724b2122c99782150afa12bcae89161020500de5ab8d41190614b4019c11f14bd00c60188619006500c601b803102ba525c986811b022a340c01c82ab2202081426e8299088e03c425480fa806700dc0189497261a046c08a8d0300720ab402883e705820af43c385f0806300c401c8033002a04840268055038a03bcaa18285031a253c5068b9480ab00cc00a8121297219dcb1c80172b6e013402886b5008e00c430c818d00aa08d417182871c563c842f784e518550156172823d05ea2c045818b050c86302a019c037284600c401c96c90066289c02c82ab00aa3e3c77e80b724c65b6c7a08e2f1da605144de4055806e5b240198a2700b2415c01b8033144e048c68196c9121e321430b82af00b20aaca1180311f2207cc02a80f31f160caa02ccd030072014448783e6806700dcb648033055a19dc02895c526b60162028c2ad0cee0abc028405980660ab433b80372d9200c46818f9111ea2a743978619031a334c02c82690dc618ec9d240598cee0afc54e94231f76016404880ef16b1024650580a107e2359a02cc401259e03bc4f189bc806708dc01b96c909e6508c0188d030556081430c818d1c7e3f6c07180592272095c1178e9d006602cc7c8802f19a62a746cf81011e4e3bb40c981530e7a1c7440c80911c4e28c40b340b3831a186401b8d03007200ac92d91fb0df247fc0878f05043a194c642805ba042103c8fb405985563f6c68182e505d63f1c085826b005e12a47d181ef04521d9c3ae820f0b820d3c4cd40378c3200dc33b80590d6a0aaca1180311a06016c9ad95c50d1e3e4400e8cd3031a3ec40a88927016608bc0e3863b038a09a405081df057a442a0efc6b51aaa359c1d285ef236a0e320e3d02b0ed203bc50a903c80b700dc33b80590d6a340c346818d00b6160c25884ad2bf5016e01c8151021a00dc33b80590d6a0aaca1180311a06572c7f6805b0c9e07148158769207a02cc50a8df7003a) (ReplayFast.packedGroup 6 0x96c13689bd1196269c17689a305de262c12982dd09ba0d22136c9b504bb1814019425b89821b6c36c89b504b626f412e87972a61097612d89bd136a05ac12e89a305da269c135c2d90eed097612d89bd0c7626d4019912b1371096e4da825b134e0bbc176898b134600cc12e831b13710976260825b134e0bb4019825d136626d43cb91050c3626e212ec9a304a626d443288610de60b74097914d136e1e5c00789a48207134c17689a305de262c433812f1366040c4d286b12d9648a40a9425b91960b7c4db89b5055a07fc0f689b884a7094c05789b50c0e00ca129c9b5015e00e44d382ef1316047c4d683670db61b6412981ff0b7e1fdc3e289b506ce1322129c9b5015e00e44d382ef1316094c08f89ad06ce0bb44d186db2d9613744dc949b094626c2129c039134e0bb44d182ef131602bc4da89bd0c120a0c8e289b1104e1efc15c824f823e26b2123c2ef13ae269a0abc0330bf216a40ab86f30c8a08f44d88f9706b645a440a87ef08de4234ada8eba847b147c25385550e5a533c42487f10fa6100c3dd4157880200cc4d9910502ae26c42a3872c82af3e5c1ad960482a70b6c5024107820e290a019c037166200ec0198b1a806f00dc5d089d716ea0b7c01d8b1b06be26ea01dc0371742452401b8ba105b600ec598815316ea055c08f87ab2b21055e01b8ba1229a2d9c01b8ba12d961b84598815316ea1ac416d803b171623a44dd81c1139e3d5c5c081e1288a05ec25a8157022a1a744b04235895a438c686415380762e2c0a98a5f037a0bbc11a8b81047a0c64a588788847b00dc5d086b105b623a417a82d104770b9417382ad03e64ec40b0804d1e0908d601d8b8b037a0bbc98787e50fda1f4c3c991d32b1e0c620a9c4d300762e2c01b8ba10d620b6c474811f055a2d9c0ea89bb023604540e0933f191221b43df81f10fca3c149878b80806f1aec11a80f1104e1efc0a98b7500762e2c9918b67023e00da11ac15316ea2c6c11d803b1716479c59841538d7600dc0a98b31046a08ee06e8b92846b054c598811f16ce0a6c3ef8eb91701054e35d803b17160c3437c8033163603c441787e902a626ec0e093112cce2e0466d853702ba4e920a9c6bb006d00ee01d81528453147c81b41858766061210acd031d1d083e00a8462841b0b7442241ef876218020f3c60510ad07969279180821f0bb408741e3866a274a0efc6271949076e3138246838f1bdc0ed41938d463c620bcc0c5257905ce020911882cf31747f4414d896e0a8a099c2ef02e5043e31992ca81cb189c3ca409391aa3f5a033cd03229d00ee01d89f5006f00dc4dd403b82662cc40a6811f16ce26ec0878b1b007627045d0403b829a047c5b389bb02662cc40878b1b0a7a4cb45c0803b047602bc14d8b670d762dd40b384a10d6a019ca11835b1c760ce426b938e80770ec40998b31023e2d9c4dd810f163603c441387bf053605340b2857b203a00ec71d809316ea12840bc8b570916405c07284830f721c44a48806682f314a499f40939376047c5b381331662043c58d829b02f2024c2458b5706de2e4a0bcc9bb023e2d9c0998b31021e2c6c14d814d203a03c441387bf06b60f2442d8f2b1701024e0998b31023e2d9c4dd810f163605340b2829b203a00ec35d83db0742184201dc06f29ee0f541e78e9b202e4014807803b0125059e5ba80af1732185c4e18cc2829b05340a9cb1b02662cc4019c033137505360a68135172505462398c82829b0b6c5d0829b023e2d9c5c9814d06de2d5a0a6cb9305b62e8414d869925c2209c3f8916f02022e72099c13311d2108a099c9bb14be1bdc474803713ae0b7c46580391732452487a95ed0d9e2c6c9fd85f703fe1154345814d078e2e4c5b385a911ae455c58196d1230a2d5c2dc852d080900de5d08a5f006e2d9c97088270fe22e4c003829b173a2f542e68edb03fe4c7c59840379742297c4748b93000e0a6c078882f0fd205445ba95db171604cc59882ef20d60bd401882e51d4208c4028803682a32e845c9800701e2209c3f8829b0d32297c5ce8bd50b9a4dfc0ff835b263e5a74598908f171504ce0998ba10dee23a401c869902a22d9c3608b810a6212d46828561030e05840af929d27e62a740e493031d1e52e430880db286a1bec38b8c2a82a300e452f88e924b23a845ab80b51a862e4c29681ff040a03748c2843682672e845ba86f714be23a401c92e1104e1efc9fb8b670a72048408c885d1726037414d82d9263e407446b920d2ab61842019c10f00662d9a087c13302a607045c581b914be14f40d8830d055e059c379810f0b3e05442a28d61170104ce18682af16ea02dc0998ba08067054c0dc803282a705e40a98b8a82f3064c5ba830d055e05e45c081c70a8a15a499e870110921b6c17787d314be047c9908b67029e4e0a0e3c1c71f96071c0bc8b8103262dd434a851d03be4cb45d041df8a7a0bdc15786af0de659ac2cf81c9021e21cc22e93130c4a557c2af8b02838f05e45c0819316ea297c9cf878b0f7e55dc18682af1cd21bcc0b341538af6054c5b381c70a8a15245c091a71f9a297c0a782ef273e149c3c587412b91071ea2e803283270bdc0c98b8b0a9a066e381868521b5064e0bc8b81094e155486d4179861a0abc0c981790aca2ea20bcc19302f22dd409682af0a621dac186815d234e))) (q (ReplayFast.packedGroup 6 0xccc6b881df0b9a35e20efc33320da0cfc37a86d31af617dc36786970fe2077c6bc4333abda07fc37a86d300721b3c8a4906d1a060d244a983410bee1a5c345932f0a720d3488488d722ae0d6c98b81f31b8a15141998c6f15b628d460b8ce71a7d0cce19987ef211a5544377434d8dea48bc8a493fa86930d0419f86f50d9e1a2c836922f229200e41a4915706be311a1a4c6f5068241b49179149069a41b45c385250dea1b4c36795ed20da45241a0833f0bee1a5c917854d069231e46378c3d188e11e408f910f27f6276422a863f2a7e098cab58c5a86930d0437a833f20da48bc8a4834906bf4fec2978a0e86931bd401c95ed20da4524860922f27f60d242978a3e869311e4292834923f6380c7a943498a9a15bc63b82f504c50cfe19f83418dea48bc8368b70867f130437a86d30bee41b425095ed03fe0ac41a08dd11bb60cfc69a83491a910d068368b8f0dea41b436985f72bda07fc8a484a1245e18bc1a08349069b30e49fd852f14050d261b496a72a310d0637a906d0da617dcaf681ff0562130419f83410b9a373a1a0c4c103aa1fdc3e2933e867f254c09791c085634c8c3df87e50a46153499b858705ea0ac2079c96d01e636da19ac14700121a448e28827066a090419f82f1190618b479d433f97ee300219ac3ed0a9a152490a93071b110cae77f8e4d028a3da2188cdf1215d0b364cb81bb13c90b2e0199463140d0b160f082c5015d0b26085817b29710b06579829516410ae615c82c0858b518c27442c1931a26fc0de89c88573210c5dd8a64856b06e40dd8c90854706ec4b942778d5e0b6cae5823919fe184a138c69323ad09be49987cc84db18a4ad140f38c4e00248e286990c861c9cad1882d19364564757826f0a5a1c14079866a84b754fc06542478342498c18542398d1612b43af86ce82071bcc29c80cb229a091c29681030072047c9468a49033e294c3b5875f0a5d040e11c811f251a46949458f9706b600ccb028103049f11bc2a2966c848f08e436d80cb16a62d44379914d1616047c527824716420b7caf681ff003e00ca123c1b905ee45dc01942398de6232c35692310d9e047c3af819f2519040e3798539054e1cb4301835b08de0e2c0b983da8197032c1278247047208644da8103137216ac188800c849f08e4065811f03a9091e01989b50c0a26f42fc89b71196269c2fb8239136618bc06581030d2626e48c58247046e047c2fd87eb1092558cb2b89af2d0e2692123c239001a032a11cc239043226d406586f3107908e64da89b90b560864019862f019626f4302918b0d320c6c39a82391345086601980cb1356091c4dc824f1366086408f8103136a18bc34987850fe626b43cb94290e7202bc16e89b6849f26ac12789b90066269c1238103136a2474424825b05b6595c4d2425b820626d4019862f0d2626ac4dc85250f0a1fcc12380cb04b626bc08f89ad210217dc9f1425b820626d401989ab1372247451e424f848e00cc06589b513ae232c08f89af136e53844d642198432032a123c9b5006618bc06581030d2626f430291c5104e1fac10cc529049d032e0ab8a2f020626d434980330c5e086412389b301960b7c4eb86f5111a26ba065c24728c6269c01989b50c5e055c517898b0d26032c82789a4819700cc12389b50c5e262c0818157135a05b43c59463134e0864517869310ce0b6c06591790b0226bc17a89a308a6391c15682051289091e0198219048e094c4d34219936a18bc0ab8a2f020608644de42538dee26d416f88cb136e57b40ff801e848f26d4019862f02ae28bc4d68103048e26f4379825b0d5a0b74057836704a61a4c41b87c52612344212dc157145e00cc12389bd136a18bc0818693136e1f5463089a484a717dc8884247936a18bc08182198c0a320a0abc98b020626d4349886702ae02bc01c89a7043218240038699238a20b441487ff006618bcaff8c9b0a5a16ec4d989ab095e499c4d787231f4226da10cc1570072269c4c589bd0432091c4e089b328c6149c0578103136a1a4c019862f0c0e11ec8bc88e52795091e4de821902ae00e44d3898b134a00cc05789b50c0e0bdc35282470de626cc23d80e51371091e4da80330c5e02bc34994a913664eb487a421985b626940ab875f0072269c4c58103136a1a4c019862f05ee1a946dc89b30a721bcc8d184fc82af08640ab8247137a0b7c16d89a5006626d431789a71316040c3498c7b209e26dc16e9462848f086408189b5000e0a6c641862f0065055e10c89b5048e26f4003829b02ad091e12993bd048d094e08189b527c643d486889af136600cc34189b6848f040c4da86930c1a00cc1e089b682af055c10cc98b0a5a16ec99289aa82af47144138699020626d443386bf1f1218d44d189ab00c241fa081c9b510ce040c4d68157137a047c4c5800705de269c16c82fd080e08ec4864157820626b40ab811f1315055e10c89ab020626b44da824705de26bc4d388cb02ae26da10cc253020626b4433853f06ee4c9408f87cd13160bc454889a2820726d412d826d137a040c4d388cb04e1040e10c825b04da26f42fb8253136a219c18682ef0206262c4d7811b022a00cc3f085f92bde26dc3c396448433096c4da821904e326dc2fc80328433096c13689bd0bee094c43388cb134e0bbc176898b134609c416d821884e3) (q (ReplayFast.packedGroup 6 0x1b7c37083cd0de6054c25b876f081e0bac0bf826513de0f4a207c76f04aa0b8c0c4944507a715d4a6543cd82ca2e6c0e1826b0d625b2c10282db13ee367c16a426b841e054a0e1c16517365b2c02686b10412409c91f91032a3e070cb6495b083871ac416d885f25ce00320b2cb8f172e03c434c8ce90075000e13581c302ca08dc35d83cd000e03c44138003149e292ca838147264a00c21e6c11f0387070c135c0dd046e09aa1c5c3a12129070e0b5816503860bb452586bb02d6070c17686f90536599c87841c38536075431b8c8282cb0594003863703860bc414d81ff19060594293931f28c62ca407888310f26160401941c382ca001c14d82f10c6e4efc29391c5104e1fc42e68b888007070c0ff838b000e18d414d83cd00060bc43cc4003879a0e2c52b81c303fe18d48dc800705361494001843715120bb4549869901e21ad4434961b0d02353454643cd838607fc1c58007053618d48dc83cd14e229d434c80f10a4a000c35a88690d7e20bc54485a70fd2586ca1382b9242a161a1e6c007053618d40e181ff0a5a10dcaf482ef0d3203c40018869105e2a242d387e9284e26fcaed8a8a871710048499597071629cc5de84870d121004348831f0f1635043f5438b8c721004acb90932b45037e1818ef680970e2c933863b2d3a035c25680df0096106c1f790fb13e5037e107811f0716499c1e680df0ad2289206fc38b2d3a10bc08f80d7095a168c06f8a9b07a50f361c5863b0a7210fc85b8539071618ec21f811f24ce1d4c10790b3021253749d9838b00c210321c5c0d7041e0e2c91683cd081e56a427781a308224a3cabf932088230e2c08f81e0879b0e2c08f969d03c10e2e10782e1079a047c06b820f095a3d5c208940b099e103cad4838b088a4a3c21144459c6a1c9461a849711524dac2f34423884650bc4cf442393e615a44cf438b823e083c1c544119eae047c107969d0715103e1a395a687a713bc2cb84ea879b047c076820f2b42567c05e83cd22f6096a1e6c20f05c1039635280e481ff03fc249863b0fa10e2e1ea8007133104ee72292f301af340c06b8205126604ea19dcdc9146e507456e40d79a0604ec1b98f91023e04ec1bd92590676441cacf8a91041e484491080d703d2047c92c80ef02760dec1b9823711ea08c4392830d003e184406d83cc86770ab4107811f02760dec1b992591522199447a823102be098419083d28277083cb4e92751f2e484437186e102760e2c283840f06760b8483f8399082218442224411a46a467c2e2440fa4ea1b8c1c5850702761b84155871520fe1154411839901fa0f6a1c5c13b041e4844b4e925921fe103c00f829f0c220e2a207c20f24ea1b8409d833b21fe4844b4e925914520e7630883e286770aac917413ba4ea1b847cb969d041e12b419d839d082248bc08c91dd0276103a208c20f07ce0e7619d9259041e4844b4e801f053e184485f838b873a0f7a19dd2750dc6597492c86e1041e4844256969d1f2e09a407692452b3e56841ed83e3017a17dc8bd825b081e09a4ad0833b05ea03bc00f8b9b07161a846f384570b52173c3ff884d17e5103e17086af2d451036702802e87a71c949b589e886bf340c1af802e879b379c4a187651fa9083e107840d079a1adc25690e32352482c09b8d0312010f3635b84ad2d3a3e5c02690e3079a43e41cc84e7029a43cc1e9923507b50f36256920b2c5a4d6c09b813921d215d2107c11f081a4c7c92c84ad01de103c268875106e6083c8b983cc841f083c92c94270b66194c6f3861101b62a4489d81e107aa3e0a207c40d0d6e12b437185390a66133c97c9427152225742d9801906a6053427383d321e65312206c20f0061016e329805a879b12b41e6890e841f083c35b96cb1a0608d2107c40d0d6e12b437186e10a7e1504299922f0d96509c8b1820f0b6643e400b864c841f1adc87585d5231e083c8b68d54881b49d4370914c880f255c0574405a026032a1e6c3cd026e1adc25c920b223d100e5998a611b722e321eac9eb13410f36015811919a50f1e25c85e913950e8e920800c871b1acc1d1438383461cea1b7c6f713890d965ff80dd17f10d7e0f9951d22050d361e7892c867f0cfc92843498442034c9534341879a425a19fc46924da183486e433388f6206a16fd5730d02546200fc2df003d0ac6318863518e5094e948963309dd077e25a9088832304ac36a8a3a81b309a40c88260809301bc91a8268803f1bd401c86cf0d160ac44a9801f2382455c024401f8dea077c36980392bda07fc01b801f06660ac468186cf12a60cfc22a86450bee1a5c83f909f27de350c06c82f50dda137c425846f0ffa0f6c1c585cf0b5a2e4206cc6f5245e45249fd906d218217ca024c6f5245e077c836914921821b4c01c95ed03fe00dc00f833305622dbc22a93fb12a619141d886cf1a0617dc34588d70a724cbc0248d4107924c5c2a294cf109a1c14336828f066e48ec129812d01b2381a19fc02d1d42496a158d5ed03fe077c37a8037003e48bc5b795ed03be1bd401b86450d9e1a5c15886ed05ea0cdc2ec82e4856357b40ff81df0dea00dc00f86d30d9e17dc345922f067e2e141588b60867f191401c9157023e2e1442787e9109a1c14ac38a00866757b40ff81df0dea00dc00f91491629077e37a86d30bee41b419f95ed03fe) (ReplayFast.packedGroup 6 0x20407f40bd8106020489080bd01ff188426340bd80ae0f4c492896f12f20bbc29088c11309029e04d80710106020444f80a70fae200445186211149029e47786f300ae01c444e807f01064acc28188971136028e29c813a8137015c038807f0106026c44e92e90fae200403888a1258a228a04dc05707a601fc041809b05de247c97487d7100224941e992c51245026e293805707a601fc041807d0136247c97487db0e9205d40dd88708137149c02b807f0106020495f873f22424ba44b6944112dd02463498ad880af01c402b80910146026c470807101060204310880b10021d244269657014e222c03f807d05de14b40bb40a791de24d44fa890281370f3405386270386026c44a40a7914624ec95f92b11f81028e0488057130a2504038808301022294177852d0351026e041808105de4afc3a28749100203fa048c05707a6249448a892b07a601c4449852d0c5623bc041807d0102188432181c3101224843d986f30a62067c20a891b08de248c351859b0b56263a02bc3d3117223bc29a80710c764c4c02b84b5095e08340ea809112ea256c2a686a3013502460ea8083010218843218801109a0244177889f2ac6226a048c083010218843fc86272882207434a894680af23bc29a863b2626020c0408057012202f4339867b0d421a9446e8223014601849ad81d512164bf448840a380ae024405e86a50d42237411186970cf619cc47785350c764c4c03d80830102083417981d525fa029a048c8ef07a601ec03f807d00520054015816111e224a49908091014502f602b854511de14d4861863b26260f4c03d8083010206640ea8061041a065c20688f50a160b8c3a5912d1fa20bcc05e419980e2083404dc0830102026c40186208137228c4ba82ef037a0c4a02bc8ef0a6a01c431d93130a1e14440af820d00ae066404d88a312ea0bbc0de852706274afc39f87490e8e42343f687910dd658f42c441998a6a23bc31d93132a5e143c1f9820d00f60204339867b0d2e1a8435288dd04460bcc0ea80a70c862642053c071114625d495f8749014d015e29a807111de18ec989952f0a1e0fcc106807b0106066434b86a10d4a1b9c46e822305e6075402b88a312ea06f48a192be85e7065c954422391de01c403d82ef11225b2c026890e841b01c40418081114a25dc4c282ef0a4e06a6a20897c833314d4288815f0a1e23bc038863b2626026c451897505de149c95f854d0e92256c3f68199125e0ccc441419981ae253434a80a78dba18bc4bc409b87e614d431d807b010602043138621290a190c8b782f5102623d4053819906f2026c221836b08de08bca9c866e833323bc038863b2626029c1e9807d0332013c221419988de3a34889866f06263a2a0cbc0a70c7614d4735804d06fa0bcc738414382ba4c3408d81150462111c206876f287a5b4a038c8ef07a6065c038800c81ff188c33a86dc817b191446e40a58c8a00ca051c2db1cf101c61db80a3035201c405e89fb014902f603f807d010202f406881551cee383445782e6814b028c1db81a900e2150c900807f00fa02040528e771d0238341178467240a3a0c0db80ff06161ba473d40ffab165114a7340a5814601f404080a505c63a4a052d241014a02fc0698066814b056405183b7035202949c3804f26c1029603d8159014a01c42a196672402106c22d88d1120a0e3c07f8199280e013423390fb20c2539c28694bd2876562c0a186ad0d861b1446e8223183e032a038d20100f6020c03e808127d23a44038822f02aa0b8c8da88551d3e3ab485a820c835306a40518410841b1ba475541a9876e0fecac183fd06aa52f4ac58e3505ce0edc106837f03510ede051853702ba0624a22807b02ba01c403f808100fa39dc11889dd174614dc0c48bcb0a6e05749d286af096a1a3a051c0a3081e02a403f808301020fdc4b283b712e90fde04183f71262502449d440f80fe020c4bb897125d21f5c40084c6814705fc05180a90a6e01ec62a93a5081a12ecac584dc87ef01fc041807d25b2070c3d68ca712dd0ede31088090fb24acc1c4c11f16bd0dfe292838906fe24aa1c4c08300fa4b640e187ad224247ba1bfc07f12e224448e4895e841b020c040892112ea25dc3108801109a595c484815d0d621da20d4c083128224eca04815d1261065e0418081032e2f4410682591f9e1bcc856853d03522f4412c837f0a1601fc0408f1c86ff0dfc0e8884086ff14f4379859e841b083420843418cc600ca106c07f00fa39fc37990ad0a7a05740d4d6832cfe166a0cbc3d317a21bcc10683410352065c9db842502f601c21a0c20d023e1bcc1bf883d081d083608f8bd10c4a08341a080af1156230c46488b905da14a41c44357876e02ba1a0cbd10de614f4041807d032e108c0bd85a5083e3aa20cbc53d0306065a106c53d0de60b7489381a909164edc841820d26e20f6c0bd8841068211a4038841d07320ffa0d4c6f30a7a046c217842302f616942cf8c43082206a41fb850b06ae223c8f8442fab422a12211c07f00fa39fa208c08300fa3aa2207c08300fa020447e892312fa25e4087876d0c410f4e00f88ee879b149c29288948387020c03e808125b24bbc3104023804600ac83f8f3282cb05945cd96cb009a1ac416d86671a06070c10289f705aa0b440d58109005e50ec93e826b0faa))))) (q (q (q (ReplayFast.packedGroup 6 0xf601e8b8300fe00e400080af14aa2dec5938b5d20ce2c4406581b906ce50cc9cf407f80fe17dc0848039000202bc52a8af916f62c9c58880cb0c6e1a4c0cc81b917561ab4888814680ff042401c800107560a84065813b028237c452a8af900662dec59396d1162201fc0dc918928c2093c5bc4141828200e4084813b054207340f08a55033e3d1a0e6c00100f209dcb4e41ad96d62de20a0c10900720a847f6813b82762e02084c0cb039a042468180af03de1ab4368800112ba01e2084d423039a340c01c810903c22a6c09786f30a724fac90e90288213000480983250dc21bcc0a080790d8a12b493a8109241e06b4090917b06ea24e46174141815e4f8c0a090d12dae06420e6c8cf039a1b7c371863b25e6184c3af8ede839b08e410282ab04da01d40e686e10d8634320e6c039000202bc1d5922f0d9e1b949fd86ad0a3214e40f0953f144227f40e68a2284db08145194239855a046400080790d8e1b2411c87cb1c8a048449c89d124fa5122079cb83007b03cc00380f1104e45bc3f8800107620a6c34c83ab076e249c1128b7f0b7a173413692b7007a10241a18dfb098257521dbc0f3000e03c4412908d104e45bc1db816516fe0f36314960e876f03cc00380f1104e1fc414d8d030d320eac5bf8ce90b9a09b40ff8d33061e193c51940f387560c5c1d88969159203cc6da43ab96f60eac1db8b82878f190c2e682c78fe60b1a1d5ca5505de001c1e382ad121a0eac65e43c7800e03c452a82ef05b232fc34c8ce919790ede00f8b2705de29521d5c0f1104e1fc400481ff0b9a2b24177861519710ea6308901c873307cc077438f863604d213bc75f0d9209da1c2cc1900010dfe235924886fb32ac6bf4379972a2da41b48b588673192c19c436b9bb2190c6ed43398c8a377a03ec07d1a010cd6b40951b210901c62a48070866717e402c43258d961b4c357875e862f00e400080b68627190c16342f3894615244c9885a858f201442595532b790b0e8b1844084eb0ddc21d4241a19e5aaa115c3ed0481030e06180c70aed084e60383d51ef104ae115821281d71b2472f40958c8a17e42d4862f055e03c42e894810bfe46e4508882d020a1ffc382875d012a57f422480eb0255095e7c79617024e13bc25a94c9125246c2111d6391e41087634887ea80af015c13a421780ae33020fdc05722f904f602b91648257015c9cc405b80ae1e9a011c3350ade3de2000c0af027a008c00094230671008e02d86b50046013c08481fb2b95016e309805b05b64f8c502405b8c2607bc011805b0586407202dc61303de008c000812b057e016a095c60f0046184c66b81ef000200e416391632b96569c095842d24be1be42c88653185507ee266844e82230f5415c80031331008e09e8022804f363410e4023804e556c68182ad0d6a555c0119376804f009c16986b10c1d009e01886b105aa456cb6540018002009a00dc06b019500061a382230002290408840018002085c235834700360eac12b8c85284e07ec08f892684af005c1c24001868e340c87680312d9607d4000913c842f0d1c1d483a72b8a085c270813d2ab508ee102864e84470d1c0188d0305b60a6483f8e288223340c027802e804f0444016802b004e0d4400c890f06a61c6c1d680c100ee0e4c51d8111044649f20d5c53d0b350446088813d85b600c2088c111027a49dc9258d03078e085c2f1802f2672046ca5c413da1da49dc9258d03078e556c270896105590446a1189570c26255c87690eb0ba6177408887132ab606ac270813c84471ac42ed8616841b12dc1cc94ca838738d494241a98de608e4997419f833e06ec0dc8cb6833f27840de8a1e833317f45be4197969a0da45ae4175874623320b7cdb305ba36a209dd68f15f101fe31981bd214601fa092d51307f1043e1d8917481ff2c5c5b88b87025a1c0c2a686850f35029e12b90268147117c96b408387aa0784b6d82a11e910206575864315d1003e02b800e80ff1e2c2c0407da85a028203dc2fd1fed01c6a35882b0fca4b4a02bc05700e201ec35e800900ad01ee34c805680e3209c8b784c7104e45bc04180810c42238202bc3d3117201c402b80a305de01fc03e886b037201ec479939f0f161d040b7407b80ae01c447782db00f6270447d407b80ae01c447782db10d6028c0dc82ef00f601fc04192bf0e7e1d243a391210fda1e4497495db063223e447b82f5047620fa038c0a300e206e4432407181460bbc03f807d02de1d1c3c8807111624e7c051407181460bbc02b88ef00e20f4c03d807f00fa02043588033052a043c15087710f1e0c5c17a82db1e3e0b4c168823b29b9028e038888a81370b6c8e040578136015c47783d300fe020c05380a312422594290813b16be03fc3a1873f0efe448428184ff0a0247544ac85450cfa1a14357820f09d62424092930081ff026c0518057014e259429083d312420bbc03f807d01fe05d209dc96507a62484177807f010601f4251832501ff06e443e40bd8372032a051c8ef0de6029c02b807f0106020405e88090fb204ec07f85212566140c05182ef253e5104313897c814723bc37983d3122e028c48d40ff80ae0f4c0418081123e25b417794410a3214b48618930817b23bc3798057017a03fc09dc07f010625bc29092b30a0613fc4a6895b0a8a083c73440ff8106) (ReplayFast.packedGroup 6 0x5e617b8a2c828712bc37b8531007244249f981431f1a074c0e34143817e05e2064c53702ba4c34a4b84dd019208bc0a18563111202746b3418783b2061a0f7c93901b507962fb85f083b7566c4c041cf8d265a820e6c5430152026c91182e50746271a0d9c4cd19a506b601c82c91a1d065e803900109f23c8a0b7c5210a3a2a920a3d4bb07b602ba055d2470b4901868b787f10b56076c831405185ba2dc2011c37700464c948ab84b1023e014491886df01550146011801f00a2420c1bb9259023e4c9401e915709621a2c24f80ab124e189436f863b25820894365814700c2065c3498bbf106e2074854816f0fb21fa484683e5213207940a7854b05ce574417a827508de16248a38272832f07844cc86891e9105be92c8023264a007c08f805121060ddc8ab84b10156189431d8927044a1a2c36f86cb028e018424f803d0d2642a41f281e50a96574413a846f00661cb45c34061807a08ac82283271b0e1a4c2a495e90fba2004a9d8b8880a3008c08f801f264a14fc92c856f18821bcc2458eb28047047c992837700460144030863b0155008e992803d004649640b7816b0d32002464e904503661af20b7d259039a032c0b7869300464c942b78c07039e56fc31d8625032e1fac0d641cf85c20f540f08f58839b4c941bb80610157048429f8c5d1f222a4405541b3904a4234004833b226658446cd41ad8fca24fa0cfc8490fca558caed8080832f1b6c4ed88ff14c20bc41b282a3182905be6f18de11b9a3674570902f0545044632987831bce3c5a042cb7702d62dba011d32524b2008c041c38502a5008e92c8085091605bc0cb811f010604440f08022810715bc041419782de0214242848d24b2048408c931f05b2082450b802501be31948f0888482df021424583770a7e18ec62e819702de4c7c10287cc832f0e14135416f8df23912042c0850c763ebc037837724b214fc5d880850c763ebc037853f06ee487c0b780850c7614fc1bb8c5d095e5b1c7cf4085a64a065c1bb808502df43ec1ed4141a86a4c7c16c920d2ab50216030816f04ea067c0d6808508e6050492c87090ade047c0f08147177e1ea410941ad810a3e7a0cfc377032e05bc1ce4199940e00ca0cbd2cd06ee01bc21d806107fd05be1bb9157096205bc020806f2196543421d416f86ee49641f1860d02a5020e603808282831dcc028413b8d1a1c6a094c535007904063178d1e807b040401e801f164d00f65bd8b7f007a04040cb86b102765b2c08f830d00020b6c09491e916ba2d340ff82db00021ac4294836921fa06cc3fb849f0fd20e144e08a0521f2194c106900b0a8a190c8ce9623298504ee0a08b11007a040418686b1023e5b2c16d811b10be05bc150813b247e4834973871303aa0bd418882ed15f104a62a1863b015204a41618cfb0531065e5888141828204d401e41418066050401e82f70d4a0abc1868b4d16fe190ca8a82251472501a0a0c03d028214a408f8b5c8283100408082f70d4a00cc0cb8141033217dc2fc8b7d0d5a44445bc81ad08f23e120ccc0330d4a56045bf89190c860b1a0cbc0330c6a100401e811f16ba065c0cc930b16fe2124b2b419982020c3401982af0bee17e430393eb16fa02bc1d0825680431a4c010416f8c6e18bc6044129815218ec841848b07dd04065bd810116fe2e0c09480b701e2209c3f8800920c6050601e811f032d04065c186990252050405b80f1104e45bc3f88009007a04045bf4141970600cc0948009027637a45bf413d823a1062094cb7b02522e0c06e809501e2209c3f8829b027904a65c18b7b01ba03c441387f1053604a409ed31f03fe17346e0412997062dec06e803d119e2df409e8039126e04a209ecb8316f600f45bf80dd01e2209c3f8829b0b9a0c6c39b41298d6a50d416c931f1fee483442f82f5071503ce8e28825211a20b4382869926521c9c3138d192c9a0bec17c813c80bf0b6433382fd0d6a017a03cc00100f1026e0e794e880ff0d9c057403d81e6007c01e80f314aa026c09481410d260b7403f8b11164e2be45bc82f70c6e36e20a0c16f18bd04a65bd812901360eac8338140825304a401e868b22ae026c03f83ab0276066465c8db71b6608b462f419981360662094c0f3013601fc09486cb0bee067c0198b2716222df41998af8833f300c65c8db71b66016462f412981e61bcc04d83ab16f6051c0a0409b80fe03cc16d86b1070a026c68196cb229a2814370823480ff03cc01e81ef05ba1834465812900fe18ec9b3819f159a318c65f8daf2d025984a2e8789039a362a0cfc07f033e2a44519419f96f618bc07981ef119600f416e81290d26075452a819f164e413c58841ef81e6007c079812916f601fc1d58141025e051a094cb7b00fe18ec079914905b61ac4b65936703fe07bc1358b5d0faa1bcc11c820b159a36bc0de812908a6362a105c20b16f908e665f820b197507be1c280f280ff01fc5bd416f8b82232c306816f19725a04b30945d0f1236140e6c545211a5534a78407f839a16dc03f83ab006618bc3498b79169a2df423c8774839b01fc07986f3229a007c0ccc3ab251a05063498033164e2c4463d8b7c82130f841f1963b072e0e1a048c01922960104915407f81e600f416e85b7169a03cc01e82dd0c1a0eac048879300fe29545bc87e12d022c4203fc8cb164d)) (q (ReplayFast.packedGroup 6 0x2d443f585291e5d025600183170d22008c5b08bd50fd6147401e828313aa0aa458a406980062cac18b82ef13aa2c54078882700d2008c5b08bd502d901a6001869116a24c6c5c8400780062e1418b8003000e006c46c8a5900d22dbc84588270f7e4fdc5b0802311ae0aac05a406980061a6437b831701ae2d84360803d22523414947856100be466a003c00700120c5c019800315fa435c8e2882710521efc0348a59023e061c0808b6080d3000c34882f1129605b45a8806180462d82003c317000e008c08f8d4100062bf452c928b1c9d001e004800316de00cc8e288270f7e1bdc0018b6127ee29640ec85711721000e03480e501de001c00184af096612c4090835e800705ac0018635000e01a435d829b01e2209c3f8805f023e03bc0ff85b9268216fc2d3835b265e01849ac81e104e618447ad4061800e047c03482ab01dd000e001805f01b9000e0348007012a181405b80f1104e1fc403080b701e2209c3f88069000e000c04a862f0c0a325407280ef155a07fc17790bb0b724f1c35a85a718a204841028c7481cb047c003409584ba471441387f100d2001c6a580618b9a07fc08f80ee800f05ac00180690536350c07888270fe2018400380950b7207fc07787bf22e65254064803c812b025403485ab16a9025607888270f7e1fc414d82de800f01a403080f1104e1fc414d8007263e07fc0728003040a50d414d8d4301e2209c3f881ff0b72169c3df8d4b127a02546a386b50b860406a4a803c80c301840348b4880c301a40788825211a209c8b787f10536000c0808d0300c235f42e683cd03fe35ec3278165007a0a94899818b1ab50596681816480c304040018d0300c200f40b2ceb901910186080816503fe147c0018d0301e220b438288270536025403091331af235640c7c64f0317391c00e416581e2209c3f8829b0b9a2d92080c29b00d2040407888270fe203bc0ff85b90b4e4d042e6882900061a44103820502ca1ad463a803d0c2a3ac455a82ef194501be8df806f04d1050694e803c80d305ac034831700461aec001829b24b60dc431d8f131792050416c8e088283062c1d4406982821aec0b5829b01e2209c3f885cd03fe4c7c00186290d220c5c011916f20c60d6c0b781d50fd61efc37c9129007a52540b5829b01e2209c3f885cd03fe4c7c8b78629000616ac831835b0e560c5c011863b225601a20b7d31f0c7614ec2458439049a076a0a0c16b1a060c5c011800301e2209484681412baa063c0b784aa831f05ac02f80f110520c5c01181d500061aec37c9129007a06d40c781cf198e59e459141b595aa59e455a418f9baa59e46be405fa63e50d402f416f8a6a116401788f520be54ba0a0c63b0152046c095d2af022a00ba003c0f1104e1fc414d812a8007001c06e80f1104e1fc414d8003025705bc2e64003831e18bc001800701ba03c441387f105360abc35d931f286a0b640ff8a170412409c9a285bf1f4607a40fa812b1f8e184435a81411fee0c140da87610f4a06fc31f881f002106fe14d8fc701e220b438281e71f9248cc2eb8fc4836b03c441387f1268a0abc108418f8006001c06e80f1104e1fc414d816f0b9a30820b7c1ff263d0546287803c8007000c00380dd01e220948468317263e50d40a88f3304120bd41828303004a220497d82d90dee168475d94b882a31bdc98f82d9066e285c79982cf23c2584a074cfcd0079016eb288c12800f05ac14d81d302a2001c00681d5041605ac07888270fe20a6c07786ff1835001e09a800701e2209c3f8829b01d2016c23987ae80b7063c01e800701e2209c3df81d30d22016c0b787eb292a2f5a02dc18f007a001c07888270f7e074c02d852104e23e24a4a8bf080b710040c7857b007a001c0e98e870f52084c535805b061d063e074800701e2209c8b787f105364a3c66d83e50b4e063c23985b9036a06fc53b8bcf14f106fe003829b006606fc52e41b58196074c00380f1104e11cc10e852b164620c43c9916f03720c7c0198295179e2fba0c7d267036903a6074818f036a082e0118316836b12bc00380ef03fe3d7435a80f1104e1fc414d8165065a4cba0c7c0e9062e06d44938023073103a600380f1104e03a40c7863704162c8c88b9506831f001c14d80f1104e074c386818f26a629a43838bd8831f2f5c64140e981d2001c07888270f7e291c2a78af481d315ec003803b0802001c111805b862e0ec407888310f2620b4382829b1646324cb17907d0b0209e422680e908fe063c3da88c500b5088e0e98007238218dc078882702da001c078869919d202540b286b501e220c43c98a9504460bd464942138a3a1ea2105c1d30982001c0788827222e3b520e9c135177d06d618b80231d42004c08f820901dd039631a89cc81bf31fc63e9547187d028e6bf8d2106fa06d200dc6f70a7a05cc06f80a303b2342c3ac91db0035037e0518d0b0f3a00e400f82f524464f7c0e985f7231a02d42f2846f08be124406f8033163a03945cf41d383a6028c0ec801f1a161d648ed9223080a002408f837883a7028c685879d035e14f401c81d9003e1d2c95a875923b64f7c10580db0196179444082890556047c2f780d926c6074c019420b8146342c0ec875923b610120e9c9e30cc20caa051c29d053e4f7c0ec853d256a097c0c485e501461e720e3c0230061) (q (ReplayFast.packedGroup 6 0x1f9417e811f01960254aae82132c46032217ec30326950736038814f05e60252038c11f02b2053c04382d90622599c37c809505fa073403880c906ca0e3a038c51b00e10c462a482112c821f5c3ec8801109e02540f483bf2b7a4d4437842f387d24ba4b1f838885770c5c188811b0819085616382e90f3e035419b95170079035613682150079026e2a180a90136057470682e90f3e252406a832d030d085618f832511d9078e08f8210830f0574163833882e7061c01c802302e506fe14e92e4830f1be486181291c8a05ce03381cf03b60bcc06e4163a8f20bac095c10b0395044611780d3017e0854acd8a39244a0814103863b04ca019c17580cf084210c4861810b05ca0bac68181cb005e0c5c0a88163225a138c901405780662cb459588b51652015c10540679a0618ec2a180a9215a046c08a92af02564d841618111090a1234033817301aa22a413f940682e70554a3c88af1c1904462a1800100725664af783ab0df21abc362813f093a29bc0f1400f815218ec08a811b255e00bc9038030800f001c91180db000e1bdc04a803301e60b640c3883d01c9001e16c861101b6001c0ad8033037e08dc15480390cce03bc007836901ba035c9fd8110800f036c308827505520b642d486930dee00cc052815b01e60aec3dd957306b6037429c932f24ea12c40b9800685771fbc3f887f3211a204c4a594cf0cd60aec0ed43c3850a0c6ca1843c1850a0c6c1368151233600f2181c30301290e2e821838b20710efe32181e8877b0eec7b58f7506fa385a1ddc3bb07160e4470e43bb9c2a0e1c7b743b993320d9425f43b782b602cc08043b5831641ec10e43b3854e05421d8c54502a1066e2a682f703350eae3928e35093505167be8f15028a39821d4c5f701b64444358839d962e00cc2fc8b148733164c07e80bb01d10e5e1c59018815f0ecc0574391877202ba1c5c3bb015d0e1e1e280ae86fb0ef40574379877e02ba1bbc3b5015d0dd61e180ae86d711ec0574367872202ba1b2c607015d0d7e2798574868713cc1fd433b89e60ff201ec51100790ce6289803c866f145401e43338a2e00f2196c3f10079057e0af803c86570fd401e432787e600f2192c56b00790c7e2b6803c8637158401e416182c200f20aec15d00790c5e25d803c862312f401e42c78a6e00f2153c53300790a16298803c84db12d401e400585b6001209dc13b122508b6257822c824b116c09241b3869606ca123c51b14cd08e628e89e6845b12b4509420b8d260f02104c53f143507d640d913127c102ce1f485550165071e72b803c830f190c614414399be1d32072c1c7045a076c296820901ca0a140c393d10472146413680cb04161dac096814303ea0b840dc82f71dc6091c75f426d895e0004ae28f52845b08e40c380e504da499c01e8521045a43da136c23901ca39d4142423985520b640e38285030e039436b8239095e17e4997835b29260a9c3f785450ff24b441f293690129071e0e381868473076429681e8830f076c29580dc81cb0c4404a864304720754011803900020b1c13683eb01ca061a188c1d90a4e062a072c52701c90b1e01c82c6861f2c9417b8b0e820f041c057407387b201cc0574191832202ba186cf4b1d7a3ce42e38b70800f48ac003430588ea02ba148c4a30521018e03181968213412408443038b5608940504217842e1d3c0f342fba34e00f217cc87b01950bce3e780ca81bf02f48bc40038006037a051c00301450b7e001837c85b3000c5ca4111800604420cfc003033d02060018080859f000c20142c780060f52154c00317350a96001910c8547000c3ab429f800624fa14ec003129d0a6e0018d6e850b000c55840978006025a141c003086909e6001828484ef000c696427580063092136c0032b4909ae00196da84bf000cb06425d8006379a12bc00312d5093e00195de849b000cae042398006473211ac003107508b600188a68457000c4c442238006357210ec0031b4d085e0018d968427000c66e421180063482105c003187d08260018d2a83eb000c64c41e98006353a0f3c0031a79076e0018a6083b3000c57541d3800629ea0e7c003171906fe00188ea836b000c60a418b8006375a0c3c00318d905b60018bae82d7000c63f416580062a620adc00316b104d60018bfe8203000c5bb40f380062c12078c003166503be0018b1c81cb000c54140dd80062da2064c0031b0102de0018950816b000c09a8b94812b000c5cf406982b600f2030c33906d50026257803c800f10cc05740038012000c5c8800300c2025452c80b5162a471441380070d222d44b048069061a234c0798032816b000c0308b51000e0a6c078882d17221c1475b8032812b001c0018095007a02d4323870a816b15142a692eb16dd0256970882f0fd2000c0308b51000e15248e1803280c3001c2bd800325c2209c41787bf0fa61fa401980b514b2480404a803d262a0bcc0304095800602d452c809500660c3446980070af6003475c8009172208dc0798b14816b000c970809500660c34412908d105a1c144138bd511a6001c34890a30012085c5c8409580062cac970882917aa001c2bd86bb0d221be4b33964714b1018603080ae800f001c034d2e1000601a452c88d9165602541768afd0192047c01e932d16c10256413800300d2296434880951a86) (ReplayFast.packedGroup 6 0x1a4c10981d905de05ac17b80de8063022c03d80310186000caea8117023a036c15e8c87266a52e206dc031011601ec06180032baa045c08e813d1a06036c183888101c2359c0ac83a1024e4a4c40f4159811601ec061800305b203940ac82eb044a025412e81be82b330140e5413d84da0c6ca51411d857e367a08bc0db0d6e0b9c08b8137039609b418d81410d1e32d42d941178d6e0b5c4fb83a102824cac0e540db8d6e24a4a3c813906123a54abc40c38196000c1708f8f055a081c54e93211a1e4654a9f407b80c601ea05ec15d007901ee045807b01e6039406e80b70d2a0aa404a824f04ba4eac9a8899480f703940458e6d049e01ec04b87eb00661e2c07981db01e202f42c0407b9a06030c03d80da8187022c061826c81b71acc0458939274e030c0b0407b80720e84359807b002e094cadb40d79b72563c2c540d59f4a072a061d5d52b6e471c09540b382c200f204ec6a50625022e059808b006100a6014910303e651e40e5408b8166022c04e800705520b64b4e835b01ae008c12f80db023e039404b8e30813b0274908408b813a12b40d280b301ae008c12f84ad0552036c08f80e5011602de07982f103b5022e35082d90d2638c41ad84d1054e029404591f2816b51e40e582ea81670274357920f003e02cc01184ad023e048405a938901ae0a8405b9275178e3cb427540b7803e07848c183c90066518c3298a06816702d404e86af241e12b405b8347016648da05bc0b524ea1b843099196816b0274357920f095a06941c683a5016a49d43708835232d02d635784ad0232048445b40b381a245ec6de40a3a5f22744017409d8d6e083c2568121013a48fc98f82d9041e047c25686b70242027404b8693095a083c35b8001023e048408c809d01ca008c12f881d211a1fe422782a90143583c04a409da47e5b2a045c549039d01c6045833680c7000c05a404b92524a0a016c29505d60b9c11282f52bc9003e71e80ca801709649e74003812a002c001801b005a0b8c17a815d02aa053c16c800f1c6a0c2c9b591af0512501c1a1806300e2012c0be815b07d2026e321932922e21a1a038c5ab0c5208dc0ad864307d25574b5b8fe51fa23ecc2ac8557164602dc14b8bea80c7002c001801b005a0b8c0aa800f26d6501c18582891c6a46bc16c862905ea05640ae814f1a0607a403183e92a960aa408d8787103d003e16c85ab0c52002c016800300360b8c0ae8155029e340c183800f00961adc04d807103d203241f482912d6e07fc0c7825c813714f400d863b0152501c161903313de5392038c2d90b5618a401682f5001605640ae814f0c86056c1f4823f2a96127c154811b089d003e16c85ab005a0bd4005815d029e000c681800f023e095c0318643047e056a031c21d09ea07a2016c11f001605740a780031a060b641728095046a08942d5802d001e01f440487d92136056a016c4a301b9002e1738003005a002c84f85951c19002e001802d00e20b6404a85ab046a15140058d0300c6127c1758225046201f443f880901461f64114815a80c7000c0168071022a018a038c1af0036340c29e95bb0082013c0eb85932642359c234814680c7000c00d802d035e151417a82d92642025422782eb044a0974113402d9a06018c08e8117081a00b409e803080c7000c681800f00c60bd400582d904ea01c413c8283013a026c04a409d85b20da40ad409b84220fa4059954b0446553c15440718006006c03881b104ea0bd400582d905d6089404a85ab00fa201440588090fe61f043c987b320c6216c1088b230192147c1f484130cd20c72038c0030a7a0624038808d04ea002c16c82eb012a08942d5807d100a20243e087b310b6084428f841680fb187c05083be80e3000c0388d0304f201f4183929680fb000c038801b264101c600181d10612000c29e81890006006c175825507cd01a67f9828280c70bd40018d030a7a1a2c34682eb044a08bc11880630ef2074418495bb021a103404d927d2af9018e04a82eb044a1a3434582f50016000c00d8d0305b24c84034807100fa12dc1a5927d0962026c04e863f077e0b7c2fa836900c5027616c8095013a0edc141409d844a065c60782bd03c9026e04a82d905520974350951480fb340c1758231003901c61aa833a80d30bac117863b015206dc2bf804f218d002e0018d030a7a0b9c08d811505d610341178317066e00f419581af1112027444c400380060574005863b0152599c37c835d0a0e026a005c003058e057400582e90f3e03540348187066e030c15d406980e20bd4001815d058e002c174879f2a920b6413b809507ca022ca9191e52a96231c154832b08ca0854034868b0d1a1034a2785f480e3000c0ae82e68017000c163815d0df21b9417382d904ee000c163815d05ea002c12c81891a1e06840388187288a486a038c09507ca552c15486b528762552005c15d05d5000e16c809500ce09dc03880030456062c0f4854907d255d415482eb044a08c495b88090fb2046c00583b480e3019c00182d9012a190c03881e707d21a1c402811f0f820a6c42d8b5e80e3025432182d90a920bac11292f5044d000e0e78071029e019c2a48095000601f442487d32c820bcc0f1407d85b216ac2a4964d1b7e07a417a82e5044a047c03e80c880e315240a782d900e207343eb87d31002)))) (q (q (ReplayFast.packedGroup 6 0xa9c2a08031003e1b1c15586e12462022cb6581192d5a034471a81cb05cd00c600186e101424eb2009c4cf00250066910808c8027000c26886e3265e1e04a1b8013003e0064a9b80311452017615582688063000c370808b003e1b3c36986b1218a07849fd825a8033000c26882a70dc24cbc3c0943700321b3c3698003003e1ac40458427046e07849fd8031028e03b4001801f03c2518c02e4031a7f60d3412d40198556000c26886e10dc6022c00c86cb0d5a00c403783e28063508c0c840198116006403c82ac8033000c2688781286e1b8404592310032567c07680c1028e0ebc1a98015802a000a00cc00309a21b8491886e30f0250dc0098d1b0116007c394827b207627bc0a383af06a6005615686c70d1d004e001808b003e00643a886e30dc2004c918837b00820134023872904ce09ec93789ef075e051a009c0030ea214e437180170026005410480190116007c020804d008e00c43948267074e09ec8f6404f80061b2c35681908063013c24981468037021c0384003803609d404a800300c6025c16c869301ca1b743c9803103a60214001807c8063006c16c808100f5006e00180310036008c0458079000609ac0c6861912fd02860458078812b000c0184085800603c2040c00304be025c16c826b03b60bd4349815b05ca0894777407d84d60be203dc03301ca1a4c001935d01e100de0088e3c805700241d9400789aa0612001c05f003600e4011800300c6001c13a82a9005642343fc80a08057006c04587e3053d000e01c80630006006c0118dc50116046409f82d9010a032c015803700fa04d40b682a300f604b4733956b1ce501f6072801b011638cc3f2829e806f018c0ed402b803600e4001806300460a92001c039010a020400d802304ea025416c808b1a06000c2c1812100fa0a9c01b80a900560dcc2d7839b06b204fc1f2832b055614142d5801b0116032c05986430c3a20243f4829e8167006c045821d02d654140c540a9805e0584034407d8102006c045824d00060484681858305b202542d5802304ea04644998f9102c61e1c1cd8359044a0f9403e88090fb2085ca0483b48103006c0128205023e0202042c01b0a72047c01c8023256a18f400d8d031d420814040c23102c600da03dc0810369006e06e8063003601ec11a80b702023a640ed40818a9a04d200dc2d90152021407786a50036056c06e803301be00e41b480b3039e001c0a0808110b502ce06e801b02b60da40548033019211e406584c9047207d43e187bf04da076c3d887e5058e203c8e183e5076102a608082d901ba128404280ef0d4a006c0ad80332a3202063e08080810b037400d815b01be4c7c16c81ff1b060252040c3130129006e04083e501be006caea863b007242740428173012a340c0948037040e0b6405482e705d60ce417a82251fa502a60948d0302be05840178371243e044445e408581b600ca040c0330102036c681803705b2081c0ff80df00be18ec0e381290066025412586871002073c077884d254a5934042854504da02cc0f740818c76037c84e8172803718ec06f80390066006c85680a90a860204079829901c20dc45e483e5012a50240e740f3810e0d7428340e1864e1cc2040c55d06620cbc155808081bf00cc06e806303b603c403180e50062037c34a935d01e5037e17a82e7029e018c07282350d2a0ca406540db8c860252064c15b0a520372061c55516e102b6056837d072238e2056c3971c7d02360f082ca81030e541344037806200dc0af8300806f00c401b82ff1da101a619b964b007900de156803105b208d401b8069039e048401c8c2306de08c4a1f406980620a9c04a85ab0072020403480310af64c7c045817d0072008c0908009012a0ab400182e505ea0c8413080ad1f5a0ecc1f294830c3902062bd803100720a9c04582ad0196000c0728081037601a417282eb0642053c130808d02e21d243f6829e80d308c4137403785b20ab4018931f178e025406580390006039492d8169044a030c03480c90fce201495b906f07ca02040dd858d08de036c1df8479006d036e31d8129087d032616c80e50f820374264835b06d2056c31d812902cd01a601882250006496caea80950196039412c8047005e2a7408682e705ea1574094959f01820fe4199854501921f0403482df044d01a626284c90cfa01a2064c0950fce201483791530101030e11280030062025416c803901ca073c4409223038e0f048a582590192030c06e40c982fa16ac065880510964adc0a1816b03d24fe410e40c38f824cfc08040318062022c06182d9012a08d4001829d0b561a4c00180e50fba2074400908d02861a8c0804031818608d404a803101920b64349800301ca1f7440085ab0e9a089417282f5059d0326001829c806300c406182d90006039414e82708063030c04a80c91646000c0b282d900622c9435193f701af1f0418940c98006032417781da81930b643498235000603943ee88011092030c04a85ab02861a8c0188100818708d404a82d90d26000c07281d904260bbc3ee881d0fd61e1436e8801211a1f043a480c3079a0aa411580950006000411d80c901160484611821d0316067c06540c98002000c0ec82ef0d26039406b818b01920d6c141819502de023412a95ad02ed032626480c8818708d400180e505b2) (q (ReplayFast.packedGroup 6 0x1c7fc8003001e277c00f80391c6a0c2c1d781a706a20ccc014901a80f7196c71a8ff880cf070c7fc4057801e170411085ca801f018400a80cf001e02fc01c8d57055a4c847c78161246a01340ae8123004654fc10c400f801e00e406580670051003e00180cf01a600e41af80570006001c7fd827f017e0cf41568f8f246a003a033c00313ae00e46ab80bf055a48d47c7953e80af007c6ab40078006007c0018007070a000c00382f50d620b4c16880032762000401c8153011648bc09b81392d961b7c37094b904fa07c49d08cfb01a60134892801d02760994a1e817f2435001e00180151a060bd4173810b055a0b940f9804d005e07fc01c9139224a029c11b80070dc2019c30686c312020b0c049807b05ee015a03dc003002a019c30685f705ea0b9415681ff044a0d3c58c8bf51629019e00182f5055a0b940f9912503fe07dc173803927c61b449aa869700ce38840198b19078e130a033c00305ea0b9c9f1935521a20b940fb85f30739001e00182f505ca0ab40f9804d014e340c173810b005e1b4c37280070302496a01cc003055a00e417a801505ce0b94681810b03e60134611802f014e2f4492d40398072018600f80028073000c01c82ad25ce3fe49fa8725246a16d412d404f800600e437989f10b4900e64fa8002805315542a48b6c802b508c01c8001009e005468780fd0175005600a8028809f013c04040158006013c3af801521ea018401c94628053000c027806700c200a400a80390002041c1de807b083610ac37996d7264233b408581cb03660542027c00300c200a401c80010d5e3e3c027407b885a516a033c003002a01ec9f5806700c200a401c9423058901ee00180670ebe01ec03e408180061d7c0148015010202b4808408180061d7c00a8081015a000c3af80291c6d0206001875f00520df41c3900c80fb01840148015007200047c7942301960784a3183230776385c1be8f6a80f7000c00a90f480cf000c00a80670ebe43d42494067800600549f5849280c3000c0148015007200047c79423019601ec9f5807d010202140338ce300c2087c4f1837d1305019e001801500f64fac03340618006021401c8015005200047c79423019601ec9f5807d01021abcaf78ce3011e4f7425b84f112524c840ae835f08da51141c589e300660d94030408f811e000c08d8001007201f400a807b27d6340c1558115003a10341d1815502f605fc9b580d8811f000c00a807b27d60032042c003002a00a408f942300f64fac03e80810d5e0214725916301d6023a042c0850129025e0e08b12812b02541c894231cb1025601494231ca1023eb338380810b000c03d801527d6124c033c06700190206040808506ee3942042c0031ca602bc07581dd1cb502061ba835720b101f60659423000200e47c7811f005200540d6832300fa51fc1bb83751c6d01f600182ad00f61abc08f937680f7000c0659423000200e47c7811f0ebe06b4a9f404f89de13b449480708053000c027802900f21abc93e801527d6022ca11800100723e3c681807d2b3228e48b591dd054208c400e93210226572c21d80cb20260ee403d407d8006005401480790d5e013c93e93eb0116508c00080391f1e00cc065806b202619843348365028a511c2ef826d170a08e45b0404f80060054014807927d600e40008d0f008f05ec0f04029800600549f180288063177c046402980060ab4026801500720004af78d0300521ab41d686d5072603049048406805349f4ac995e32bee03448d09140802b00e40008f8f002a184a00cc653069e051200ac0030052006403c86c7029a022c3648039000257bc8c795cb12f600540188123008e01c40688929009e47740e287291bd60784065946500f740ac7b1404f8006006403c918f12f61b24014801504da00e400095ef0d8e0534018808b2baa013a038c1df2641013e06a95b68063000c681801d03fa08cc118800d0a7a03ec32c8889223a543a014c2ab0033006400181b3055a340c30990bd0d5a0a4c9bb4019a846096c0018039000206b408f81a903c1004e001860d2379004600186e1003e022c29f85390a820a9c00386cb0d161a5c35686b1084e0784009801908de445405892992d2e35040088029006215547bf8f490cc23e02018c003003e07844068555006237bc1238cc8806315546f78701048e31aa014cb2516e200a46ca8c5905ee0902014c6451f063d342fc9034802314644cc84bf04e60ae400886930bf2191440b8b2480331b84003808b0032013c26783e28033000c37080070d961a2c3698541002614e400f808b0d5a0a8403c8f070032432a008c4bf04e6191428c899905721a4c31b8555002200a417691f280531554253842700520b3427b402999222a3c613808f025a3e3c7394011885247ca003c0030dc2001c367868b0026001c1538541055a00a4892400780061b840458011000e45340a44007802246542658003006200441e783d70a7e150407684cf003e14e43709231054e022c2608013054242fc060883300c63f7c7ee8fe71d2e3b740038fea80c7000c6a0801f013e1a243498063101a2a1c11e8a9280c7000c00f803328c60b04b288479048d004600184cf003e150429c81e10a7e022c26580130542018c0a391f50022032c035946500662efc34482c12ca21a4c41c40638006) (ReplayFast.packedGroup 6 0x2ee32b8000816f02ec0004069816e0002033c07d06e613340338023002201a40bd804700af00ec02b406780fa008c1b980672872045405980fd00c10456071811480cf0f4408f808b0142019c077405d80ba04c6032801482273f7c0988fea80bb00040a080af019202f436f80a10226060c02e403795ea2c3401b88531755050605780c9017a0034050413fa2f20bdc576413d819601ac1a08144821b02f40bc40e981520434074896682732bfc01a82950065039604f854d024d025606f8094818711dc182836b155d000e9208003074618f424780e480f3490431e402981860002007c0b100f100260458011001e03d485f919501ca030409c80091066047c04080291ee504e609c8011001e03d407280cb217e022c26883cb1f5a3dc4828906509aa04ee5b681c1015104e6007801101ea039404596d91d82047c040400f801e396209bc01101160ebc91c8a1c80c301842da407180c201c209ac061061d0236030808c80b7018402d40039502000a099c06104e504be03091de813f018404f412980c24f0a093c0612ca1048e03082b8823b018415a411780c21a2208ac0612d25044e030860a822304bc00140cd80c20332087c0611a1d04360308280800b0014001410780c228e2082c061177d040e0309172820301848e840ff80c238d207dc061133903ce0308a9a81e3018425f40efacda000a076c061207503ae030946481d301844cb40e5a806000a071d111000503869f5800281bf018439240dd80c2511206dc2dd00050366af8800281ab018499040d3a32e000a067d23100050326365800281871b2400140bd8de6000a05dc6c7000502de362800281671ac400140b18d5e000a057c6ad000502b60308b2a8157018445d40a980c22c92053c0611645028603081e080db018459740658c1a000a02fc061054100f60308b28806b0184596402180c22bba007c03b00c20084065800f0116047c9fd803d14962924529803105ee04b4778403180c21a7a010cfe7001e00c404e80cb0006018400880230116038c7ca803503d6019403682af0e1e4fec38c8755023e00f4101820114a6484c010812d0de602ac737402180c247f4a31802100bd01960718035021e0412018c00f051e00c401d80a109620192050c0030002183436392ad1f690196001803b0066183400086c901160194004822d06fe0cfc1a48fb71f721914061402783f2009a018c06507c60f8401d8061099a0dcc045800100620d2491c926d29b238d47db8fb90dd23eaa018c00300c20b7408f8030813b0aac000408180c2518a028c00327d60142007c0810196018404e81c1164608e4007857b05ce0574a31409d801e15ec1738f71008f0184023405585ce0b9468182310b66007402a400f80c215ec01d8725012a0bd47b880610af607540658263007651940e08b23160e2c9411c86a504da003c7c2409580c24a1a049c061007657ba042c06100761c942da408180c2000c00a803b2bde3e3c7da8f0b01020bd415982e505ce2c4c16e8b17009e023c06080330cba0212027c061009d023e03080ba8103018401d8f8f1e1657bc8168725011e0202025c0032806168c0258284811f018401d80010df6013a040c0cb00761e840098033170a2e1c2fc8080810b191483440818c5e137a003c0d10182034c22f800680fb022c03dc0790001002e2a0808b0012057417d833705d611945e5800a80cf018454d81a3250500f601d803d009a022c9fd805f00af000c03086f30022008c68186e51d4218f4102823113fe015a02fc06103c2022c592815728c60d12026c061160d00f601e8067009a1a4c58a404d809a017c03d404d8046013203dc00305de008c03d810314fd01ee8bc87eb0f1600cc17a858111662c4c57692411d41019e030803d05de008c045857b037a149c0f08ded009a5494587404d856230f461b403d807a0bbc026870100bf06e40ab404d8a8a0bdc0088023011601342aa80670d26017c50c8d250c6a21d202fc00300c2004402f4067800601846c7805f8de607242da859e809b01842a2802301d2053c026805f2b2e28ac4cc81332a364e7a02fc0610d2647f45a7863528c6413a02bca3904c10136001806100221bcc75d83990b3d00f6a2e85450a9203a40a783348077000c16d800080430bdc010403984da003a01bcaf50c6e2d82007c5450a920b1c05e4007920a00aa000c003001e1ac4000803727c6183403e96cb000e032c033807b007607fc0218ff922b60b5402f8039245e4dcc370805703823d5c4e78d570b1e0b24066826d007a221c20540438f462d8201bc003001e01f4b65804d022a032c02f80010d6200e4436843d1912183489280430d9a0944914890f12020e6c18b83dd084e00a4b4991f5006d01f6001800f070a020403e40839b72294499b8a528103000c007805f00f61f5436f936708a6054a03ed1c100f7000c007808b0105019e001800f007600e45c280072d9607fc9938385170d015e59693271655007e2e687f30139003e02b801f001e001c01c80cb00ce1954392830b03420ab491a953e80cf000c4eb88cb01fd007e00a8003001e001c00f89d700ce44d47fc40678006007c4eb86af001e083402b86551a060c2c86a81a7055a440c02688de80af001c7fc401f800617040078007003e01ec001801f000e00e403380570b82))) (q (ReplayFast.packedGroup 6 0x4c9c4288afd0f26003c18c81c103722e1452c853d213e4b248a2810c801f0004019800700160bdca3e884d0e0a21248b780030bee016400a932715fa029403282af005202dc36c82ef1022296418a90ad16a247a43298b9101ce16740ae810f1ed100365c78e23172d002e0038033000617dc056801f00d9001e019800d00161b6c007852b007601345768a49052a001a007c00100762c32006c001000600a4005851900762c3429490c31615002e019800300762c5401d85f7001600540328b1903da2c5a005c001161a17dc10590e7162e019403f40038006032a004c03b178d000e00780090082432c07c80c1219a002c01d8bc7001a0b94118822f01da0044019804b0005004668180b101a6053436f85b30092026446f400f801e0034005865300762f1c6818145002202c4070814d0142046c0ba40118002002400682e700762f1c0058653001e05140ce82e5045e340c00a80330006044444080910211003e005834e801b002c1a7803b001a025401880df0016194c0048bc7001e034c0a286df0091003e006803300060022006c0010076037c005865300122f1c00a80e102220244865834f010a0512005c0090066005406d803b01262f1c009800380762f5426180030002029c5af8b0d03362d6a001c00103aa000c5b68b890d46035c99f40038002214c001821b266e190c03382f700d9000e00081d5015204ec587813516e61a94041809b100e0f9400140098066005401d805f0012038406d800b1fda0ea4006812d27f63b72006c0e100a217e45b7400b802a002406d8117027202942fc865320e50026000805f007600540ea800d014e002c0938009001e02a407284a10436019c3319452801f000408080a703aa00ec04e8f99001e127c97182430041003e0d281390ca60294839400980020034053801500be002c0938117007617e40c986690272027c11c8008801702b400080a703aa00ec055803d009a1a947f685f9032600d405480af00160e8407595f5126e09b4aa285491e1d003600081d50076003c34a80110c5e003414a82ed2bc2563404b400d800200ec00780110c5e1a540ea800d00b62bb40e0819b0d4a0bdc4e7813f100e027c01c8104801b2bec000862f0d2a075401d81c12bc20bbc00b800d14c5005e0e0862f0d4a0bdc403831d00a615442a9878b0f1a1e2423e87f10f7e1ccc3bf908d099213140a594ed06da0d843408685094a192432f85b9056e07ac0fd40118d2a045c57e800103aa18cc176958d01125782007c00103aa00ec5af81c1006d002e4e7800984da0692003c695049200b428e815c800715142a481868003009c000808b019e01ea000c0090006038c000811f00ae000e0038003284203dc001800700ea00fc045800b075a047c0048027001e03a409986a7002e00441b38f931d4e3f8412281231c8a098407d89ed0186089407886410ff60472007c0070116002c1d68003001e006c7b8800f06f20e4466b8f608037003c0048f7a802f022c07483670012414c008d58901e1002e0038003018201da003c0070022005c26883730046009c3728d0300f23e42003c0030022005c0138009019202cc02284d08007022c03d8007002e0024013808b00220324268875101660dcc001800b2c75000e00b801109a20dcc0138009019202cc3a880070006002e06380d101fe05d40958009004e032405980ff05cd000e001802700120324059802323ea0352001c017002213441b980270012032405987510046001c0078087021600bc8fa84990396037c00140078012022c003802b13be01f41ef8373024a0f82003c00b001e0024045801b08d2001c2368025077a03a40998367014a417482a83871ca90096004808b06c5006e04585048017009c93f800b0019003e00d8541002e003a00dc0170036003e268800f00f9006e29c80a0802f009c06c8009804a13340088063003602dc03e83d10012005c013924f06e6033c045803b01763e449d48653020e04f2031c07d004a02dc08f84cd06e6340c7c88119275202d2012c01109a201f40118027013a1b940498d0302424c1431e401780fa009c0678011016e022c00784d1096203d400b8147051603741d74017802201f400784d1096212cc011802701fa023c0318017004a103431e95ea80c701f4008800f01fa023c2688063025e0b9a031cd030ec5009e03e8029011a009c1ef807302424932013c08b017a00a403e8023011a01bc034837b06e6009c08c84cd00c61a3a037d2891f5a1eda031c5b10f0e43a405c84990f6d009e01d806f023201f41bd8069099a008c014811f06e6003c04593fb00be023405e802700c600ac040942b0199018e02f8063022603a4062406f80de01f41b9837b023e008c03486df013a046426680a280df023403e80290dbe0f7c04e806e819b194c0148198818b0c347a1408d80fa00a4046813708ba3c1c01d80ff0182031c03480cd21960f8c26693a905c9023603e8023005202f41cf80ef0172031408f81290932196404640ef80fa0e7c014806905260334347809d012617b48f1944c819b01f4370826e80a7070402992da8113070463340678066190c58c404581be011202ec08900ba4884143865d019a0e0c94c80f3017a06aa007c3730116017400783af0ae649b407780dc801f03d40334001801e0002002c0050001) (q (ReplayFast.packedGroup 3 0x2c0068061033a05ec02380bf03960f0a006c003002a019400c400b8002001400a80b729ee0f3c07a90bf009e15e2003c0030262003c005800700be032c01d8003002a037c042800d00ca42fc03580a50271003e01d8003001e005407f828d00ca196a007c00f0196380402e82e4801f000c00a90bf00ca4882003c00703fe000c081801500ca0d3c32980090002032c01d80b7001a0b9c1728005029a08c402a85b3003a382c2758145033a01c2006c03b01be021485f814480170d3c8184007800e002c17b86a50066000c2fb801500ca00340008003002a214c019800700160bdc0328043019600a42fb805928fa) (ReplayFast.packedGroup 0 0x120004065803b000600a400382f5002a340c17380050216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37227 : (runProg 6 (evenMask 217) (s37227,get4 s37227 0) p37227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h93 h94 h108 h114 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7742 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4853 u76 76) u114 114),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1924,Z5285,Z1924,Z1924⟩,⟨Z2672,(R Z6754 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z4959,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z5588,Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z6929,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4326,Z387,Z387⟩,⟨(R u93 Z1582 93),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2320 u61 61),Z5680,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3328,Z7273,Z3328,Z3328⟩⟩,⟨⟨(R u74 Z685 74),Z4702,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1760,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1760,Z1760⟩,⟨Z2463,(R Z5786 u120 120),Z2463,Z2463⟩,⟨Z3579,Z7487,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R Z7768 u28 28),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z4877 u76 76) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,(R (R Z5307 u117 117) u120 120),Z1954,Z1954⟩,⟨(R Z2743 u61 61),(R (R Z6802 u44 44) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z289,(R Z4099 u114 114),Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4999 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5611 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7012 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4443,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1637,(R (R Z5116 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u62 Z2358 62),Z5715,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R (R Z7349 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4749 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1799,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1799,Z1799⟩,⟨Z2504,(R Z5808 u120 120),Z2504,Z2504⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3878,Z7810,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1082,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1082,Z1082⟩,⟨Z1975,Z5465,Z1975,Z1975⟩,⟨Z2826,(R Z6847 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4146 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1374,(R Z5025 u117 117),Z1374,Z1374⟩,⟨Z2136,Z5630,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7197,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4543 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5133 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R (R Z5739 u114 114) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,(R Z7434 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z777,(R Z4773 u76 76),Z777,Z777⟩,⟨Z1831,(R Z5243 u117 117),Z1831,Z1831⟩,⟨Z2613,(R (R Z5832 u117 117) u120 120),Z2613,Z2613⟩,⟨Z3710,(R (R Z7639 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R Z7838 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4919 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R Z5484 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,(R (R Z6880 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5045 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2230,Z5655,Z2230,Z2230⟩,⟨(R u126 Z3202 126),Z7247,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4614,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1720,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1720,Z1720⟩,⟨Z2428,(R Z5762 u114 114),Z2428,Z2428⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩,⟨⟨(R Z807 u76 76),(R Z4830 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1869 u108 108),(R Z5264 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2652,(R (R Z5858 u114 114) u117 117),Z2652,Z2652⟩,⟨Z3756,Z7716,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z7746 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4857 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1929,(R Z5289 u120 120),Z1929,Z1929⟩,⟨Z2680,Z6768,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4050 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z4981,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R Z5595 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z6944,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4343,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u93 Z1591 93),(R (R Z5090 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2334,Z5691,Z2334,Z2334⟩,⟨Z3339,(R (R Z7279 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z702 u94 94),(R Z4724 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1764 u114 114),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2478 u64 64),(R Z5792 u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3614,(R (R Z7518 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R (R Z7778 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z4881 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1960,(R Z5439 u117 117),Z1960,Z1960⟩,⟨(R u62 Z2777 62),(R (R Z6814 u44 44) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R (R Z4122 u20 20) u84 84),Z293,Z293⟩,⟨(R (R Z1234 u84 84) u120 120),Z5005,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2097 57),Z5617,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R (R Z7023 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R Z4458 u120 120),Z499,Z499⟩,⟨Z1641,(R (R Z5120 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u62 Z2365 62),(R Z5721 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R (R Z7379 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z5215,Z1814,Z1814⟩,⟨(R u57 Z2509 57),(R Z5817 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R (R Z7814 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1098,(R (R Z4906 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R Z5469 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2834 63),(R (R Z6859 u44 44) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4151 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,(R Z5030 u114 114),Z1384,Z1384⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5635 u120 120),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3115,(R (R Z7211 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4570,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1692 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),(R Z5744 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3458,Z7441,Z3458,Z3458⟩⟩,⟨⟨Z782,(R Z4777 u76 76),Z782,Z782⟩,⟨Z1847,Z5249,Z1847,Z1847⟩,⟨Z2629,(R (R Z5839 u114 114) u117 117),Z2629,Z2629⟩,⟨Z3716,(R Z7651 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3982 u76 76),(R (R Z7845 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R Z1128 u94 94),Z4926,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5490 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,(R Z6907 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5052 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2237 u108 108),Z5665,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3231 63),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z655,(R Z4625 u114 114),Z655,Z655⟩,⟨Z1729,(R (R Z5155 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2434,(R Z5768 u114 114),Z2434,Z2434⟩,⟨Z3522,Z7467,Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4835 u76 76) u120 120),Z811,Z811⟩,⟨Z1879,Z5269,Z1879,Z1879⟩,⟨Z2659,(R Z5866 u120 120),Z2659,Z2659⟩,⟨Z3762,Z7724,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7752 u28 28),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R (R Z4864 u76 76) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1943,(R Z5294 u117 117),Z1943,Z1943⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6783 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z268,Z4063,Z268,Z268⟩,⟨Z1184,(R Z4985 u114 114),Z1184,Z1184⟩,⟨Z2074,Z5601,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6976,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4359 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1609,(R (R Z5094 u20 20) u84 84),Z1609,Z1609⟩,⟨(R Z2344 u125 125),(R (R Z5702 u117 117) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R (R Z7287 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4739 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R (R (R (R Z5179 u20 20) u84 84) u114 114) u117 117),Z1773,Z1773⟩,⟨Z2488,Z5797,Z2488,Z2488⟩,⟨Z3618,(R (R Z7548 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R (R Z7793 u44 44) u108 108),Z35⟩,⟨(R u93 Z1054 93),(R (R Z4886 u76 76) u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1965,(R Z5450 u117 117),Z1965,Z1965⟩,⟨(R u62 Z2786 62),(R (R Z6835 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z297,(R (R Z4131 u20 20) u84 84),Z297,Z297⟩,⟨Z1353,Z5010,Z1353,Z1353⟩,⟨(R u121 Z2117 121),(R Z5621 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7031 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,Z4523,Z515,Z515⟩,⟨Z1651,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1651,Z1651⟩,⟨(R u126 Z2377 126),(R Z5728 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7397,Z3428,Z3428⟩⟩,⟨⟨Z758,(R (R (R Z4760 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨Z1818,Z5235,Z1818,Z1818⟩,⟨(R u121 Z2548 121),Z5821,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R (R Z7614 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R (R Z7823 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z4911 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5474,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,(R (R Z6865 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4162 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1389 u89 89),(R Z5036 u114 114),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5640 u114 114) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7234 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z620 u29 29),Z4581,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1700 65),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2409 63),Z5753,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3472,(R Z7445 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z4782 u76 76),Z788,Z788⟩,⟨Z1856,(R Z5254 u117 117),Z1856,Z1856⟩,⟨Z2635,(R Z5844 u120 120),Z2635,Z2635⟩,⟨Z3733,Z7677,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3999 u76 76),(R (R Z7850 u44 44) u108 108),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z4930,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,(R (R Z5495 u114 114) u117 117),Z2036,Z2036⟩,⟨(R Z2904 u64 64),(R (R Z6913 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4194,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1520 62),(R (R Z5061 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2241,Z5670,Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7260,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z674 u10 10),(R Z4639 u120 120),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1739,(R (R Z5160 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2449,(R Z5774 u114 114),Z2449,Z2449⟩,⟨Z3531,(R (R Z7479 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4840 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5274 u120 120),Z1899,Z1899⟩,⟨Z2663,(R Z6493 u28 28),Z2663,Z2663⟩,⟨Z3776,Z7730,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7761 u28 28),(R u65 Z23 65)⟩,⟨Z961,(R Z4869 u76 76),Z961,Z961⟩,⟨Z1950,(R (R Z5299 u114 114) u117 117),Z1950,Z1950⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6789 u44 44) u108 108),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,⟨(R Z1203 u20 20),Z4989,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u120 120),Z5606,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6990,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4434,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2348,Z5710,Z2348,Z2348⟩,⟨Z3373,Z7304,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4745 u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1793,Z1793⟩,⟨Z2500,(R (R Z5803 u114 114) u117 117),Z2500,Z2500⟩,⟨Z3635,(R (R Z7562 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7802,(R u1 Z41 1)⟩,⟨Z1077,(R (R (R Z4891 u76 76) u114 114) u120 120),Z1077,Z1077⟩,⟨Z1971,Z5459,Z1971,Z1971⟩,⟨(R u62 Z2792 62),(R Z6843 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4139 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),Z5019,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),(R Z5626 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R (R Z7184 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z538,(R Z4530 u114 114),Z538,Z538⟩,⟨(R Z1655 u94 94),(R (R Z5129 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2386 126),(R Z5734 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7412,Z3443,Z3443⟩⟩,⟨⟨Z770,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z770,Z770⟩,⟨Z1824,Z5239,Z1824,Z1824⟩,⟨Z2582,(R Z5826 u114 114),Z2582,Z2582⟩,⟨Z3691,Z7626,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R (R Z7828 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R (R Z4915 u20 20) u84 84) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z5478 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6874 u44 44) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5040,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2212 u44 44),(R (R Z5647 u117 117) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3192 62),Z7241,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u93 Z631 93),Z4595,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1706,(R (R Z5146 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u63 Z2417 63),(R Z5757 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3498,(R Z7450 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z800,(R Z4808 u76 76),Z800,Z800⟩,⟨(R Z1865 u108 108),Z5259,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2646,(R (R Z5853 u114 114) u117 117),Z2646,Z2646⟩,⟨Z3739,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4018 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z4934 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z5500 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2937 57),(R Z6922 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1571 63),(R (R Z5065 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2310,Z5675,Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z7267,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4679 u114 114) u117 117),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1751,(R (R Z5165 u20 20) u84 84),Z1751,Z1751⟩,⟨(R Z2453 u127 127),(R Z5779 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3547,(R (R Z7483 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4847 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),(R Z5279 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2667,(R (R Z6673 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3784,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R Z7743 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4854 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1925,(R Z5286 u114 114),Z1925,Z1925⟩,⟨Z2674,Z6757,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4035 u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z4964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,Z5589,Z2056,Z2056⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4327,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1584,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1584,Z1584⟩,⟨(R Z2321 u61 61),(R Z5683 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,(R (R Z7274 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4710 u117 117) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1761 u114 114),(R (R Z5170 u20 20) u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2469,Z5789,Z2469,Z2469⟩,⟨Z3602,Z7488,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7772 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z969,(R Z4878 u76 76),Z969,Z969⟩,⟨Z1955,(R Z5308 u117 117),Z1955,Z1955⟩,⟨(R Z2744 u61 61),Z6805,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z290,(R Z4107 u117 117),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),Z5000,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5613 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7014,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4447 u114 114),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1638,(R (R Z5117 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u62 Z2360 62),Z5717,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R Z7354 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,Z5212,Z1805,Z1805⟩,⟨(R Z2505 u108 108),(R (R Z5811 u117 117) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3649,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7811,(R u65 Z64 65)⟩,⟨Z1087,(R (R Z4899 u76 76) u117 117),Z1087,Z1087⟩,⟨Z1976,Z5466,Z1976,Z1976⟩,⟨(R u63 Z2827 63),(R (R Z6852 u44 44) u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4147 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R Z5026 u120 120),Z1375,Z1375⟩,⟨(R Z2157 u44 44),(R Z5632 u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3102,(R (R Z7198 u44 44) u108 108),Z3102,Z3102⟩⟩,⟨⟨Z545,Z4548,Z545,Z545⟩,⟨(R u1 Z1666 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R (R Z5740 u114 114) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,Z7437,Z3454,Z3454⟩⟩,⟨⟨Z778,(R Z4774 u76 76),Z778,Z778⟩,⟨Z1834,(R Z5244 u120 120),Z1834,Z1834⟩,⟨Z2619,(R Z5833 u117 117),Z2619,Z2619⟩,⟨Z3712,Z7641,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7839 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),Z4922,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5485 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z6883,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1487 93),(R Z5047 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,Z5661,Z2232,Z2232⟩,⟨(R u126 Z3207 126),(R Z7248 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,Z4621,Z647,Z647⟩,⟨Z1723,(R (R Z5152 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2429,(R Z5764 u117 117),Z2429,Z2429⟩,⟨Z3517,(R (R Z7464 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z808,(R (R Z4832 u76 76) u114 114),Z808,Z808⟩,⟨(R Z1870 u108 108),(R Z5265 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2655,(R (R Z5860 u114 114) u120 120),Z2655,Z2655⟩,⟨Z3758,(R (R Z7719 u44 44) u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R Z7747 u28 28),(R u1 Z15 1)⟩,⟨Z917,(R Z4861 u76 76),Z917,Z917⟩,⟨Z1931,Z5290,Z1931,Z1931⟩,⟨Z2683,Z6773,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4051 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z4982,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,Z5596,Z2067,Z2067⟩,⟨(R u121 Z2956 121),Z6945,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4355 u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1604 u127 127),(R (R Z5091 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2336,(R (R Z5695 u114 114) u120 120),Z2336,Z2336⟩,⟨Z3341,(R (R Z7283 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1765,Z1765⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5793 u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7779,(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4883 u76 76) u114 114),Z1046,Z1046⟩,⟨Z1961,(R Z5440 u120 120),Z1961,Z1961⟩,⟨(R u62 Z2780 62),Z6818,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R (R Z4123 u20 20) u84 84),Z294,Z294⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5006 u114 114),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u57 Z2100 57),Z5618,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z7024,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z500,(R Z4459 u120 120),Z500,Z500⟩,⟨Z1642,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1642,Z1642⟩,⟨(R u62 Z2367 62),Z5723,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R (R Z7384 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,(R Z5218 u117 117),Z1815,Z1815⟩,⟨(R u57 Z2512 57),Z5818,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7600,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7817,(R u65 Z68 65)⟩,⟨Z1100,(R (R Z4908 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1986 7),(R Z5470 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2836 63),Z6861,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4154 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,(R Z5032 u117 117),Z1385,Z1385⟩,⟨(R u74 Z2169 74),Z5636,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7217 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4573 u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),(R (R Z5139 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,(R (R Z5747 u117 117) u120 120),Z2406,Z2406⟩,⟨Z3469,Z7442,Z3469,Z3469⟩⟩,⟨⟨Z783,(R (R Z4778 u76 76) u114 114),Z783,Z783⟩,⟨Z1848,Z5250,Z1848,Z1848⟩,⟨Z2632,(R (R Z5840 u114 114) u120 120),Z2632,Z2632⟩,⟨Z3718,(R (R Z7663 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,(R Z3983 u76 76),Z7846,Z163⟩,⟨(R u7 Z1132 7),Z4927,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5491 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2899 u64 64),Z6909,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4181 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5054 u120 120),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2238 u108 108),(R Z5666 u114 114),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7254 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z666,(R Z4626 u114 114),Z666,Z666⟩,⟨Z1731,(R (R Z5157 u20 20) u84 84),Z1731,Z1731⟩,⟨Z2438,(R Z5770 u117 117),Z2438,Z2438⟩,⟨Z3524,Z7469,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4836 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5270,Z1893,Z1893⟩,⟨Z2660,(R (R Z5869 u117 117) u120 120),Z2660,Z2660⟩,⟨Z3763,(R (R Z7727 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7753 u28 28),(R u65 Z20 65)⟩,⟨Z943,(R (R Z4865 u76 76) u120 120),Z943,Z943⟩,⟨Z1945,(R Z5295 u120 120),Z1945,Z1945⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6785,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z4071,Z269,Z269⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨(R Z2077 u120 120),(R Z5602 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6978 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,(R (R Z5095 u20 20) u84 84),Z1614,Z1614⟩,⟨(R Z2345 u125 125),(R Z5703 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R (R Z7288 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4740 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R (R (R Z5180 u20 20) u84 84) u114 114) u120 120),Z1787,Z1787⟩,⟨Z2489,(R Z5798 u117 117),Z2489,Z2489⟩,⟨Z3619,Z7550,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7798,(R u1 Z36 1)⟩,⟨(R u93 Z1060 93),(R Z4887 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1966,Z5452,Z1966,Z1966⟩,⟨(R u62 Z2787 62),(R Z6839 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z298,(R (R Z4132 u20 20) u84 84),Z298,Z298⟩,⟨Z1358,(R Z5015 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z5622 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R (R Z7032 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z518,Z4524,Z518,Z518⟩,⟨Z1652,(R (R Z5125 u20 20) u84 84),Z1652,Z1652⟩,⟨(R u126 Z2380 126),(R Z5729 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3434,(R (R Z7407 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z764,(R (R (R Z4761 u20 20) u76 76) u84 84),Z764,Z764⟩,⟨Z1819,Z5236,Z1819,Z1819⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5823 u114 114),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3677,Z7622,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R Z3895 u76 76),Z7825,Z88⟩,⟨Z1106,(R (R Z4912 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5475 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6867,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4165 u20 20) u84 84) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1390 u89 89),Z5037,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2189,(R Z5641 u114 114),Z2189,Z2189⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7238 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z625 u29 29),Z4582,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1701 65),(R (R Z5143 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2411 63),Z5754,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3473,(R Z7446 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z794,(R Z4800 u76 76),Z794,Z794⟩,⟨Z1857,(R Z5255 u120 120),Z1857,Z1857⟩,⟨Z2642,Z5845,Z2642,Z2642⟩,⟨Z3735,(R (R Z7683 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4006 u76 76),(R (R Z7851 u44 44) u108 108),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z4931 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R (R Z5496 u114 114) u120 120),Z2038,Z2038⟩,⟨(R u57 Z2933 57),Z6914,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1521 u26 26) u29 29),(R (R Z5062 u20 20) u84 84),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2295,Z5672,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R (R Z7261 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z675 u10 10),Z4642,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1740,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1740,Z1740⟩,⟨(R Z2450 u127 127),(R (R Z5775 u114 114) u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3534,Z7480,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z4842 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5275,Z1902,Z1902⟩,⟨Z2664,(R Z6557 u28 28),Z2664,Z2664⟩,⟨Z3778,Z7731,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z4872 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R (R Z5300 u114 114) u120 120),Z1951,Z1951⟩,⟨Z2735,Z6790,Z2735,Z2735⟩⟩,⟨⟨Z286,Z4087,Z286,Z286⟩,⟨(R Z1205 u20 20),Z4991,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2081 u120 120),Z5608,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4435,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1630 u64 64),(R (R (R Z5099 u20 20) u84 84) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2351 62),(R Z5711 u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7305,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4746 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R (R Z5185 u20 20) u84 84),Z1794,Z1794⟩,⟨(R Z2501 u108 108),(R (R Z5804 u114 114) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3641,(R (R Z7563 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7804 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1078,(R (R Z4892 u76 76) u114 114),Z1078,Z1078⟩,⟨Z1972,(R Z5460 u117 117),Z1972,Z1972⟩,⟨(R u126 Z2818 126),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4140 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),Z5021,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2126 121),Z5627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7186,Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),(R Z4539 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1656 u94 94),(R (R Z5130 u20 20) u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2388 126),(R Z5735 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z771,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z771,Z771⟩,⟨Z1825,Z5240,Z1825,Z1825⟩,⟨Z2584,(R Z5828 u117 117),Z2584,Z2584⟩,⟨Z3696,(R (R Z7627 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3963 u120 120),(R (R Z7829 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z4916 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5479,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6876,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4170 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),(R Z5042 u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2213 u44 44),(R Z5648 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3193 62),Z7243,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,(R Z4607 u117 117),Z632,Z632⟩,⟨Z1712,(R (R Z5148 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u63 Z2418 63),(R Z5758 u120 120),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3500,(R Z7451 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z804,(R (R Z4809 u76 76) u117 117),Z804,Z804⟩,⟨(R Z1866 u108 108),Z5260,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2647,(R (R Z5854 u114 114) u120 120),Z2647,Z2647⟩,⟨Z3741,(R Z7695 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u76 76),Z194,Z194⟩,⟨(R u71 Z1158 71),Z4935,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R (R Z5503 u117 117) u120 120),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4227,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1572 63),(R (R Z5066 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2316 u61 61),(R Z5676 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3318,(R (R Z7268 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4682 u114 114) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1753,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1753,Z1753⟩,⟨Z2454,(R Z5780 u120 120),Z2454,Z2454⟩,⟨Z3550,(R (R Z7484 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),(R Z4849 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z5281 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,⟨Z3786,(R Z7738 u28 28),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),(R (R Z4855 u76 76) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1926,Z5287,Z1926,Z1926⟩,⟨Z2677,(R (R Z6760 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4038 u76 76) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z4979,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,Z5590,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z6936 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4330,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1585,(R (R Z5071 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2325,(R Z5684 u120 120),Z2325,Z2325⟩,⟨Z3335,Z7276,Z3335,Z3335⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4711 u117 117) u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1762 u114 114),(R (R (R Z5172 u20 20) u84 84) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5790 u114 114),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3603,(R (R Z7508 u44 44) u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7774,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4879 u76 76) u117 117),Z1023,Z1023⟩,⟨Z1956,(R Z5310 u120 120),Z1956,Z1956⟩,⟨Z2772,Z6806,Z2772,Z2772⟩⟩,⟨⟨Z291,(R Z4111 u120 120),Z291,Z291⟩,⟨(R Z1232 u120 120),Z5002,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2093 57),(R Z5614 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7018 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z493,(R Z4455 u117 117),Z493,Z493⟩,⟨Z1639,(R (R Z5118 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u62 Z2362 62),Z5718,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,Z5213,Z1808,Z1808⟩,⟨(R Z2506 u108 108),(R Z5812 u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R (R Z7812 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z4901 u76 76) u120 120),Z1088,Z1088⟩,⟨Z1977,(R Z5467 u114 114),Z1977,Z1977⟩,⟨(R u63 Z2830 63),Z6856,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4149 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,Z5027,Z1376,Z1376⟩,⟨(R (R Z2159 u10 10) u44 44),Z5633,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3104,Z7199,Z3104,Z3104⟩⟩,⟨⟨Z551,(R Z4566 u114 114),Z551,Z551⟩,⟨(R u1 Z1672 1),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z5741 u114 114),Z2401,Z2401⟩,⟨Z3455,Z7439,Z3455,Z3455⟩⟩,⟨⟨Z779,(R Z4775 u76 76),Z779,Z779⟩,⟨Z1837,Z5245,Z1837,Z1837⟩,⟨Z2620,(R Z5835 u120 120),Z2620,Z2620⟩,⟨Z3713,(R Z7645 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z7843 u44 44) u108 108),Z141⟩,⟨(R Z1126 u94 94),Z4924,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z5486,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2890,Z6901,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5048 u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2233,Z5663,Z2233,Z2233⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7249 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨Z1724,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1724,Z1724⟩,⟨Z2431,(R Z5765 u120 120),Z2431,Z2431⟩,⟨Z3519,Z7465,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),(R Z4833 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z5266,Z1871,Z1871⟩,⟨Z2656,(R (R Z5863 u117 117) u120 120),Z2656,Z2656⟩,⟨Z3759,Z7722,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z4862 u76 76) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1936,(R Z5292 u114 114),Z1936,Z1936⟩,⟨Z2700,(R (R Z6775 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,⟨(R u71 Z1175 71),Z4983,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,Z5598,Z2069,Z2069⟩,⟨(R u121 Z2961 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4356 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1606,(R (R Z5092 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2339,(R Z5696 u114 114),Z2339,Z2339⟩,⟨Z3351,Z7285,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,(R (R Z5176 u20 20) u84 84),Z1768,Z1768⟩,⟨(R (R Z2480 u44 44) u64 64),Z5794,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3616,(R (R Z7535 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R (R Z7787 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1050,(R Z4884 u76 76),Z1050,Z1050⟩,⟨Z1962,Z5441,Z1962,Z1962⟩,⟨(R u62 Z2781 62),(R (R Z6825 u44 44) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,(R (R Z4124 u20 20) u84 84),Z295,Z295⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5008 u117 117),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z5619 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7026,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,Z4462,Z503,Z503⟩,⟨Z1649,(R (R Z5122 u20 20) u84 84),Z1649,Z1649⟩,⟨(R u62 Z2368 62),Z5725,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,(R (R Z7393 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,(R Z5219 u120 120),Z1816,Z1816⟩,⟨(R u57 Z2518 57),(R Z5819 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R (R Z7601 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3884,(R (R Z7819 u44 44) u108 108),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1102,(R (R Z4909 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),Z6862,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4158 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,(R Z5033 u120 120),Z1387,Z1387⟩,⟨(R u74 Z2171 74),(R Z5638 u114 114),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3119 u122 122),(R (R Z7223 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4575 u117 117),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R (R Z5140 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2407 63),(R Z5748 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3470,Z7443,Z3470,Z3470⟩⟩,⟨⟨Z784,(R (R Z4780 u76 76) u117 117),Z784,Z784⟩,⟨Z1850,Z5251,Z1850,Z1850⟩,⟨Z2633,(R Z5841 u114 114),Z2633,Z2633⟩,⟨Z3719,(R (R Z7669 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3990 u76 76),Z7848,(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z4928,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2900 u64 64),Z6911,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4182 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1515 62),(R (R Z5058 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2239 u108 108),Z5667,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7255 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,(R Z4627 u114 114),Z667,Z667⟩,⟨Z1732,(R (R Z5158 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2440,(R Z5771 u120 120),Z2440,Z2440⟩,⟨Z3527,(R (R Z7470 u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R Z4838 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z5271 u114 114),Z1894,Z1894⟩,⟨Z2661,(R (R Z6333 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3764,(R (R Z7728 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z956,(R Z4866 u76 76),Z956,Z956⟩,⟨Z1948,Z5296,Z1948,Z1948⟩,⟨(R (R Z2716 u84 84) u114 114),Z6786,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z270,Z4079,Z270,Z270⟩,⟨Z1197,(R Z4987 u117 117),Z1197,Z1197⟩,⟨Z2078,(R Z5604 u117 117),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6980,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4427,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1620,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1620,Z1620⟩,⟨(R Z2346 u125 125),(R Z5705 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,(R (R Z7289 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R Z4741 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1788,Z1788⟩,⟨Z2490,(R Z5799 u120 120),Z2490,Z2490⟩,⟨Z3620,(R (R Z7557 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R (R Z7799 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R Z4889 u76 76) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,Z5457,Z1968,Z1968⟩,⟨(R u62 Z2789 62),(R Z6840 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4137 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1362 u28 28),(R Z5017 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2121 121),Z5623,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),(R (R Z7033 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,Z4527,Z519,Z519⟩,⟨(R Z1653 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2382 126),Z5730,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7408,Z3437,Z3437⟩⟩,⟨⟨Z765,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),Z765,Z765⟩,⟨Z1821,Z5237,Z1821,Z1821⟩,⟨Z2576,(R (R Z5824 u114 114) u117 117),Z2576,Z2576⟩,⟨Z3689,(R (R Z7623 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,Z7826,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z4913 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5476,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6868,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1391 u89 89),(R Z5038 u117 117),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2207,(R Z5643 u117 117),Z2207,Z2207⟩,⟨(R u62 Z3190 62),Z7239,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u93 Z628 93),Z4590,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2413 63),(R Z5755 u114 114),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3489,(R Z7448 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z798,(R Z4801 u76 76),Z798,Z798⟩,⟨Z1860,Z5256,Z1860,Z1860⟩,⟨Z2643,(R (R Z5847 u117 117) u120 120),Z2643,Z2643⟩,⟨Z3737,Z7687,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4010 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z5497 u114 114),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z6915,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4218,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,(R (R Z5063 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2297,Z5673,Z2297,Z2297⟩,⟨(R u126 Z3303 126),Z7265,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z676,(R Z4659 u117 117),Z676,Z676⟩,⟨Z1743,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1743,Z1743⟩,⟨(R Z2451 u127 127),(R (R Z5776 u114 114) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7481,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4845 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,Z5277,Z1908,Z1908⟩,⟨Z2665,(R (R Z6637 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3780,Z7732,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4874 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,(R Z5301 u114 114),Z1952,Z1952⟩,⟨(R Z2740 u61 61),Z6791,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z287,Z4091,Z287,Z287⟩,⟨Z1210,Z4992,Z1210,Z1210⟩,⟨(R Z2082 u120 120),Z5609,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),(R Z6999 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4437,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5100 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R Z5713 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R (R Z7339 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4747 u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1796,Z1796⟩,⟨(R Z2502 u108 108),(R Z5805 u114 114),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3642,Z7566,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7806,(R u1 Z45 1)⟩,⟨Z1079,(R (R Z4894 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1973,(R Z5461 u120 120),Z1973,Z1973⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z6845 u28 28),(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4142 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z5022,Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z5628 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7191,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4540 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1658 u94 94),(R (R Z5131 u20 20) u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2390 126),Z5736,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R (R Z7419 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z774,(R (R (R Z4766 u20 20) u76 76) u84 84),Z774,Z774⟩,⟨Z1828,(R Z5241 u114 114),Z1828,Z1828⟩,⟨Z2585,(R Z5829 u120 120),Z2585,Z2585⟩,⟨Z3707,(R (R Z7628 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,Z7832,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z5481,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6878 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4171 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R (R Z5043 u114 114) u117 117),Z1427,Z1427⟩,⟨(R Z2214 u44 44),(R Z5650 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7244 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4610 u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1715,(R (R Z5149 u20 20) u84 84),Z1715,Z1715⟩,⟨(R u63 Z2420 63),Z5759,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3501,(R Z7452 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z805 u76 76),(R Z4826 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1867,Z5261,Z1867,Z1867⟩,⟨Z2649,(R Z5855 u114 114),Z2649,Z2649⟩,⟨Z3742,(R (R Z7708 u44 44) u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,(R Z5504 u117 117),Z2050,Z2050⟩,⟨(R u57 Z2940 57),Z6926,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4231 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1580 93),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2318 u61 61),(R Z5677 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,Z7270,Z3319,Z3319⟩⟩,⟨⟨Z680,(R (R Z4683 u114 114) u120 120),Z680,Z680⟩,⟨Z1756,(R (R Z5167 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2456,(R (R Z5783 u117 117) u120 120),Z2456,Z2456⟩,⟨Z3572,(R (R Z7485 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z859 u89 89),(R Z4851 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1922 u117 117),(R Z5282 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2669,(R (R Z6727 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3787,(R Z7739 u28 28),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7745 u28 28),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),(R (R Z4856 u76 76) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R Z5288 u117 117),Z1928,Z1928⟩,⟨Z2678,Z6763,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z4980,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5594 u117 117),Z2058,Z2058⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6942 u44 44) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4334,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1590 93),(R (R Z5089 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2332,Z5685,Z2332,Z2332⟩,⟨Z3337,Z7278,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z696 74),(R Z4722 u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1763 u114 114),(R (R Z5173 u20 20) u84 84),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5791,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7777,(R u65 Z30 65)⟩,⟨Z1027,(R (R Z4880 u76 76) u120 120),Z1027,Z1027⟩,⟨Z1957,Z5436,Z1957,Z1957⟩,⟨(R u62 Z2774 62),(R Z6808 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z292,Z4116,Z292,Z292⟩,⟨(R (R Z1233 u84 84) u120 120),Z5004,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7020,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z496,(R Z4456 u117 117),Z496,Z496⟩,⟨Z1640,(R (R Z5119 u20 20) u84 84),Z1640,Z1640⟩,⟨(R u62 Z2364 62),(R Z5719 u114 114),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R Z7360 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,Z5214,Z1813,Z1813⟩,⟨Z2507,(R Z5814 u120 120),Z2507,Z2507⟩,⟨Z3661,(R Z7595 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3881,(R (R Z7813 u44 44) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1093,(R (R Z4904 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u7 Z1981 7),Z5468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2833 63),Z6858,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4150 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1377,Z5029,Z1377,Z1377⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5634 u117 117),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3106,Z7200,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4567 u114 114),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,(R Z5743 u117 117),Z2402,Z2402⟩,⟨Z3456,(R (R Z7440 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z780,(R Z4776 u76 76),Z780,Z780⟩,⟨Z1845,Z5248,Z1845,Z1845⟩,⟨Z2623,(R Z5838 u114 114),Z2623,Z2623⟩,⟨Z3715,(R Z7650 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7844 u44 44) u108 108),Z156⟩,⟨(R Z1127 u94 94),Z4925,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5488 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2891,Z6902,Z2891,Z2891⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5051 u117 117) u120 120),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2236 u108 108),Z5664,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3230 63),(R Z7252 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z654,Z4624,Z654,Z654⟩,⟨Z1726,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1726,Z1726⟩,⟨Z2432,Z5766,Z2432,Z2432⟩,⟨Z3521,Z7466,Z3521,Z3521⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4834 u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1874,Z5268,Z1874,Z1874⟩,⟨Z2658,(R Z5864 u117 117),Z2658,Z2658⟩,⟨Z3760,(R (R Z7723 u44 44) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4863 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨(R (R Z2713 u114 114) u120 120),Z6778,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z267,Z4056,Z267,Z267⟩,⟨Z1182,Z4984,Z1182,Z1182⟩,⟨Z2071,Z5600,Z2071,Z2071⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z6957,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4358 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1608,(R (R Z5093 u20 20) u84 84),Z1608,Z1608⟩,⟨(R Z2342 u125 125),(R Z5699 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z7286,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4738 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1771,Z1771⟩,⟨Z2482,(R Z5796 u114 114),Z2482,Z2482⟩,⟨Z3617,(R (R Z7542 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R (R Z7792 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1051 93),(R (R Z4885 u76 76) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1963,Z5446,Z1963,Z1963⟩,⟨(R u62 Z2783 62),(R Z6829 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z296,(R (R Z4130 u20 20) u84 84),Z296,Z296⟩,⟨Z1341,(R Z5009 u120 120),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5620,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),(R (R Z7027 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,(R Z4499 u117 117),Z514,Z514⟩,⟨Z1650,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1650,Z1650⟩,⟨Z2370,(R Z5726 u114 114),Z2370,Z2370⟩,⟨Z3425,(R (R Z7394 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,Z5220,Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z5820 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R (R Z7608 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3885,Z7822,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1103,(R (R Z4910 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5473,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),Z6864,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4160 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1388 u89 89),Z5034,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u74 Z2180 74),(R (R Z5639 u114 114) u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7225,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z599,(R Z4576 u117 117),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5141 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,(R Z5750 u120 120),Z2408,Z2408⟩,⟨Z3471,(R Z7444 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z787,(R (R Z4781 u76 76) u120 120),Z787,Z787⟩,⟨Z1854,(R Z5252 u114 114),Z1854,Z1854⟩,⟨Z2634,(R Z5843 u117 117),Z2634,Z2634⟩,⟨Z3722,(R (R Z7674 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3998 u76 76),(R (R Z7849 u44 44) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4929,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5494 u114 114),Z2030,Z2030⟩,⟨(R Z2902 u64 64),Z6912,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4183 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1516 62),(R (R Z5060 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2240 u108 108),(R Z5668 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7256 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z673 u10 10),(R Z4635 u117 117),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1734,(R (R (R Z5159 u20 20) u84 84) u114 114),Z1734,Z1734⟩,⟨(R Z2448 u127 127),Z5772,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3528,Z7472,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4839 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R Z5273 u117 117),Z1898,Z1898⟩,⟨Z2662,Z6337,Z2662,Z2662⟩,⟨Z3775,(R (R Z7729 u44 44) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z958,(R Z4868 u76 76),Z958,Z958⟩,⟨Z1949,(R Z5298 u114 114),Z1949,Z1949⟩,⟨(R (R Z2717 u84 84) u120 120),Z6788,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z271,Z4083,Z271,Z271⟩,⟨Z1202,(R Z4988 u120 120),Z1202,Z1202⟩,⟨(R Z2079 u120 120),(R Z5605 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,(R (R Z6988 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z473 74),Z4431,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5097 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),Z5709,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7292,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4742 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1792,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1792,Z1792⟩,⟨Z2495,Z5800,Z2495,Z2495⟩,⟨Z3632,(R (R Z7561 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7801,(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1076,Z1076⟩,⟨Z1969,(R Z5458 u114 114),Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4138 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5018 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),Z5625,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7183,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,Z4528,Z535,Z535⟩,⟨(R Z1654 u94 94),(R (R Z5128 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2384 126),(R Z5732 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z7409,Z3439,Z3439⟩⟩,⟨⟨Z768,(R (R (R Z4763 u20 20) u76 76) u84 84),Z768,Z768⟩,⟨Z1822,Z5238,Z1822,Z1822⟩,⟨Z2581,(R (R Z5825 u114 114) u120 120),Z2581,Z2581⟩,⟨Z3690,Z7624,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R (R Z7827 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R Z4914 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z5477 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6870 u44 44) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z334,(R (R (R Z4167 u20 20) u84 84) u114 114),Z334,Z334⟩,⟨(R Z1393 u89 89),(R Z5039 u120 120),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2210 u44 44),(R Z5644 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3191 62),Z7240,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,Z4594,Z629,Z629⟩,⟨(R u65 Z1704 65),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2415 63),Z5756,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3491,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z799,(R Z4803 u76 76),Z799,Z799⟩,⟨Z1863,Z5258,Z1863,Z1863⟩,⟨Z2645,(R Z5850 u120 120),Z2645,Z2645⟩,⟨Z3738,(R Z7688 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4014 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z4933 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z5499 u117 117),Z2042,Z2042⟩,⟨(R u57 Z2936 57),Z6920,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4219,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1560 63),(R (R Z5064 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2304,(R Z5674 u114 114),Z2304,Z2304⟩,⟨(R u126 Z3306 126),Z7266,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4663 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1749,(R (R Z5163 u20 20) u84 84),Z1749,Z1749⟩,⟨(R Z2452 u127 127),(R Z5777 u114 114),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3546,Z7482,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4846 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z5278,Z1919,Z1919⟩,⟨Z2666,Z6661,Z2666,Z2666⟩,⟨Z3782,(R Z7734 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4876 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1953,(R Z5303 u117 117),Z1953,Z1953⟩,⟨(R Z2741 u61 61),Z6794,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z288,Z4095,Z288,Z288⟩,⟨Z1222,Z4995,Z1222,Z1222⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4439,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5115 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),(R Z5714 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7343 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4748 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1797,Z1797⟩,⟨(R Z2503 u108 108),(R Z5807 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R (R Z7808 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1081,(R (R Z4895 u76 76) u120 120),Z1081,Z1081⟩,⟨Z1974,Z5462,Z1974,Z1974⟩,⟨Z2825,(R Z6846 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4144 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z5023 u114 114),Z1373,Z1373⟩,⟨Z2131,(R Z5629 u120 120),Z2131,Z2131⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4542 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z5738 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z7421,Z3451,Z3451⟩⟩,⟨⟨Z776,(R Z4771 u76 76),Z776,Z776⟩,⟨Z1830,Z5242,Z1830,Z1830⟩,⟨Z2586,Z5830,Z2586,Z2586⟩,⟨Z3708,Z7632,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3974 u76 76),(R (R Z7837 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R (R (R Z4918 u20 20) u84 84) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5482 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,(R (R Z6879 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1433 90),(R (R Z5044 u114 114) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2226,Z5653,Z2226,Z2226⟩,⟨(R u126 Z3201 126),Z7246,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4611 u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1717,(R (R Z5150 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2423,Z5761,Z2423,Z2423⟩,⟨Z3505,(R (R Z7457 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z806 u76 76),(R Z4829 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1868 u108 108),(R Z5262 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2651,(R (R (R Z5857 u114 114) u117 117) u120 120),Z2651,Z2651⟩,⟨Z3754,(R (R Z7714 u44 44) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4026 u76 76) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z5506 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2941 57),(R (R Z6928 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1581 93),(R (R Z5068 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2319 u61 61),Z5678,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3326,Z7271,Z3326,Z3326⟩⟩,⟨⟨(R u74 Z683 74),(R Z4686 u114 114),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1759 u114 114),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2458,(R Z5784 u117 117),Z2458,Z2458⟩,⟨Z3575,Z7486,Z3575,Z3575⟩⟩,⟨⟨Z864,(R Z4852 u76 76),Z864,Z864⟩,⟨(R Z1923 u117 117),Z5283,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2671,Z6752,Z2671,Z2671⟩,⟨Z3789,(R Z7740 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37227 ok37227)
