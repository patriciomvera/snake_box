import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s23928 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128655746220096) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 7969714090555602108424) (lf 26941055082509) (lf 26941055082509)) (lf 119311441748119) (lf 3522861)) (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (node (lf 3691307031) (lf 7010483400919983849484) (lf 3691307031) (lf 3691307031)) (lf 876643) (lf 3391869)) (node (node (lf 121506572230805) (lf 1130507970141470742) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592289) (lf 8781695110963702595632) (lf 4362592289) (lf 4362592289)) (lf 9224444022773874507946) (lf 1376296)) (node (node (lf 10847144912193109426215) (lf 1130514568956166192) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 114912724082885) (lf 7986798679) (lf 8855401024664405458996))) (node (node (node (lf 1409359877) (lf 8634112159970596012096) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 8191102041038283653128) (lf 3288719403) (lf 3288719403)) (lf 8120901719) (lf 3178821)) (node (node (lf 117110136283283) (lf 1130491476527284232) (lf 117110136283283) (lf 117110136283283)) (node (lf 450613) (lf 8191075027137100775446) (lf 450613) (lf 450613)) (lf 61029808136231) (lf 8486276978811053899804)) (node (node (lf 1826967) (lf 1130514567479771162) (lf 1826967) (lf 1826967)) (node (lf 14161584323) (lf 8781560015069509140550) (lf 14161584323) (lf 14161584323)) (lf 16108085482) (lf 8264979109117012951084)) (node (node (lf 26940786663433) (lf 1130517868967493702) (lf 26940786663433) (lf 26940786663433)) (lf 6376005711) (lf 2056427) (lf 105565330604086))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645491159056) (lf 8560199052099731406856) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 5570650139) (lf 3490133)) (node (node (lf 117659959222418) (lf 1130485979237498892) (lf 117659959222418) (lf 117659959222418)) (node (lf 11584834534455804051482) (lf 8191327228716233981974) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1908841) (lf 105563585773596)) (node (node (lf 2885984291) (lf 1130534359092019232) (lf 2885984291) (lf 2885984291)) (lf 116561924366468) (lf 132506789224625) (lf 123156845821996)) (node (node (lf 97318121824393) (lf 5534653800828964536328) (lf 97318121824393) (lf 97318121824393)) (lf 16107839692) (lf 3482023) (lf 123157516910646))) (node (node (node (lf 94568470126724) (lf 123158993305676) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550856883) (lf 7231790286609372577804) (lf 12550856883) (lf 12550856883)) (lf 53332689952801) (lf 3391851)) (node (node (lf 1269787) (lf 1130491477332590612) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 8191120071929467584550) (lf 4094074909) (lf 4094074909)) (lf 61030076801099) (lf 98967321215016)) (node (node (lf 95119098552483) (lf 1130514568285077542) (lf 95119098552483) (lf 95119098552483)) (lf 7181295691) (lf 2023635) (lf 8855256909476329340980)) (node (node (lf 10994736881380318609451) (lf 8191020976244990836744) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119311307530389) (lf 3277079) (lf 105565599039546)))) (node (node (node (node (lf 548883) (lf 9150503900445091135552) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 6272631650169745866760) (lf 97318390292621) (lf 97318390292621)) (lf 135804250415255) (lf 3326257)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 5903633724897170210836) (lf 65425170161703) (lf 65425170161703)) (lf 15772442819) (lf 3506557)) (node (node (lf 990879889489084564) (lf 1130517865746268182) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 8781541996272953114686) (lf 106115691323553) (lf 106115691323553)) (lf 16175177933) (lf 128654135607336)) (node (node (lf 127005875298467) (lf 1130534360165761072) (lf 127005875298467) (lf 127005875298467)) (lf 130306155323589) (lf 16712130743) (lf 126455917625396))) (node (node (node (lf 4630618117) (lf 131954281152576) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 7674611221371986198536) (lf 3154468903) (lf 3154468903)) (lf 8120967257) (lf 3293511)) (node (node (lf 117110136283269) (lf 1130500272620437512) (lf 117110136283269) (lf 117110136283269)) (node (lf 450601) (lf 7010501420816051503126) (lf 450601) (lf 450601)) (lf 131407277777063) (lf 6863008536317934354460)) (node (node (lf 4362346525) (lf 1130534358689366042) (lf 4362346525) (lf 4362346525)) (node (lf 15235342531) (lf 8781695128555888640080) (lf 15235342531) (lf 15235342531)) (lf 62129856913457) (lf 9150422824656682041388)) (node (node (lf 57727112241161) (lf 1130517869235929162) (lf 57727112241161) (lf 57727112241161)) (lf 7449731147) (lf 2056413) (lf 123157516910646))) (node (node (node (lf 1122436) (lf 1835104) (lf 1122436) (lf 1122436)) (node (lf 132504104607913) (lf 8191327221019652587528) (lf 132504104607913) (lf 132504104607913)) (lf 15101305045) (lf 3440987)) (node (node (lf 2214780937) (lf 1130494775330652172) (lf 2214780937) (lf 2214780937)) (node (lf 1126004372998078634) (lf 8781695096670051434518) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 66527500754985) (lf 105563585773596)) (node (node (lf 12013838499) (lf 1130507971080994852) (lf 12013838499) (lf 12013838499)) (lf 1468229559387799623) (lf 1085498367650955440) (lf 8265096202707324796972)) (node (node (lf 128104984289445) (lf 7453115184498247565320) (lf 128104984289445) (lf 128104984289445)) (lf 712787) (lf 3178765) (lf 9150639002936354357302))) (node (node (node (lf 918828892453707908) (lf 9150548947436481200212) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824083) (lf 7969660049559096819724) (lf 12550824083) (lf 12550824083)) (lf 123710025179345) (lf 3408241)) (node (node (lf 12550643867) (lf 1130507970007253012) (lf 12550643867) (lf 12550643867)) (node (lf 11732417495893935570990) (lf 8191237165519779430438) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1630363545429098538) (lf 100066832859176)) (node (node (lf 95119098552453) (lf 1130534359494672422) (lf 95119098552453) (lf 95119098552453)) (lf 13691871426) (lf 2056371) (lf 9150422829054728552500)) (node (node (lf 102266125508770) (lf 6493929528659879837704) (lf 102266125508770) (lf 102266125508770)) (lf 121510599237781) (lf 3522845) (lf 8633995063081749282874)))) (node (node (node (node (lf 1335429) (lf 8634031095177303195712) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 8781388844198808289288) (lf 130304007577765) (lf 130304007577765)) (lf 9076798002144061571222) (lf 3359035)) (node (node (lf 12013707411) (lf 9150666053121420951658) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7010483405318030360596) (lf 135801968320663) (lf 135801968320663)) (lf 195720049868868) (lf 6862945485923151052828)) (node (node (lf 1319067) (lf 1130491477735243802) (lf 1319067) (lf 1319067)) (node (lf 106115624206496) (lf 8191327250706466537534) (lf 106115624206496) (lf 106115624206496)) (lf 1957999) (lf 98967589650476)) (node (node (lf 126456052383911) (lf 1130517868430622782) (lf 126456052383911) (lf 126456052383911)) (lf 8707854109071898132676) (lf 1117028512710705334) (lf 7084387493895012302902))) (node (node (node (lf 10000343173) (lf 128656551526476) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 7969849198544423469064) (lf 7449468967) (lf 7449468967)) (lf 136904298930389) (lf 3178833)) (node (node (lf 954862087049461892) (lf 1130514566271811592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991285) (lf 7231979443291280621590) (lf 991285) (lf 991285)) (lf 131407143297191) (lf 8633895967397272535068)) (node (node (lf 10625756967207516209168) (lf 1130500274231050272) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 8781695136252470034526) (lf 1613893) (lf 1613893)) (lf 1657386792259289136) (lf 7822284272944942678060)) (node (node (lf 57727112224777) (lf 1130525566220091472) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 3195139) (lf 136351656640566))) (node (node (node (lf 42334217805837) (lf 1884262) (lf 42334217805837) (lf 42334217805837)) (node (lf 131954281685160) (lf 8781695088973470040072) (lf 131954281685160) (lf 131954281685160)) (lf 14832803997) (lf 3490145)) (node (node (lf 729111) (lf 1130511268005314572) (lf 729111) (lf 729111)) (node (lf 4362575931) (lf 8191327234213792120864) (lf 4362575931) (lf 4362575931)) (lf 136905372803303) (lf 1277980)) (node (node (lf 15235080355) (lf 1130525563267301412) (lf 15235080355) (lf 15235080355)) (lf 15436669122) (lf 811059) (lf 117659287601196)) (node (node (lf 1044931881915957412) (lf 5903624711100845686792) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14430134467) (lf 3326221) (lf 105565599039546))) (node (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 5903633720499123699724) (lf 99517816152213) (lf 99517816152213)) (lf 123709622460577) (lf 3359091)) (node (node (lf 18143888236565) (lf 1130525562193559572) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 8191291208715307974694) (lf 106115691405495) (lf 106115691405495)) (lf 130307900334251) (lf 105564391079976)) (node (node (lf 774711505958748292) (lf 1130512369530224682) (lf 774711505958748292) (lf 774711505958748292)) (lf 15705137346) (lf 9224480056518695862450) (lf 105565196386356)) (node (node (lf 128655344099490) (lf 7969669054559328321544) (lf 128655344099490) (lf 128655344099490)) (lf 9003002018649834406036) (lf 3211559) (lf 8634112156672061128762)))) (node (node (node (node (lf 1597603) (lf 8634040102376557953088) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 7305658325498614562824) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348821) (lf 3309887)) (node (node (lf 5704491029) (lf 1130480481410842632) (lf 5704491029) (lf 5704491029)) (node (lf 1107986125593821334) (lf 6125039690877872898070) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892455) (lf 92369446043676)) (node (node (lf 1269911) (lf 1130500273828397082) (lf 1269911) (lf 1269911)) (node (lf 5033730115) (lf 7969930296323065118788) (lf 5033730115) (lf 5033730115)) (lf 61030076833871) (lf 7084387488397454164012)) (node (node (lf 2751782949) (lf 1130534361105285182) (lf 2751782949) (lf 2751782949)) (lf 8707854107422429315212) (lf 136905708437736) (lf 8633913996089433210934))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 7969885227341442498568) (lf 62126769446957) (lf 62126769446957)) (lf 136354476007638) (lf 3375445)) (node (node (lf 1252047979033059346) (lf 1130531058946473992) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 11511308769138041061416) (lf 7453367393773962166294) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 8781695141208057757862) (lf 102265050841116)) (node (node (lf 123708011454621) (lf 1130514567882424352) (lf 123708011454621) (lf 123708011454621)) (lf 117111747289221) (lf 132507192074417) (lf 8855301941074556616748)) (node (node (lf 7046766601) (lf 1130531064717836382) (lf 7046766601) (lf 7046766601)) (lf 12396716473473078771728) (lf 3293443) (lf 9150503894947532996662))) (node (node (node (lf 95118293049477) (lf 136355548954736) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 6051198665889813790732) (lf 12282405043) (lf 12282405043)) (lf 6510338135) (lf 3457381)) (node (node (lf 729109) (lf 1130525561656688652) (lf 729109) (lf 729109)) (node (lf 4362575925) (lf 7453232293481722200100) (lf 4362575925) (lf 4362575925)) (lf 136355549880550) (lf 126454307012636)) (node (node (lf 1351717) (lf 1130500274633703462) (lf 1351717) (lf 1351717)) (lf 5302231115) (lf 2007267) (lf 136350985551916)) (node (node (lf 1400875) (lf 7305577260705321746440) (lf 1400875) (lf 1400875)) (lf 1531272257522516036) (lf 3260687) (lf 8486367067296275890234))) (node (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (node (lf 134152566636692) (lf 7674521151578461880332) (lf 134152566636692) (lf 134152566636692)) (lf 1013431976446263456) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 1130493676490096662) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935583414) (lf 8781695105466144456742) (lf 105565935583414) (lf 105565935583414)) (lf 9224444023324234498250) (lf 117659019165736)) (node (node (lf 1368103) (lf 1130531061228175402) (lf 1368103) (lf 1368103)) (lf 42336231399437) (lf 2023543) (lf 136351522422836)) (node (node (lf 26941055131661) (lf 5903651732698609958920) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 3195179) (lf 112163071557696))))) (node (node (node (node (node (lf 286725) (lf 136352327729216) (lf 286725) (lf 286725)) (node (lf 11068316686594672508964) (lf 8191075019440519381000) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 122610110881991) (lf 3178801)) (node (node (lf 5436219409) (lf 136353804124246) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 8191102043237306908684) (lf 34638307680295) (lf 34638307680295)) (lf 15772475619) (lf 3416479)) (node (node (lf 88521223348365) (lf 1130511268676403222) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 7969876249829001691198) (lf 35738356162593) (lf 35738356162593)) (lf 16175177963) (lf 112161460944936)) (node (node (lf 10847144912193109418018) (lf 1130517867491098672) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 130306155323595) (lf 7986667575) (lf 117659824472116))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 8560036922513145774088) (lf 3288719399) (lf 3288719399)) (lf 66526963769429) (lf 3162439)) (node (node (lf 99516339626117) (lf 1130493675550572552) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 8560009908611962896406) (lf 8120623157) (lf 8120623157)) (lf 128108608643271) (lf 8633850931400998748188)) (node (node (lf 1827007) (lf 1130517866014703642) (lf 1827007) (lf 1827007)) (node (lf 15235326147) (lf 8191327255104513048646) (lf 15235326147) (lf 15235326147)) (lf 16108085478) (lf 8486340038001930223660)) (node (node (lf 57727649128487) (lf 1130525565549002822) (lf 57727649128487) (lf 57727649128487)) (lf 7449747535) (lf 2056379) (lf 112162400469046))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (node (lf 106114751766697) (lf 7969930263337716285448) (lf 106114751766697) (lf 106114751766697)) (lf 190221820510282) (lf 3408215)) (node (node (lf 2214780949) (lf 1130488178260787212) (lf 2214780949) (lf 2214780949)) (node (lf 11584834534455803985946) (lf 8560262110191096102934) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 7584161895) (lf 8486367050803601473564)) (node (node (lf 2886000675) (lf 1130494776941264932) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 1085498367919587536) (lf 1409068)) (node (node (lf 128104984289447) (lf 5903588682303826657288) (lf 128104984289447) (lf 128104984289447)) (lf 16107962577) (lf 3383707) (lf 8634112154473037873206))) (node (node (node (lf 112160656171140) (lf 126457528238156) (lf 112160656171140) (lf 112160656171140)) (node (lf 12282388643) (lf 7305577262904345001996) (lf 12282388643) (lf 12282388643)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 1946378259) (lf 1130493676355878932) (lf 1946378259) (lf 1946378259)) (node (lf 4094009373) (lf 8560054953404329705510) (lf 4094009373) (lf 4094009373)) (lf 61030076801067) (lf 6863008542915004121128)) (node (node (lf 99517145063587) (lf 1130517866820010022) (lf 99517145063587) (lf 99517145063587)) (lf 7181262915) (lf 2023603) (lf 100067638165556)) (node (node (lf 10994736881380318601250) (lf 5903633718300100444168) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 121510330785989) (lf 3195163) (lf 112162668904506)))) (node (node (node (node (lf 548899) (lf 112163071557696) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 7231862342004387381256) (lf 130304007577771) (lf 130304007577771)) (lf 118211661586583) (lf 3424565)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161687) (lf 7674521155976508391444) (lf 65425170161687) (lf 65425170161687)) (lf 15772442787) (lf 3539325)) (node (node (lf 990879889489084556) (lf 1130525562327777302) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 8781560010671462629438) (lf 106115624206496) (lf 106115624206496)) (lf 16175177901) (lf 131952670539816)) (node (node (lf 100066833784994) (lf 1130511271360757822) (lf 100066833784994) (lf 100066833784994)) (lf 114912724033677) (lf 16577781975) (lf 9150639001836842729524))) (node (node (node (lf 2483200005) (lf 136352327729216) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 8560054936911655288840) (lf 4228243499) (lf 4228243499)) (lf 123709622509781) (lf 3342663)) (node (node (lf 810733704834072708) (lf 1130507969201946632) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 991287) (lf 8191102048734865047574) (lf 991287) (lf 991287)) (lf 128108608413863) (lf 7084369465202851627036)) (node (node (lf 6509830173) (lf 1130493677161185312) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 8560289168072744091736) (lf 14161633475) (lf 14161633475)) (lf 62129856716849) (lf 102266124582956)) (node (node (lf 3288670245) (lf 1130525565817438282) (lf 3288670245) (lf 3288670245)) (lf 6375989319) (lf 1941725) (lf 126456051843126))) (node (node (node (lf 11275411588) (lf 128658296356966) (lf 11275411588) (lf 11275411588)) (node (lf 105564995944616) (lf 8560262102494514708488) (lf 105564995944616) (lf 105564995944616)) (lf 15101305037) (lf 3490139)) (node (node (lf 270359) (lf 1130496974353940492) (lf 270359) (lf 270359)) (node (lf 1126004372998078618) (lf 7010483408616565243930) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8121098345) (lf 112160655638556)) (node (node (lf 15235063971) (lf 1130512369127571492) (lf 15235063971) (lf 15235063971)) (lf 12027736550504854511682) (lf 1085497268139327664) (lf 8486457131592242069548)) (node (node (lf 128104447385737) (lf 7674476113383164837896) (lf 128104447385737) (lf 128104447385737)) (lf 14430150867) (lf 3195149) (lf 128655075131446))) (node (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 8191020978444014092300) (lf 1482805) (lf 1482805)) (lf 123710025179297) (lf 3457393)) (node (node (lf 102814874558611) (lf 1130512368053829652) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179870104240174) (lf 8191246172719034187814) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 1630361895557480490) (lf 7084387486198430908456)) (node (node (lf 99517145063557) (lf 1130500274902138922) (lf 99517145063557) (lf 99517145063557)) (lf 128656552321218) (lf 1859795) (lf 105565196386356)) (node (node (lf 128654404575394) (lf 7010438362724686807048) (lf 128654404575394) (lf 128654404575394)) (lf 119311307415701) (lf 3326241) (lf 9150503897146556252218)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 6272640657369000624136) (lf 130304007577741) (lf 130304007577741)) (lf 9076770979996205891734) (lf 3440955)) (node (node (lf 14161191059) (lf 131957099724906) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 8781505944386189901844) (lf 855784546461073558) (lf 855784546461073558)) (lf 195720049868836) (lf 7084306414808068325404)) (node (node (lf 1319063) (lf 1130493676758532122) (lf 1319063) (lf 1319063)) (node (lf 12953452704) (lf 8781623061066245931070) (lf 12953452704) (lf 12953452704)) (lf 62129856929895) (lf 7084369473998944649260)) (node (node (lf 126456052375714) (lf 1130522266477199422) (lf 126456052375714) (lf 126456052375714)) (lf 8117504253868195217548) (lf 2039929) (lf 102266795671606))) (node (node (node (lf 11074084997) (lf 131955086458956) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 8781505937789120135176) (lf 7449600047) (lf 7449600047)) (lf 123159866687700) (lf 3211601)) (node (node (lf 954862087519248516) (lf 1130517864806744072) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 532521) (lf 7969849206241004863510) (lf 532521) (lf 532521)) (lf 135805189808295) (lf 9150404801462079504412)) (node (node (lf 12953329821) (lf 1130507970812559392) (lf 12953329821) (lf 12953329821)) (lf 5704884293) (lf 132507192107241) (lf 8265006130714777223212)) (node (node (lf 3288670217) (lf 1130531063778312272) (lf 3288670217) (lf 3288670217)) (lf 62128917192781) (lf 3219847) (lf 1490998))) (node (node (node (lf 9887652997286160605188) (lf 131957099724906) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 5534689831825006821388) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 3514795)) (node (node (lf 2214764553) (lf 1130512367516958732) (lf 2214764553) (lf 2214764553)) (node (lf 4094124085) (lf 8560262115688654241824) (lf 4094124085) (lf 4094124085)) (lf 132506789404841) (lf 8633995046589074866204)) (node (node (lf 12013887651) (lf 1130531060825522212) (lf 12013887651) (lf 12013887651)) (lf 126458200121538) (lf 1666396739890462770) (lf 123156845821996)) (node (node (lf 1044928033423917192) (lf 6272559592575707807752) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14430134419) (lf 3162383) (lf 7527136375461634375738))) (node (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (node (lf 134152566751396) (lf 7010438364923710062604) (lf 134152566751396) (lf 134152566751396)) (lf 1013431976714764496) (lf 3424627)) (node (node (lf 18143888236557) (lf 1130534358286712852) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 8191327237512327004198) (lf 12953575611) (lf 12953575611)) (lf 131407411962059) (lf 105564391079976)) (node (node (lf 810740302977712260) (lf 1130514568553513002) (lf 810740302977712260) (lf 810740302977712260)) (lf 1679437) (lf 2040053) (lf 117659824472116)) (node (node (lf 1417261) (lf 8191029983444245594120) (lf 1417261) (lf 1417261)) (lf 9002984002601856041108) (lf 3227943) (lf 126456320278586)))) (node (node (node (node (lf 106663500726404) (lf 117660629778496) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062946280693907596) (lf 7453232278088559411208) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882133) (lf 3350935)) (node (node (lf 5704687637) (lf 1130484879457419272) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974220062870) (lf 7010483406417541988374) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 61029942616135) (lf 6862963500321660567580)) (node (node (lf 1564827) (lf 1130507970409906202) (lf 1564827) (lf 1564827)) (node (lf 5033746499) (lf 8560262135479863541828) (lf 5033746499) (lf 5033746499)) (lf 132507192090855) (lf 102266124582956)) (node (node (lf 22542605918217) (lf 1130525565414785092) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898083468) (lf 136905708437720) (lf 102266795671606))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (node (lf 91880723694654925561987088) (lf 8191246156226359771144) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 136354476007636) (lf 3391829)) (node (node (lf 12282159251) (lf 1130534357481406472) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399003) (lf 7674728322658879438870) (lf 34638710399003) (lf 34638710399003)) (lf 9076843046387410583718) (lf 7527109337371195686940)) (node (node (lf 123158188531868) (lf 1130517866417356832) (lf 123158188531868) (lf 123158188531868)) (lf 116561924366530) (lf 132507191877809) (lf 105564659515436)) (node (node (lf 97318121824421) (lf 1130534363252768862) (lf 97318121824421) (lf 97318121824421)) (lf 132506252353741) (lf 3318163) (lf 112162400469046))) (node (node (node (lf 112710479093893) (lf 1966192) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 6124985642184786214924) (lf 12550840499) (lf 12550840499)) (lf 15101321431) (lf 3506533)) (node (node (lf 270345) (lf 1130534357749841932) (lf 270345) (lf 270345)) (node (lf 4362575917) (lf 8781397866791225835556) (lf 4362575917) (lf 4362575917)) (lf 131957033582760) (lf 6862963506918730334248)) (node (node (lf 3020234789) (lf 1130507971215212582) (lf 3020234789) (lf 3020234789)) (lf 5167996995) (lf 2007219) (lf 100067638165556)) (node (node (lf 58827831877675) (lf 7453151213295266594824) (lf 58827831877675) (lf 58827831877675)) (lf 1531272257522515988) (lf 3293455) (lf 8633941019886220738618))) (node (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 8191029985643268849676) (lf 1499191) (lf 1499191)) (lf 1013430876934635680) (lf 3187075)) (node (node (lf 88521223397525) (lf 1130494776001740822) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8781505956480817807402) (lf 1581121) (lf 1581121)) (lf 9224444023324234498218) (lf 126455112319016)) (node (node (lf 56628540153895) (lf 1130534359763107882) (lf 56628540153895) (lf 56628540153895)) (lf 44535388872717) (lf 8121147495) (lf 1474612)) (node (node (lf 33538124898341) (lf 6125039683181291503624) (lf 33538124898341) (lf 33538124898341)) (lf 52232641372183) (lf 3244331) (lf 116561118134336))))) (node (node (node (node (node (lf 548869) (lf 1572928) (lf 548869) (lf 548869)) (node (lf 11068316686594672459788) (lf 8560009900915381501960) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804250415303) (lf 3244337)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 8781505939988143390732) (lf 34638307680279) (lf 34638307680279)) (lf 15504007363) (lf 3441021)) (node (node (lf 121506840682645) (lf 1130512368188047382) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362477601) (lf 8781532989073698357310) (lf 4362477601) (lf 4362477601)) (lf 15906726093) (lf 116559507521576)) (node (node (lf 100616656707747) (lf 1130525564072607792) (lf 100616656707747) (lf 100616656707747)) (lf 114912724082829) (lf 16712130791) (lf 123157382692916))) (node (node (node (lf 4630585349) (lf 9150639008433912496192) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 8781397851398063046664) (lf 4228259887) (lf 4228259887)) (lf 6510288981) (lf 3211591)) (node (node (lf 117108525670533) (lf 1130494775062216712) (lf 117108525670533) (lf 117108525670533)) (node (lf 532535) (lf 8781370837496880168982) (lf 532535) (lf 532535)) (lf 128108608643239) (lf 8855211860285916020764)) (node (node (lf 999903581619568790) (lf 1130525562596212762) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624729795) (lf 8781695123058330501190) (lf 13624729795) (lf 13624729795)) (lf 16040935654) (lf 8633913990591875072044)) (node (node (lf 2751782921) (lf 1130531063107223622) (lf 2751782921) (lf 2751782921)) (lf 5302214727) (lf 3113020) (lf 116560447045686))) (node (node (node (lf 1188972292932182020) (lf 1753174) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 132503030833321) (lf 8191291192222633558024) (lf 132503030833321) (lf 132503030833321)) (lf 190221820510234) (lf 3359067)) (node (node (lf 1543675913) (lf 1130491476795719692) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276715) (lf 8781623039076013375510) (lf 105015911276715) (lf 105015911276715)) (lf 8121032807) (lf 8855301932278463594524)) (node (node (lf 11208532131) (lf 1130496975964553252) (lf 11208532131) (lf 11208532131)) (lf 1468220762757849154) (lf 1085498367919587504) (lf 8265060173910305767468)) (node (node (lf 128104447402121) (lf 6124949611188743929864) (lf 128104447402121) (lf 128104447402121)) (lf 5839167571) (lf 3178761) (lf 126456051843126))) (node (node (node (lf 112161729912964) (lf 131955086458956) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388627) (lf 7453151215494289850380) (lf 12282388627) (lf 12282388627)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 3959660571) (lf 1130496974890811412) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 8560081975002093977638) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 7084369471799921393704)) (node (node (lf 99517413499043) (lf 1130525563401519142) (lf 99517413499043) (lf 99517413499043)) (lf 12175328513094859710530) (lf 2056419) (lf 7084387492795500675124)) (node (node (lf 129205167038635) (lf 6051207670890045292552) (lf 129205167038635) (lf 129205167038635)) (lf 117112149942421) (lf 3375389) (lf 126456320278586)))) (node (node (node (node (lf 1161964990027153412) (lf 8265096213702441074752) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 7453223270889304653832) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571270) (lf 3522869)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7969669061156398088212) (lf 105015642742935) (lf 105015642742935)) (lf 1053968771877191842) (lf 3383707)) (node (node (lf 990878240020267148) (lf 1130531059885998102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567408) (lf 7969930293024530235454) (lf 12953567408) (lf 12953567408)) (lf 15906480301) (lf 98967589650476)) (node (node (lf 126455112851618) (lf 1130512370872401982) (lf 126455112851618) (lf 126455112851618)) (lf 130306155323533) (lf 16577781943) (lf 128654940913716))) (node (node (node (lf 4630814725) (lf 116561923440716) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 7969786148149640167432) (lf 7449468971) (lf 7449468971)) (lf 136903762043093) (lf 3195211)) (node (node (lf 954848892909928580) (lf 1130511267736879112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532533) (lf 8781397859094644441110) (lf 532533) (lf 532533)) (lf 127008828350631) (lf 7527091322972686172188)) (node (node (lf 53330676293661) (lf 1130494776672829472) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 8781650096957661364312) (lf 15235375299) (lf 15235375299)) (lf 1657386792662138928) (lf 105564659515436)) (node (node (lf 57727649128485) (lf 1130531063375659082) (lf 57727649128485) (lf 57727649128485)) (lf 7449731143) (lf 137455329968348) (lf 128655075131446))) (node (node (node (lf 1376393) (lf 131956831289446) (lf 1376393) (lf 1376393)) (node (lf 131953275011240) (lf 8781623031379431981064) (lf 131953275011240) (lf 131953275011240)) (lf 15101304989) (lf 3318163)) (node (node (lf 5972959255) (lf 1130500272888872972) (lf 5972959255) (lf 5972959255)) (node (lf 1126004372998013082) (lf 6125057710773940551712) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7584161833) (lf 117658213859356)) (node (node (lf 11476983971) (lf 1130514568150859812) (lf 11476983971) (lf 11476983971)) (lf 127008023044291) (lf 974947) (lf 116559775957036)) (node (node (lf 128104984289417) (lf 5534689829625983565832) (lf 128104984289417) (lf 128104984289417)) (lf 14295916739) (lf 3244301) (lf 131953610063926))) (node (node (node (lf 647215) (lf 8634085149367948017748) (lf 647215) (lf 647215)) (node (lf 3557187621) (lf 8559955859918876213260) (lf 3557187621) (lf 3557187621)) (lf 123709890961617) (lf 3482023)) (node (node (lf 102265051635858) (lf 1130514567077117972) (lf 102265051635858) (lf 102265051635858)) (node (lf 1432179870104207406) (lf 8191264187117543702566) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 131407546245323) (lf 102265856147496)) (node (node (lf 99517413499013) (lf 1130507971483648042) (lf 99517413499013) (lf 99517413499013)) (lf 15705145547) (lf 1859763) (lf 7822284277342989189172)) (node (node (lf 128655344107691) (lf 7453160220494521352200) (lf 128655344107691) (lf 128655344107691)) (lf 121510330671253) (lf 3227941) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 8265105220901695832128) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 6494001586253917896712) (lf 130303739076749) (lf 130303739076749)) (lf 9076798001593970114710) (lf 3244351)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 8191327227616722354196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 195719646969892) (lf 92369446043676)) (node (node (lf 1564833) (lf 1130494776270176282) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 8781650082664010203198) (lf 1597507) (lf 1597507)) (lf 62129856929871) (lf 100067101294636)) (node (node (lf 1384489) (lf 1130525565012131902) (lf 1384489) (lf 1384489)) (lf 8707800064226900869260) (lf 1693419988264484952) (lf 7527109351664846848054))) (node (node (node (lf 13221568645) (lf 136353133035596) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 7453367386077380771848) (lf 1450033) (lf 1450033)) (lf 1117015867454570708) (lf 3244369)) (node (node (lf 1237015) (lf 1130522262853320712) (lf 1237015) (lf 1237015)) (node (lf 991297) (lf 8191210135125922136086) (lf 991297) (lf 991297)) (lf 9076870068535266394310) (lf 100066027552796)) (node (node (lf 15100813469) (lf 1130511269347491872) (lf 15100813469) (lf 15100813469)) (lf 11953868503918561476612) (lf 132507192107185) (lf 8486367059599694495788)) (node (node (lf 7046832169) (lf 1130534362313244752) (lf 7046832169) (lf 7046832169)) (lf 12396644407632502292496) (lf 3227907) (lf 8486421108292781178934))) (node (node (node (lf 9887797112474236461060) (lf 136355146301546) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3691421747) (lf 5682263784414951669772) (lf 3691421747) (lf 3691421747)) (lf 1008927826794610844) (lf 3391845)) (node (node (lf 270357) (lf 1130514566540247052) (lf 270357) (lf 270357)) (node (lf 4094124077) (lf 6272640672762163413028) (lf 4094124077) (lf 4094124077)) (lf 136904835915945) (lf 9150503880653881835548)) (node (node (lf 15235113123) (lf 1130534359360454692) (lf 15235113123) (lf 15235113123)) (lf 15436792007) (lf 2023669) (lf 8855491092258906521644)) (node (node (lf 1044931881915957384) (lf 6493920521460625080328) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 963886882651390098) (lf 3211535) (lf 7822284280641524072506))) (node (node (node (lf 3288473613) (lf 128657088397396) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751380) (lf 7231799293808627335180) (lf 134152566751380) (lf 134152566751380)) (lf 1013431976714764448) (lf 3252619)) (node (node (lf 15944730714125) (lf 1130488178931875862) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 8560262118987189125158) (lf 12953575607) (lf 12953575607)) (lf 131407411765419) (lf 112161460944936)) (node (node (lf 810742502000967812) (lf 1130517867088445482) (lf 810742502000967812) (lf 810742502000967812)) (lf 44535388921925) (lf 2007253) (lf 123157382692916)) (node (node (lf 26941055131685) (lf 8559964864919107715080) (lf 26941055131685) (lf 26941055131685)) (lf 9003002017000365523092) (lf 3260711) (lf 128655343566906)))) (node (node (node (node (lf 1089541) (lf 8634085138372831739968) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 7674593206973476683784) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401685) (lf 3408193)) (node (node (lf 46732801187861) (lf 1130485978969063432) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7305631311597431685142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029942616103) (lf 7084324429206577840156)) (node (node (lf 1826971) (lf 1130511268944838682) (lf 1826971) (lf 1826971)) (node (lf 13356277955) (lf 8781650085962545086532) (lf 13356277955) (lf 13356277955)) (lf 131957436268774) (lf 7527109346167288709164)) (node (node (lf 57727112241189) (lf 1130534361507938372) (lf 57727112241189) (lf 57727112241189)) (lf 5436465227) (lf 1121531563521933528) (lf 105565330604086))) (node (node (node (lf 11074183301) (lf 136353669906516) (lf 11074183301) (lf 11074183301)) (node (lf 91882494582086001678942224) (lf 8781541966586139164680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6376022043) (lf 3424597)) (node (node (lf 118209782145171) (lf 1103463281961631756) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 7674755344256643710998) (lf 34638576050203) (lf 34638576050203)) (lf 9076870068535266164902) (lf 8633913981795782049820)) (node (node (lf 1335331) (lf 1130525562998865952) (lf 1335331) (lf 1335331)) (lf 112163408068740) (lf 132507057856689) (lf 112161729380396)) (node (node (lf 92919941079177) (lf 1130534363923857512) (lf 92919941079177) (lf 92919941079177)) (lf 131956429430988) (lf 3350935) (lf 116560447045686))) (node (node (node (lf 112711552835717) (lf 2031736) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 6493920523659648335884) (lf 12148170915) (lf 12148170915)) (lf 15034212566) (lf 3539301)) (node (node (lf 729121) (lf 1130485979774369812) (lf 729121) (lf 729121)) (node (lf 4362575901) (lf 8781505953182282924068) (lf 4362575901) (lf 4362575901)) (lf 136355080093864) (lf 7084324435803647606824)) (node (node (lf 3557138469) (lf 1130511269750145062) (lf 3557138469) (lf 3557138469)) (lf 58829040083011) (lf 2056439) (lf 7822239241346715402292)) (node (node (lf 10994520702001000833058) (lf 7674512142180183867400) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1531272257522401300) (lf 3326223) (lf 8855301948771138011194))) (node (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (node (lf 4228309031) (lf 7010456379322219577356) (lf 4228309031) (lf 4228309031)) (lf 1859683) (lf 3219847)) (node (node (lf 88521223397517) (lf 1130496975025029142) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356260897) (lf 8781695107665167712298) (lf 35738356260897) (lf 35738356260897)) (lf 9224444023324234301610) (lf 131952670539816)) (node (node (lf 10846928735012546469922) (lf 1130507971886301232) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1495239061920104516) (lf 8121147479) (lf 112162266251316)) (node (node (lf 24741897609229) (lf 7010483398720960593928) (lf 24741897609229) (lf 24741897609229)) (lf 103367511432038939215151126) (lf 3309867) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 8265060184905422045248) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 8781370829800298774536) (lf 97318390292645) (lf 97318390292645)) (lf 119311441649815) (lf 3309873)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8781695091172493295628) (lf 34638307581975) (lf 34638307581975)) (lf 15504007331) (lf 3473789)) (node (node (lf 121506572181645) (lf 1130514567211335702) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779502624) (lf 7969885257028256448574) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15906726061) (lf 8855491090059883266088)) (node (node (lf 127005875314855) (lf 1130531061630828592) (lf 127005875314855) (lf 127005875314855)) (lf 130305886871693) (lf 16712130775) (lf 9150620987438333214772))) (node (node (node (lf 2483134469) (lf 128655746220096) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 7231889363602151653384) (lf 7449485359) (lf 7449485359)) (lf 8120901717) (lf 3227975)) (node (node (lf 117110136348821) (lf 1130496974085505032) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705079) (lf 6125057705276382412822) (lf 8120705079) (lf 8120705079)) (lf 131407277777095) (lf 9150395794262824747036)) (node (node (lf 1318945) (lf 1130531060154433562) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 8191327260602071187536) (lf 14161600707) (lf 14161600707)) (lf 1974385) (lf 8855274919476792344620)) (node (node (lf 7046766631) (lf 1130534361642156102) (lf 7046766631) (lf 7046766631)) (lf 6375989323) (lf 2056429) (lf 117659958689846))) (node (node (node (lf 11275411588) (lf 136354475212896) (lf 11275411588) (lf 11275411588)) (node (lf 132504104607917) (lf 8781587002582412951560) (lf 132504104607917) (lf 132504104607917)) (lf 190221015138330) (lf 3391835)) (node (node (lf 188437) (lf 1130493675819008012) (lf 188437) (lf 188437)) (node (lf 105015911276699) (lf 8781650060673777647638) (lf 105015911276699) (lf 105015911276699)) (lf 7047274537) (lf 9150449837458353291292)) (node (node (lf 11476967587) (lf 1130500274499485732) (lf 11476967587) (lf 11476967587)) (lf 1468229558850871362) (lf 1085498367919390896) (lf 112161729380396)) (node (node (lf 97318121808009) (lf 7231754255613330292744) (lf 97318121808009) (lf 97318121808009)) (lf 696403) (lf 3227913) (lf 8855491097756464660534))) (node (node (node (lf 112161730035853) (lf 8265105231896812109908) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550824099) (lf 7674512144379207122956) (lf 12550824099) (lf 12550824099)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 1270046982634954770) (lf 1130500273425743892) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 35738356244535) (lf 8191210143922015158310) (lf 35738356244535) (lf 35738356244535)) (lf 1630363545429098570) (lf 100066832859176)) (node (node (lf 99517413531813) (lf 1130531060959739942) (lf 99517413531813) (lf 99517413531813)) (lf 129206375243971) (lf 2056403) (lf 102266661453876)) (node (node (lf 129205167022243) (lf 6272568599774962565128) (lf 129205167022243) (lf 129205167022243)) (lf 121510599237829) (lf 3440925) (lf 1523770)))) (node (node (node (node (lf 1204357) (lf 8486457142587358347328) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 7674584199774221926408) (lf 97318390243469) (lf 97318390243469)) (lf 8191327264458147414166) (lf 3227961)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 7010456383720266088468) (lf 135802505322663) (lf 135802505322663)) (lf 7046996005) (lf 6346436651858344083484)) (node (node (lf 990879889489035404) (lf 1130534358420930582) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953567392) (lf 8781587032269226901566) (lf 12953567392) (lf 12953567392)) (lf 1080994218401956012) (lf 9150395803058917769260)) (node (node (lf 1035927981128999074) (lf 1130514569895690302) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 130305886822541) (lf 16577650871) (lf 136351522422836))) (node (node (node (lf 9463472261) (lf 126457528238156) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8560081958509419560968) (lf 4228243495) (lf 4228243495)) (lf 136904298930391) (lf 3490125)) (node (node (lf 954862087519248530) (lf 1130512367248523272) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 8781415873493153955862) (lf 434217) (lf 434217)) (lf 135805726941383) (lf 8486322014807327686684)) (node (node (lf 6510092321) (lf 1130496975696117792) (lf 6510092321) (lf 6510092321)) (node (lf 8338874188302428700867) (lf 8781695132953935151192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792661942320) (lf 7527136367765052981292)) (node (node (lf 2751766537) (lf 1130534361910591562) (lf 2751766537) (lf 2751766537)) (lf 7449862223) (lf 3187075) (lf 131953610063926))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 8781650052977196253192) (lf 131954281685164) (lf 131954281685164)) (lf 14832804045) (lf 3408225)) (node (node (lf 188425) (lf 1130507969470382092) (lf 188425) (lf 188425)) (node (lf 1126002723126591642) (lf 6272640670563140157472) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8121032745) (lf 136349911810076)) (node (node (lf 12013854883) (lf 1130517866685792292) (lf 12013854883) (lf 12013854883)) (lf 14362927298) (lf 811091) (lf 8265105209906579554348)) (node (node (lf 792726454291169416) (lf 5682263782215928414216) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295916691) (lf 3293453) (lf 136351656640566))) (node (node (node (lf 148439304618000) (lf 9150593983432754987092) (lf 148439304618000) (lf 148439304618000)) (node (lf 11363464594523139899412) (lf 8781316788803793485836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709890961569) (lf 3506545)) (node (node (lf 1286173) (lf 1130517865612050452) (lf 1286173) (lf 1286173)) (node (lf 1432179320012849198) (lf 8560199068592405823526) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 130307900334283) (lf 102265856147496)) (node (node (lf 810742502202319010) (lf 1130511270018580522) (lf 810742502202319010) (lf 810742502202319010)) (lf 128656552321218) (lf 1728691) (lf 8633941016587685855284)) (node (node (lf 1053944578930204834) (lf 7674521149379438624776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9003002018649834406084) (lf 3162407) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 8486466149786613104704) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 7010510420318724866056) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777753) (lf 3277119)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 8781343815899115896854) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 195720049623076) (lf 8264898035527627112476)) (node (node (lf 1826977) (lf 1130496975293464602) (lf 1826977) (lf 1826977)) (node (lf 4765294659) (lf 8781695118660283990078) (lf 4765294659) (lf 4765294659)) (lf 62129856929839) (lf 100067101294636)) (node (node (lf 26940786663461) (lf 1130531062570352702) (lf 26940786663461) (lf 26940786663461)) (lf 8707854109071898132620) (lf 136905775456473) (lf 8486340043499488362550))) (node (node (node (lf 10000375941) (lf 1671244) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 7674728314962298044424) (lf 35737416605737) (lf 35737416605737)) (lf 136354006221012) (lf 3342673)) (node (node (lf 5838921751) (lf 1130525561388253192) (lf 5838921751) (lf 5838921751)) (node (lf 991273) (lf 8781505945485701529622) (lf 991273) (lf 991273)) (lf 9076870068535266394278) (lf 7084387479601361141788)) (node (node (lf 15101075617) (lf 1130512368859136032) (lf 15101075617) (lf 15101075617)) (lf 117111747289283) (lf 132507192074449) (lf 8633941012189639344172)) (node (node (lf 57727649128457) (lf 1130531064315183192) (lf 57727649128457) (lf 57727649128457)) (lf 12396716465226540220432) (lf 3252619) (lf 8633995060882726027318))) (node (node (node (lf 9887797121270329483268) (lf 1917034) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 5903624713299868942348) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3424613)) (node (node (lf 172041) (lf 1130517865075179532) (lf 172041) (lf 172041)) (node (lf 4094124061) (lf 7010510435711887654948) (lf 4094124061) (lf 4094124061)) (lf 136905372803241) (lf 112160655638556)) (node (node (lf 8338730055520019054755) (lf 1130496976098770982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663051) (lf 2056437) (lf 128654404042796)) (node (node (lf 1044931881915941000) (lf 7010429355525432049672) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1744981) (lf 3244303) (lf 8265006138411358617658))) (node (node (node (lf 5435957261) (lf 131955623329876) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 7453160222693544607756) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1013431976714698912) (lf 3408249)) (node (node (lf 18143888187405) (lf 1130491477466808342) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 8781650069469870669862) (lf 12819325111) (lf 12819325111)) (lf 129207851638955) (lf 116559507521576)) (node (node (lf 810742502202318980) (lf 1130525563669954602) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535388921869) (lf 2007221) (lf 128654940913716)) (node (node (lf 33538393350187) (lf 8781325793804024987656) (lf 33538393350187) (lf 33538393350187)) (lf 9003002018649834291348) (lf 3309863) (lf 136351925076026)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 1062946280693858444) (lf 7969741112153366380552) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510288983) (lf 3547567)) (node (node (lf 99516339626131) (lf 1130488177992351752) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526773) (lf 7969714098252183502870) (lf 4362526773) (lf 4362526773)) (lf 57731273252903) (lf 94568469331996)) (node (node (lf 1564823) (lf 1130512368456482842) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 8781695121958818873412) (lf 13624713411) (lf 13624713411)) (lf 131957436268774) (lf 7822257251347178405932)) (node (node (lf 3288670247) (lf 1130514570432561222) (lf 3288670247) (lf 3288670247)) (lf 5436465223) (lf 136905574121688) (lf 7527136373262611120182))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191824) (lf 7674755336560062316552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6375956507) (lf 3473749)) (node (node (lf 14429905047) (lf 1130484879725854732) (lf 14429905047) (lf 14429905047)) (node (lf 11584834534455804051498) (lf 8191291199919214952470) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9076870067985174806694) (lf 102265050841116)) (node (node (lf 2617548835) (lf 1130531060557086752) (lf 2617548835) (lf 2617548835)) (lf 116561454579844) (lf 132507057660081) (lf 117659287601196)) (node (node (lf 128104447402149) (lf 5460866824533992112136) (lf 128104447402149) (lf 128104447402149)) (lf 15034097868) (lf 3416479) (lf 117659958689846))) (node (node (node (lf 112711552966797) (lf 117661435084876) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 7010429357724455305228) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3359083)) (node (node (lf 729097) (lf 1130488178797658132) (lf 729097) (lf 729097)) (node (lf 4094074925) (lf 8781650068370359042084) (lf 4094074925) (lf 4094074925)) (lf 136355549880488) (lf 94569274638376)) (node (node (lf 88253503491431971867082756) (lf 1130512369261789222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7181279307) (lf 2023651) (lf 8633895980591412068404)) (node (node (lf 10994736874783114616866) (lf 7969660047360073564168) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 121510599237843) (lf 3227927) (lf 9150449853951027707962))) (node (node (node (lf 3288604689) (lf 128657222615126) (lf 3288604689) (lf 3288604689)) (node (lf 4228309015) (lf 6125039685380314759180) (lf 4228309015) (lf 4228309015)) (lf 843875) (lf 3375485)) (node (node (lf 86322065875085) (lf 1130500273559961622) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 8781505959779352690736) (lf 4362592305) (lf 4362592305)) (lf 9224435015574619766954) (lf 136350717116456)) (node (node (lf 10847144907794660253730) (lf 1130512369932877872) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1495237412451287052) (lf 8121147447) (lf 116560312827956)) (node (node (lf 33538393350181) (lf 7453205256490795139080) (lf 33538393350181) (lf 33538393350181)) (lf 119311441748167) (lf 3457325) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p23928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24825eac23517aa16cc5e7819f035606cc4a18bd311492d3e5a7889e97ab2f3c11a85a1023e0454292831317aa12a439d86df036a0c1449f4c1f836a26e25e7c2350b462f3c60f8c218ad2157408f8298983f08d45d68bcd0b460be40c3859a983b03244534c1187560e9c60848df983a237c45f80f11185237e07b80f311bd3076470891101ea2312601c07f1189238e47180c311f108061008c031195306e0648904983316844b98b7512e1305e2d0836d070a0dcc00f8054982b19d42f94c13832e06844514201840207e44a245c78cea171a608c96116ea257a5f0c06f17c202e2607c68d0c21303624e84a11349302e18f839a98130a043e143858b422dd41b688d3070a2682603c07f00f62282602c5a1104d300e0fa88c6975b047c2d9811517a92d164b084a1133d172e33e85ca847b2eb411e46718b42245449084a116ea247a2a9c5530b4a2d143384c0196d6124a342c6850b4917c601c806083bf050c5ee81df0be219f42fc4bdf97be17ca5ffc13906252ff6079806f00aa2fee2e9867b0b912fe6017806097ef01245fac5a9005e00c40864bf387520eb44cf45bd8c5616ee03785bd0bb916be2f785f70b5e16ec2e2862900092fc62eb806e8b6f01bc2e985d70b5e16dc2e28627000b00140224bef80de0d1c2eb8beb8cea189a5f2c5f70c9a18a25f1c13d03e12f760a1817e976b16845da4bd58b4615a42ae829906260be2414c31b07f60d2a383c4a1068d181e2d083a9075a26045ba897e8b672ef45f588290b66045430346f380620122303cbc70b460c4c17c828d0246046c30385a9021608b40ca8bd503f201d43838be5075e2f7403785d30b5e180c11e8529060a2f8c0e286f297bb07e403a8bdc97db2dd44d14beb8b662f1c5dd8bea905316cc5e38bbb10522fae08a85a3062624bc17c828d019623f2414c5b3178e16a42d18829022a0c4c17c828d0236042c5ea81f917d623dc47a830517d91c1e49e89250e0e2fb6079869c97d7031c06588e10df21bca5f4c91f16ea24825eac8c5019623025a9c03316a508fe11f806e97a700cc0254829822a181a37cc031008d181e2d1831312620be41468bd28b6716cc5de85a70246047c08a83130c0e06f40df85450df223dc47f890d060a14a441446f981961bce06788a08bbf19d42ef46078c0e2f2c0a280390ace15740c68bd5044e1bcc255841502e207cc5f286f9127a268c1d68be68df30ebc1138be7126e0fec37c4be780fe0c145d74be591ee242c03f8305075e2f72383c30512791bce18985a70b4215942ae8545096a2dd43798305125e24fc49c852909ca1c1a5f1c90d019624fa5f0c5df17bf19d42eb4607807206545ea804b17be06cc06588a0847f176c11f85bb0c0d2f7e0d9889c800b00141a34bdd844e2eba5edc4e5120d2f660818ba88b67047c08a85b311f2032c4954bd781de03c4030803711c516ce08a811f0b662f564988bd3819623fa2d9cbbd17962f4c0a081150236047c09185a7043207d42d985a306260be413d8bd48b67168403f80830b6624ec5da893897ab08b42d08bd5122223dc49e808b075e16cc03789390bae2dd42db89370bbe0fec05c4bd5860a1cea5e9c115023e23f4065892e8b6708b41d484e503be17e42d985d500de01fc4888bd1887e24f25e7c2f9179b04541894bcb8b4616844cec14d03e100b60a0838b070a26744d7802d063200325e4c49906952f1e2d385a30b42086c5e2c21f1787051c0f84bbd822a2ef25e0c67b0c452ef64a0811f17792efe017804a977b032c4874bbb8b4616840f64bb9810226d25dbc02f00912ed61c2836c976716ec2fb46618d0619820bbc5f700de16ec2ed416f82de00440bb4bb1828605f25d7c23b175b01bc5d5c6030cf6174a479c0ef01e203cc47988db175300dc0304ba78b420eac1d38ba5934e2dd44d74ba3828a062a5d0c55d0aae1662335c145031917062e0866a973f00d4025459b8b4214920a8c575085a166a0a7c14f02a215c25cec5750b5903e607280f8973716542df8676972f15dc5cb45c38b862e6633f85a4972f096413a4b958b122e225c9c12f17231194340c64f0b7f16fc34085a4971f04bc2324b8d8292006a5c5c573079610b405383f0971315cc2cd46738ce6154a2f3c5e70c7b19e431e4b878ae613442c285988c7318e4322c68d0c892e1609c847a859b168c16582cd04ce07aa305c6790c152e0e00a801709190ff62c1841f016e0ff25c0c2cf16ff051c0f54b7b88922dea5bec44b16f704ec5bcc11506192dde192836896eb0c941b84b738aee09ca5b8c5ef0cf6180a167c5a3059d178633385e096df096c1394b6d892e2dae2d286570cf21a120a4c149029615c25b4c5a106e12d9e2c3845c96cb112c1cb4b638b0a16725b0c117169d2d7e04680ac96bb112c1cd4b5b8a1a16b22cfc5730b3d2d662d085a30fe92d5e26f84db0b0a166a5aac1c700952d4e0e5804a96a319ec3184b4f916210fc45b440f8822103c2c58b4e969b0c7c5a64b4f863a0d425a6c38106d12d2e22985ac96930d7c2218b478b4a19145a2c68d0cfd2d0e0a681e8968319dc32ac6830ca92cfe10185a50bfe19b43434b3d8a1a2cee22585ac96730d7c22346c585ba0b8c39c46a58d8a0b6c3524517879a0f3c00d45158a2a145c0374b37829a064a59ac4590792110a599c2390405) (q (ReplayFast.packedGroup 6 0x5e414e8c4b0c3223dc480890b00f208bc6278c2f01a601bc46085d30baa175c00f867b0cfa19d42e485b10be62f8c0cd88f9187223f40a1835d01da03bc02981db0f352f8e2d085a3176205f45f188fc985f046408d8619120208bc08888f700f21f1c1888c5b11fd186608880430c3230bc03c8c07126130be30c8111185e06840648930985f312c088811d0232168c626822f185e0324470893d011e03b40778c0b0bee19346184c0b8b42168c5d8817d17c624ba30ccc0b0c313176064893c98af2f8c4bb4c0b822201e403888c501fe031606288e092a70ebc5d346198c3231341178c4b0232046c2b4855d02f20a743e381110b4203243748953048a14843e689410a2614545efcbdf0301254e2d1879b17761c5c0ed892e8c331f1c08d8195033606a430c8953129231744cb4953832a18641288111033606a462b8c4b0232046c2b4855d02f20a743e3811d12a6050c63184e51816317c614895098c704440648c61927e14e44a04c0b822206540cd81a918ae1f1c08e8c4b0232046c2b4855d02f20a7430c825112a6050c2d485a70b42139462f89ab13720db41b885411815317e1178c4b022216841d7806f0bae19d42f9818309420324623c93916ea24da4a9c5a918be254c61c897718ca25e24a9c5a912a2254c2a08c63129d18660888195033606a462b8c4b0232046c2b4855d02f20a7408e85a10b460bec626822f188e317c630894512a207c409e861905d93186088811d0b5230e44bb897918c231962a0897518c711dc23087c098c330e42d0852112f60ebc03782ed0bb2199c30b4c5f925e30e44954c5780f201c403e892b127e231449d820f0a820932623c22f18961f1c08e8c470cce185c1764c4b9896315a62ecc3912da16a42d385a104a230a429c8541133213944c7836d18160dc262bc7c70222046c08c88f7120201e41178c570622312462dc1a118b3046408888f702362404181811d1216313c2d18baf03e62eec47e81db0fc1315e08c811d1216313c08d8901045e044447b80790f8e16842d1806f0ba619ec2e480d31182007c61788dd011e03b4077805500a60dcc0f9836d1776241c47e837709ca31564848683121d314e17d8c5183e6092a1aec119022223dc2d08017010a023c1b8800d11ba241c1ae80f700a9034e08c811111ee03fc06988dc989f16841d383ab120e2dd44824c4b8222046c1438c4a989b046c0888c4b819224ca624c97d050e23fa623c229028616842ec85f500de060c24c85190a4a2e9c4dd4c4585861f6a2fec5db03ba19342fe4c438b42168c4a38bc312d518662d086150c3219d432685f30bb6060c0378499075e14945d34c41988224a261cc1471871310615e897a987f17741a4862b8c3618aa104c5a10b4608240f64c3d8a7214825fdcbfb00dd2d4603783b916a2174a61dc96b057a25f261cc5a10b46081c0f74c2f818a30ba33fc5650aba168433f4c37857a039a61ac2bd03b911161e48459088930ce088810e9863176c2e7806f07420e9c1d58c17127130be06988f6985b189c1a34c2b8ad2157414a45d18c6e186c2e84c29841e092a2f8c20f0be116ee2dd8636979f17f4006864d0b712236007802f021e03b2410c31b06891f1e2d088568d0714ec29046478d06191a31dc113052d184648d81191201077e341863a81fb16842d180fd054e1f1c308882112fa0444499811d132a077c4b681f1179600644ad83710446263c1d38be683bf01fc2d08221111a266429085250a4e126411e81df0756256c258898c911b0ebc1108be6904b07c44b648218232209441085690aba0a5a412c5690aba0a5c161c2fb05862d62410c30d0f9316842d187c88c231f1c15380fd1042184448a48218b422f2c44681870eae246448d85570aba169c2d08219037e0c342cc892705fe2094410488d9232246c2d085a3061a0bfc3e4c2c30fb5184615387c702f20c3415389190f8e246c2d085a30c221f1c48d85690aba0a5416147c7854e046c5e78918854f03f4153811b01fa0a9c08a8911023e032c47a42a796b215a42ae85a1054e246c3af824504860b0c44982950386061c49384c311191d7e2d087568587168416182e7104d0b0e2d087ca854f046461485a1054e09143ab42a78b42209c2b4855d052e2d642d082a705ce1f2a153c5690aba0a5c2ab85a112020a9c16181c90b32265c3e484cb0f8d0b0e2d085570ad209cc156875e854f155c2b4855d0b420a0414f82a712b606ec0e18273058519fe29084b681fb03f45ac461185fe1f6a07ec0fd0c221a3433f82d50b491e2e4c783a913310b0e2cc878a81fb03f41618c2d185520962628824985716843e58c2b05ca15a42ae85a1052a06ec48c830d05fe209a616c2c30b420b9c4138c2b05ca0c340dd827d122930ae2b485a112262dcc0ae878c85870b942d082c305ce30a441342c382320b941614c2982220c3a161c5690aba168414b87ca81fb0b5407e82c2984b046414b4bf997b20c4a07ecc2501fa046c44f8bb7118607f40fc8913038e2462474c1f5122503f60f9891b115604644808c29119e2fe407f80fd11d2030c4994c2983fa07e44a481c712f93096612891b185204444994c298232309e064890081ff168c04780ff01d9309608d811f022a23d4064891097ab0e2c03245c38b86184236fcbcf17aa1b7a611c91709ca) (ReplayFast.packedGroup 6 0x44c08f817b019e00142d485a3036208bc11182290c2224cc4ca896d12fa07b461e82090a7609144cb810b119e11dc4c881a9050506c62d0812d0a421454089811f02f600142d485a3122a24b44ad8965045608944ab895903da30f41048c390a7609144b3810b1192250c23b896303620a0e07984610d2d04b628a811f025a066e0cd82310466256a0cdc969045e2662096c515022604b406d8940825b313c28a811f02f600142d0812d12ca2654492819b12ee0af414183a9075a19c65f689aa8507066c4bb81430b4201bc2ea85d70cfa19d42fc862703c613944d58b7506e2268c18a8706833716842d181f1003204f40a3837112a226ac0cd83a902ee12642508351134504b66278515075e19c40968c1700de175c33a86270506257462a8c050342066c6214c558b42168c09e81f105f9301608f811306220a242e78c05060630b2602c3af180a30b621f8980982f145408f811306220ebc00285a10b46245448d89111232245c0d0830303e204f4602412d8a2a047c089867106220ebc002812d122a246c4888919028606841818c048ce30ebc62780050b42305c3e3891518aa245c611806f09ca2dd41b885d70ce230b448f4c55800a16842d181f11872006409e8913033605dc24c84a106a2247a60bc3af189e1454089806f0bae19d4313812d0506173c1d78c4f00de175c33a8627025a0a0c2e9867b0b9216842d1843f12e607b410481f318e223524aec43f12c10bf621f8972850716842d1835706e2006418a81f112ae1c1c60c412d875e313c03785d90cce185c2eb86750c4e174c33d85c90a2a044c08f85650aba16841418b7506da0dc425f8373062a04b418f83b1176a0bf44ae870711a603cc60b495d92ba232401280f300a904b62d08515023e044c1d7806f0bb2199c30b828306e20c545ba85d70cea189c09682fd925a1c1c49b412d82f6145408985a908ee168408f83af00de1764333861705060db41b985d30cf618c42e485a305fa0af417587f30fde04b42308c170942258a17ec99108c20ed2141c5cf05060a2621f898e850716842d182bd05d60bbc3fa82fd087e10f4271896105120a0c2a94c4f8a2a044c0bd800500f201c403e8911127a231449d8bb50b9f10fc49c4515819e001447a817b121616842d1851511fa07c400c837117c505de0bb817e8a2b033c0bd890b189e23ec2e785a10452145448785250a42126462a817f0bee19342ed806f191301ec03e88ff0a76242262ac1a1035223fc61e890c8a2b033c47d822902f6242c627800511ea14545f1c43f120d14562e785a116ea0dc4482831509420d1c314864d0bee06940bf417b819e00142b4855d0b46048c090829d120223d447d85150342066c47f88f9187223f415e8be302f61e6a5f1c0cf024223ec28a81a111fe06a44868c3d000a23d40918901033623e461c88fd057a173c117811711ee01e42d18c5517c61fca62ac90f0aca15742d085a303c61fc42fc84bf0cfa2dd42ea8907075201ba616c3150cea30b261ec5a118792f8e2b2855d0b42243c25f84e516ea241a28ac0cf0242048c480811711ee0c0428a4519873a01ba28ac0cf024223ec2e7800511ea048c480822f022e23dc03c85690aba0a742d0851502fe126428c852511fe243c250890516ea241c1d4806f0ba6175433d867d0b9217e462a88fd057a13940f145198b9e23dc03c8901046a0c443e48c85121e146460245cf8b42168c09e814303e223f228ac0cf0242048c480800511ea23ec08b88f700f22f8c11785690aba0a742d085f70bde193433d85db0c06173c624831104821f2429385150a42243a2e7c121019e001447a88fb0246240411785f70c9a17cc33a86150b9e315447e82bd05d53156002812111ea045c47b80790b42168c0f6820903e631c44604be3845e16842d18be30bee17bc2f9864d0cf619d42ed86030c2a01bc17482bd11fa07c40f6801903e60dc411d890711fe0ea41ce8c54990f16841d483ad188d2dc62d085250a4212642938b7103013016118807b00de174c2eb867b0cea180c2f9824102fe144c6024c858446168429285210932149c0bf8b7196e20902641c1f1125d320608b8123126531fe4ca8115127931f60f981dc98f7249408b891098f30af417444d18b4214942688520904b16842d1813d0286209263bc38b00c531d61fc845f08b931c600f8c7098e712642924c7181e6014a637c97b18722552002c0cf000931b6115822112f931ae46280ff11c131a62d083a50752268c4dd8c6789621492632c9bb09ca26aa608c5a11821318e119897a98bf0c0c1204c5b84fe263a625c5a1129a2dd41b8894b062a0fec1a24bc98b42263c5ba8371131a006418a83fb1792064a0bcc3fb0fd9034e13f8998800b034c3e38111023a046c08c88fb11ee24044858bcb00f2313c47e822b00de174c2eb867b0cea17143138c4b04f6316c48384e5121e05e40024c5b8b422dd41b8890500320c540c98c4d89320d1a625c119023a242c627811b1202034c47d8bcb11fa08ac08888f700f201bc2ec86670c2e0c041764c3189320632002c5a10a4a12c424c8005120930be23083b88c330bec128435d8b4212a42924179832a046406988fb179623f43e385a11746062c0c888f9003206c41b8890d120e12a4272890e81a71f1c088811d023604642b4855d0b46))) (q (ReplayFast.packedGroup 6 0x237a303c22b0bba00143158121124a266c30388d88c5708ac2ee80050192240c46088f50c0f00945fe45dd86ba0eb41d585b79376045c09089410192243a1aec0d30b42148429d835d07560e7c4d88117024224fc49d435d81a61684290853b0a4e149424c812d06ba2f2c30385b712f226cc115806f0fea175c1db867506e6189c1b68347063626b22dbc60701a61684290853b0a4e149424c8005025a2f2c3fa85b70bba18ac1a4834707f60c5418d8371120e044c49c462b8b42189c33a85d700de08ac48b8975076e0dcc1b682fc8bbb04b45e585a10a4a126430387f501a6148429d85270c56045c4bb85dd136118ae2db812d1796168429284990c0e1fd406985210a76149c497893b0bbb08ac1dc806f08be177431589a48b6f04b45e585a10a4a126430387f50a42149c2db897f0772117c4d286270cea175c037822b008526961a4834707f20c6c22e8be892ff16dc06985a10a4214ec4d88121127f032448445b7825a2f2c2d085250932181c3fa80d30a4214ec2938c2f12ea08ac0dc85b68feb168431a86370cea186c31385dd068e01bc18a831b04560dc44b946b988c22d42303c0db0c0e24cc08980cf1201181e08a811f0507033c47b41b7990231fa069c0d3036e25f408a811f050624c20dbc12d1796034c4b58005123216a42d385a10b460af40db8607131214841ae84b10a9625fc1d583a5130a260408b8bb51262042c46680f30d7106de0968bcb01a625ac0028919057a16842d181b712fe2dd44c084b1131216f627287f489631684633423d84560af4005836303c506de0968bcb01a625ac115806f0bb2199c30b800501a624640968bcb12d60af40db823d12610a0e06488fe847b2f2c4b5822b057a0c0417541b7868615742d185670226045c47f841502f22612069c12d0b4e168406d80d30a4a14841ae84990962149c2a583b10506089449f8113022e16f403785d70cea189c11e81b71372243441483fb135a0d2c18a8370836f06dc2db423d800a04b45e58225123e268c4b889a5036e08f421f81f9070a267a2dec5a70a960ec40968bcb000a168c5d3891f134625c41d382bd133e0e145da85bc974f169c2a5812d179600142d183ab074a31ec4bb89ab057a2ed446c85bd843616f249fc283044a168406985210b4e04b41ae854b0a4a12c424c80db000a2f2c2d18911125e24fc49b82bd036e16dc1d28939176a086c46285bd83f21c6a141c0d3025a168429284b10932036c5e58c81050624bc4998937127a088408f83ab11ee01bc1fd8c3e8507036c64080d3025a168429284b109322f2c0898115120206844c6899507f60eac2de834881a7036c002812d179616cc0d0828317da04b45e585b30342036c00285a301a60a2c5d38911125e0c4415e87e085170ea41454ba7800a04b45e585b3034201bc2ec86670c2e044c5f682eb174e23f415e88f4974f04b45e585b3034201bc2ec86670c2e2fb413f82ec81a700140968bcb128231040898117121e26ec5d3806f0bb2199c30b80d305d12fb6002812d01b616cc5e581a105fe0a0a5f4c5a113562dd41b889a317930c541a3428b8b42321c1d78bc8850b0a2c142855297930eb408b867097572dd44d54283990224cc48d899502262404045843f050601bc2eb86750c4e16844c78bc916ea09ec4c683fb17c1261e0908697819223f22ddcbf3134e0e944d74515932a04844804511976a263a021c04312ee048460e88fc847f26540908c2683630c0c15e8718834331b4112896c82f701bc11e85d30cf6180c62f896d03ea2522096c0050b5216842d1817b0a2a047c089812d0a42149c0d881a1122a24b44ad8965182201e403785d30cf6180c288831112b20c0c62f823f036e07cc4b381ed0a6e255c23b8963057a11843eb45118a2a044c0d0892d00f206c40bd8965182201bc2e9867b0c62168409685210a4e14ec6178962834306c42d0812d0a4a126428a811302f6168c34b8511127a01e40d08987035226141818c85027a050c2dd41a98b42148429285650aba30f429d84bb13622dd41ce89aa83431444096817b034206a44c28c3d1371261e03785d70cea17cc2d085a302ee2f7462b45bb83e225da288c1b10b4204b429284990a2a044c00285a30a2216ec488807912ba260c0f8813d02ed260e48b814302ed25762d083a707562fa22ddc5110362168409685250932148428a81130b7617bc3838177074e0eac623470780f601f4498853b127517be2d085a3027a050c64145bb8a221a5c0d885a1025a149424c85210aca15742d180790b76130425d834316ea17bc09e814303e210fc60c45ef8a4e05dc0bf83a1074e17bc4d4867b0a76180c62f89808b7701e428886970362168409685210a4e1c1c4ae85bb00de0c0c5d5824092bb168429285a3074e0eac4ae8303190a04f40a181f1183125764c384a712fd14462d0812d0a42144428a8113000a06840d48bed180a1c1c4c380790a6e16ec1d089828b7700140968c050a2a044c28885a10a422fb40d885bb12b9301648c8c3d124d2fb6630893092bb168409685210a4e1c1c4c38537185e260a383c5a10a4a15942ae8c3d09762dd421f89ac8d2f06c42d0812d0a4a126428a8113023e05ec4998825132a01e41418177034206a44be8c3d132d0a0e2d083a70756263c5ba898c8363168409685210a2a) (q (ReplayFast.packedGroup 6 0x309c6404043808602242ee835d05060f5c03742838506010e0048127022a010c0db45b792da08b44cc43d7825a2f2c0028125177a08b419ac697125d0a0e004828308ae048c11f8c808507022414180c90112177409685a1121610fc483837107ae0c7c4814089801202d408f851500870a240968bcb0bba00241ae899912da08b403785a106e20f5c18f898a801317741ae80d3025a2f2c172838100de17542eb867d0cea178c2fc8627010a0024089811700860cd40738987000e022404581dd11ba07cc48e8bd911f207f44604335822e044c0968bcb0b420af430388fd12ee25cc1fd8371062a0d12021c0ef025a2f2c2ee835d070201bc0428009022e044c02185d90cce185c2eb86750c4e175433e85f90bc6034c0728987066a18ac46885b712fe07cc0ee89b3028223e24bfc5a90b4e16840308067002600ec1b883908b6f159c2ae8343082a168c2db8179118123465e5838103762e8c13d82ee8c57159c2ae8343082a168c02780f50b6e05e446e4335825a2f2c06985dd06ba0e0403780850012044c08b89870c56010c2eb86750c4e175433e85f905ca16a42d385a1123a269419a899b12fe26cc0f98ba911a202ec1cb49b383ba07840a0895512a2139462549a5825a034c1ae82e5179617741c0806f010a0024089891d0086169c027821d134a04dc125824f0386150a4d2c12d179617741ae838100de021400485d90cce185c09d82fb05d5261e2b3855d068610542d188fd02f225da48ec5690aba1fbe0dd8297174502162ee835d025a00142d0893f06e20f5c18f891c80131fbc042812d179617741ae838100de175433e85f90bc60af400480e6918f0fac21d47ef808604b45e585dd06ba0e0403785d30cf618c42d08975125e18844bb843f08c225cc1da82e986e60db2062c03b00c10026004800703ba07cc4634085808616a417484770242031402185a905d211dc090812d17960d741c085dd00de175433e85f901ca034c2eb86750c4e02143f780ef130d0ba60968bcb06ba0e042ee806f0baa19f42fc80e501a6175c33a8627010a1fbc07782e90242261c062c9a5018a23da4d2c0f1019223724c3c12d1796266c06488c5125e261c495499b91fa230447c8987975223be0a08c7c8fdf03cc497892b028207f40ee42e981a60d742ee8005025a2f2c1c0806f0bae19d4313804301ca021407782e5024a0ba407880f3130e168c47788f108c21fba4c3c5570ad2023419a8273015525fe2d0836d00c62354476c43f11b10cd60968bcb06ba0e042ee80d3007e00dc465862b11a10ba60968bcb06ba0e042ee80d30b4224bc49e862b0b9e24d405dc31f06e10216077812d05ca00142b4855d028a06ec2f8818d0316237c24c803d052e02ec5e4801a808704b45e5835d066a24fc021835d066a24fc0968bcb0bba0e0403785d50cfa17e42f182bd010a0ba40ee81f312fe002418d80e7127203bc07880f311da2ea446a42e986ba0cd449f82bd025a2f2c2ee838100de176433386170ba619ec2e2834301a604f400182e90c33065402242e997960e042b2855d031a062c25a827b0a821864174497f810a0d7419a893f057a231e0968bcb0bba0d741c0806f0bb2199c30b85d70cea189c2ea867d0bc6174c33d85c501a60d1c24c86bf032a06ec0228001003e008c073892b17ae231a35fc191049609ec17d82e88c5701bc2ec86670c2e175c33a86270baa19f42fc85d30cf617140128317068e011424c8195031a064409e827b03ba314c174408586ba0cd449f82bd025a2f2c2ee838100de175433e862d0bf2178c0898117010a1fb44cd890b137626ac18c808b09ca039c0f0836501de07cc1b9805100ce2362042c11702260d7419a893f057a04b45e585dd070201bc2ea867d0bc6021401f803b0fda16de48588f111b2022c07a80e6810b045c1ae8335127e0af4002812d179617741c0806f0baa19f42fc85e3010a04f40f186bf18c9021608b811306ba0cd449f82bd0fda0d7419a893f057a04b45e585dd070201bc2ea867d0bc618ac00d808501ce03bc63b862d0bf216dc4d588d9063625fa315c35d066a24fc002812d179617741c0806f0baa19f42fc85e3068615942d085a30ace004c18a832f0c560af435f85b7130e045c4d24987857a16842d18987024226962de89aa930f0af42d085a3130e16f44834987857a01bc2ea867d0c5a17e42f1808b01ce03bc63b80c9118a24e44bfc4e503c201441b246bf857a1afc08987ed8ace115c2ae8343082a168c3f6843f07f6241a49fc12d179600143fac7c7184624a235fc6bf01de31dc3fa80f30b9d1fd621f88d48d7f0af42d485a301ce001c0ee81f30d7e2f54085462b866a00140968bcb122e010e4b98607008624ba310c12d1796261a021c43f0085181e08b85c9887e25da1c0c22b18c50cd62ee835d025a2f2c2d0835706da0dc41c08bb506e60cd44bd896f04660f5c0374335862a004c00b80190bba0014096822b00de0cd41eb891d11a20af400f85c917fa044c49a45c988ae0d0c2ae85a30ace10540bc890287af175c33a86270ba619ec2e28315003200940228347032a30c219ac12d0bba08ac03785d70cea189c2e9867b0b8a0cd408b899b17d2009424c8045032a063219ac0050bba08ac03785d30cf618842e485a90216181c49a88c5004a0cd402a83d7015a) (ReplayFast.packedGroup 6 0x2304482837710c7128443147c3841207643da88d307161f0c4b147b58b421ed2469c4a11342234c3e1c3770f751ed63e1835f0f69237648789b5066a31bc4d3808b11b923c63f6855d0aca12fc47588ef887e2592475c43f137630343e248dd8636009c1bb807700ae00342dac5b50b9923465fd80568fe3065402547ef84fa1fa23f6c43f01c60a1c4b247e984fe23ea0bcc5a10b460a1c482890f0bba05e2383c1cd00950d7600085a10b46229444e835d117506c615e843f036226ea2e7c5650aba25c425f85cf0f891a5e0008b4e8b7b0af42d085a30b7a10fc4dd41b189ca06c2341c1cd0a82136a33fcbb7119d19c60d3808102ed18b64d48081127118ae4c880811265188600088a1010222ca2e3c5c7045608a44ad45c78b8e25b228fc67f0a3d18661d284b1131917762ee890e8c0f26044b584e51311068663681a112d5177627288fc8b9f25ec25089568b8f08bc4ab45b79782171229dc97318722532177c5a70b420bba288cbdf00dd138e2d0868288af19f4316443d8b420e841ce867087af069403785d30cf61714022800302ed0e2e4ab820911910e16467820912d90e064c8846913250d76143835b89ca1e621acc11712610cd64bd820911b50bae2b2855d0b420baa177c2ef0a410c6601c806885df1494254854a85d71484292853909750ba61dc8c750689008e174899f12e20e7401189a085d30d0c1d2839f12e6008c4d4428b844a08bc4ac428381160a1c5f0423f89361fc20d8c965137615942ae85a10b46268c25f817989421fc2096c51310ad034e5de899880f326bc2b2855d0b4612fc5a287f280db09f44b04009801201ba035c8d5043600b60fc81b0804715942ae85a1179614842928537097500262eb80058b8e0112000c5a1000a000403d807100fa002448c88c312462ed4341893e8013008c0048117025a04540428bcb00860af42d187e68047159c00481170aba044c1a18415022a000403e807100f604b45e5805100da01e415e806b005a10fc011898480d701ac46c8bb5136101ae2d18178805b1fb44d54023825a2f2c000807100fa002408b8051022a01e415e811300da022c016806b063610fc4dd88d909ca008c4a881bb0be204cc6144079932a2644467843f0a2101b607188c1176a2422028c977119625d421f8bb512e500b60968bcb000201ec03e85a10a4200b40048117022a01c40368991057a0142036c53b119a26145da8c2c80a3002408980010b4214846448567022e15741a1841500fa168c0bc89b0805b25ac29d89748013000403e807100f2231449d8bb512720024172843f036d0026000807900e2231403e893b176a24e40968bcb125e00244a084e50b42168c499802d057a0c6449a835b07161fa2016c00100f201c4462807d12762ed449c812d179624bc004894109ca01ec498806b0ad2157449985cf057a24f409088f70116008c3f7892a8047008c0a08bcf03c5002600080790b421c1c2904001825a00142d080090002247c5ba84b1127d000600480d3025a2f2c2d080010226045408b808500a2010c1ae82bd00de17542ec867d0cce178c30b802d00da2dd404480e3047e022c073423f857a08b44d5843d16b20bac17784e305ba0a12116c2bd0b42168c2de40e397c6242a044c9bb087e0a0a036cbcb00860af4482827f05dd00b609680090002045402880d3022e0d7403785d30cf618c42d085210962149c29d89a3134210fc1db82e9133d0006004812d0b420004091812100a200b40448b750962038c064806c81c7243c1d4890681130484044405180a208ac116898d09622662028cbcb12da25c42588380805b00b40008121024600240968bcb0b4201bc2ea867d0bc617e40288b750962038c11f80e7000e022c0f18bdb121d08fe00080e30246115c15e823f1265038e0968bcb0c4224ba028c90512e226340458c36805b0004090805107ae00b4036c28b128100b60968bcb00120cd406980f3005a0e8c1d483850bb900b6079806d01c603942d085a3050623cc46d839d06c20d640f9820f136a1fa40f08955005a17ec2dac6750b690cd660c83a912f501460008121024604b45e583d700a2019e1c085b680a3000409083d701ca03bc00480d30b4201bc2ea867d0bf218b419a860716ea18644a08c81127208f4272836503c20dcc02881f300ce231230cc0e501de0484069812d179603c407980c911ba23042f8899a8c0f03bc49b80f101e623ac46985f1175223bc4a54335825a2f2c19a40018002181c62e890a8c0f00042d0843f01122dd449c85dd8192241a044c00901110f5e09680090962022660d8936800304b4069800906ba2f2c021811f010a0af4115806f0112175433e85e30bf2039c000800703ba07cc03785d90cce185c2e9867b0b8a034c17582fb0c32092a1aec5a10512254c4d18c6917550a262d08521096214ec4d183a113410226077812d17960024021811f010a08ac15e85a100de174c2ea85d90cf619f433386310bf2185c0448289134626ec49e8b7501e203cc4d588f111b213945d481f303c10a26042822b057a16841758301126e2dd42e742838b422e92044c00901a604b42d085210962149c29d89a3126e30bc4d040858b4226344ca8b750511010e2e48c18801300140968bcb06ba17740048929122e0214116806e8013022400480430246)))) (q (q (ReplayFast.packedGroup 6 0x169c2d1821b0b92021421f893d005a2362042c43f1309014e13e8c78808700042d085a30086246c44f80530fea07c4008804880a724541178921046a16842d184e30a4a30144918499073a014c61c820903e2244c461813d033a06c2029c92109c6248c1ce85a10a4a126411a8c05122a000444f805300ee2edc4614053845e069c4c14043800215942ae85a10b46014c02188ab01120214073896c836301dc0bb408580860224069895b131e00044558053068615a42b2855d0b4213940d8829d1202021408b8c8105fa00bc38384b7132e127460442fd8b521684467810b01e60a0435842eb9322263c2d485a70b42233c1cb810b06ee03cc36941b18686048404240898086000445585a10b46148404481ed03e209140bcc011009502262e380430b42149424c8c3d132e138c4c8895b131e0004455867f073a209403b81a702ed01e65cf898a8087014c00085690aca15742d085a300f2010c458896101120a74483828702f225cc073c1f10032039a044c0430b52044c615893901120af44b9820911aa042c079806d0d6902262d1806d0f35010e03c819b00a616a42b485650aba16842d18089053a010c08b81b1187208240f8810b0032039c00085a1114a227445d88a11146226414383a9004e03cc03986b106be2ff20d8c043022e15a42ae8089053a01e41ae8bb703610b0e2728c44836315a42ae829d0b5216842d1810b03620af417584e505860c3c3ed42eb8b4625a44a088db121e0a1c11fc0f30d5106c64ab88cb11fa24bc14380f30d69010e2b4855d01120a7403c8053068615942d085a3008607c400c869701cf240c25b83508087010c15e87ed01cd022603c8053068616842d1811302421a5c5fb8049002200bc0f885c9057a16842d1843f011224f446c84e501e61af2073c5a10b461e64272808880f3014c2b4855d0b42138c61e85210a4e01e44b089ad045e039c14e8907050e06a42d085a312e614ec0f6819d048a1ba20d4c28702f3168c15e879a81cf26a41a18113024224e431689ab087a1ae203cc5a10a4230f427185a90ad215742d385a302f20a740738c39041207b41cb8247048a06a408b810b00f21fa414388f7121a230447c823f01e60674173869280f301e407286b4835310fc2d08525093230f4271895111b21fb40d48965136226e40ce822f00ee1442073c5690aba05e414e85a10a4a126429084e30002171c0d88117016a06dc15e82eb11f622944b1892d011600bc1ce808100de175433e85e301ce03bc4bf824500950bae08b827d02861684292849909c616a42d385a300f21e640c1839106c217dc01d864d0bb601bc0248620836f045c00088a712ea24bc4ab88fd005e0e7404082870fe2144205ac5a90b4e168c1cb810b036e0af403c823f050e258c49680b5119108fe2d188f7121202d446041b792ea24bc4ab88cb11fa0ddc07982870d5906c62b4855d02f20a742718053068600040d88bb7169d06c62d485a701c60e5c02182bd04fe01e20bcc5a10a42138c2d18113024205e461c820903da07c41228011009600044528899116e22cc4508621114608bc1d38377121505e609080530686171c021843f12ca050c09081130b42149424c8c3d09c606a449e89b10ce226e205ac0f306ee1aea03cc5a10b461e641af879480a70bac2dd819b00a6263c4ad80d3131a209418d84a100f2240404580b509ca25b41c28c391292009c00685b10cfa1754312806f105201cc0db40b580f224042b4855d053a256c17580d3131a12842b284bf0b42302203cc0b5087e1452029c55d05d6159425f856900a625844d78b45066a0bac4d78b450aba159425f85a9022601e415e80e512e61b64104810a80a706c4175819b0aba159425f85bb0b5215a42d085a305fa0a7423081170b7a05e40ec8c39041207b40f8810b03e604f411f85cf12be23ec496838b12860c6c04580f3004e01cc00685b500a5173e0008287113a241447b88f911821a0c2508073121a06740bb423f8002173c11f895f114a126c3418966847f173c11f86831819173e2d1879701ca1aba11fc001115e226445084a101e61aba0bcc55d0aca12fc2d085a306ba173c341817912be255c4b382bd09ca08fa2dec55d0aca12fc00085a90b4622ec4b4890f134e1a0c14389bd093e1e5c62080e50412042c35744618ad2157417e829d03620bac2b284bf0d2e1a0c47842fd836215741758565097e15a409086970d060a5421f896504fa23aa0d8c55d05d6159425f8569036225844d78b4505fa0cd614e8907050e1f1217ec9a90b52044c090893908ee26ac230888483630bac0cd855d0aca12fc2b485bd053a06c408b82fd009e082419a85cf02f208b41c54179850e05e415e88fc8b9f16842d185cf06b70af41ad435d8002229c15e835c866b168c4b4890f18820a1c3c942fd8aba159425f85bb0b52169c1cb810b05fa0cd44b188c9125a0ddc07986d6866b169c2d4839711e6234c3da42fd8b4625a448789b511b60cd41438377057a1e520d8c5690aba16f414e82eb0aca12fc2d485a70b42168c0d882fd041207b40f8839701c607cc09e88dd04fe1f0a2dec2eb033616ec08981210b7a0bf461c843f12a226c449e8209123a236217ec2fd12ed0cd64da833518de250448ec37700ee242e0138bfc9207004438348f38b4e16a41cb82871212) (q (ReplayFast.packedGroup 6 0x10c1888053179606842d084b100ce14842938537004601e615e8079009106c603f8073119901e62d485a70b42168c018802f17ea00d446f83990d7a0d7c35d402392d624bc011897900fe01bc2e9867b0c06317c0ca81ad17a62512033c02d00860bba029cbcb0002168c45388a911420af40294043805a00042b2855d008601e403388ab03820a14033898f005a2f2c4b6807901a6139400088ab038224cc5df82ea80cf01e4021802d000215942ae81b11162070414281b1000222c401681c100f226bc5e5897300ce169c0ee89a90c5a150c1d1806f03c207042ea85d90cfa199c2fc8617186a094462841e1979625cc00088b1027a05040c6894d00660cd20d8c079008600b42b2855d036207040f0829d045a0a1615d81dd0a820a12116c22d1772250214ec1c1179624bc0398bbf11950786016804300f206c40e081e10576070414e854103b90aee2d485a70096004c0178035069e0e6422d83be853b15942ae8285896a08f60bc818c83c300b45e5804300f206c403385a7047a07742a181e1050a1c1c255828980260d42142c5bb00dd078615e81c10baa176433e86670bf2185c128824b03e6078461a813d0282063419a803309ca2552128c2bd03820bec1238c790d7e09ec19a8011031508f60e08bcb00ce169c4bd8975075208f44b881dd0a86240c11fc4ab031908f618d806f0ba6175c33d86750c62189c0ee852705d107760e0830f04a106c65e58001117608b44534079805a00042d084e3096214842928527093206c4455898f0c322644315898d03820c6c1a386230cf618c403c83b6836300b42d080430a4a126429085270962138c5e581b112e626a4316899f04560e7c03785d30bae19ec33a86310c4e0ee463a8348836300b42d085250932148429384b109c62f2c04481c103620c3c12581f3047a08ac11f81dd127624dc03b831b118a0d1c6148625125619f40a085f91869077627181c1177e077211fc2bd045607cc0d8852700de174c2ea867b0cfa18c42fc81e1186a000c0a0835f11a20edc4a7820f11ad08f60d88bcb125e25d44b8808106360d1c311867b0c620edc1ba8b9f12dd0776040807311ad06c61d2839d1341022600088a70c4222cc457822b073a0c6c5f740438086077203cc37500f1010e0168bcb0b46010c49c8973057a0c3c18087e0808700b45e58043061e10fc49e8977057a0c040d84043805a2f2c27186970962010c04481c1061e094429c823f047a02045e8423f887e26c211ec06f0bae19d431385d50cfa17e42ab855d0b32168c21f893d12ee26e44d182bd047a0c043ef834709921baa044c22b0b91010e1d28288805b00b40218919122a246c2b4855d061a0222028c499130500b6016898f00a2068e08b81a2841b00d40244051805a256c021897d044624cc03f805101a61e2c03785d30cf6180c0ee8305033e0904293852b13220f0c06e838083bb263c0d1c43f132901464be893312b60c140cf882500fe3212016c02d022e0142036c5a10b460af41614051808615a42ae80510346260414a806d03c5068e02880430ad21574042843f12ca022614a82ff04fa1e82028c043061900b60218311005a260449c8303034500b60218311005a15a42ae85a10b460224090829d03ba07b40f880b5041a0144496893111ee0a1c0f1c2ff0f4101460f985690aba0a74220828b0b460144181807f0f920d840f184e1047e23ec3d0828505761f8211fcbaf032e1e8414388f883c725a44aa8197175d07762b4855d053a0c4414585a10b4606dc0ee892d125e250447b828706b50776181807f0f920d842ee806f0bb2199c30b81dd09ca255c14387a083bb25a44bd828718f106de2d085a30c0e30ec62240898086022404241b18b42168c3ed843f035313944dd41a3800222c42d187e101ca2fdc364406b80d600bc0d840898086022418885a902162f44181843f11b2067607986c8816b169c2d085a3178a07b2016c5a1005a168c0f880b500220124073c1170d2d02d602185a1005a168c0f88147027a0044292852100a202d419a81d1009502d600088a51142301c6098303190901460088001009222a2016c0430ad21574016896112e60144089829d0352241a028c9730286260400088b10b421484292831112720c0c03f806b190a02d40d189ac805b00b408b805101132edc34b4051808617240ce80e6805b16842908525008615a42ae831100a2048414e802d01120af45db80010b46229445488a1113a0c0c1438790816b00bc19a40898242168429284990a420a2c0db8537011100b602183110ad215742d085250a420144090829d09320a2c2d485a70b46086c08580b50a6e022415e823f03ba24b401688c883bb050c0ee8bdd0306068c143890c83bb050c2fb85f30c9a19d42ed85fb03c607741b081f9180601ba11fc5690aba0a742d189591262312411f88cc81130a2c4b58957125e23f44bc830300fe0a1c0d18b7080a3010c18885a70d2e022401783350a960144477433589a6012a17ec2ff0f2106c60008049116101ae4b989810b4e168c035419d857a010c14585a70b42168c10d88ed03f201d4392843f06c2259403781430bf9039e08b808480a70c0c3e8405180860c4414585a10b46022402882bd010a10fc49e830300fe1f6c1b0806f0bb2199c30b805280a3013c1d880508113) (ReplayFast.packedGroup 6 0xc941a740e7800222da071c0011169034e00088b28187000445840b5800222ba044c0011159021e00088a8810b0004453407980022282037c001113901b6000889880d7000444f4053800222e2028c4890035012e28285ac808719b42ff402f8a1a0862015c27d005500b60198048805708bc63c8bb10be619d430a4023801a046c00685a3005a0be40118bbb00d6004412181230002012c5a740238f8e00342d1802d0246047c17c811505ca16840118043005e00ac3fa85210492012a015c5a106c210fc63f896512ee00ac114814309c630f429289b1137212643384043801a048c08a82350b42010c48a8911124a245c3fa88c304522574602852500e6069c02840438b52003408a810b005a0034091811f05ca16a42d3835f01c610fc63f89650056236414084e301e60e5c3564023800222744528281004500b6610800c8047000445288a70452139401688ba801b00340218981061a15a42ae802302320a5c4838c5b03c6263a006c0230222008c2b4855d02320a5c3e38043061a01bc03c8195001a24cc4be805312b62f2c0de81a112da252427281f501a618645f34053860a038430887c70b460a04111879106c22f9c0f981db177625b2006c079032a008c021806f0ad2157408c82970f8e0c342d3836106be00345e581bd03420864073806d00a624ac49782ff04fe07d43894053834215a42ae8119052e1f1c18680b501fe014a036c5a3126225ac13f806c80a709fc061400d804615a42ae8119052e1f1c021830d06c201e40ca806f0b42168c3f7828b00a600340428087011203f45e180c281fb031c47040c38b4601fc1818baf0f22076c06188e48113008c2d485a701fe08341cc408792620c043d04085823223dc47f807f18b101e6011804300de0214011406f8ad2157408c8297061a000445588a9113a022417f827f00f21b945e5819f114900360ca80e101fa0a2c1b0836306be039c09e8931125a24ac14385ef181617dc32685db0b7201bc03a8c6b010e003209ec28b023202d407f813c816b06c405a8177060608045d74177919a251c4b581fd004e234209ec13d00fe0c0c5d781f31776030c47181f511c904f606188e681cf046447b88ff11f201fc1818baf03e607d45dd88fc8113065407080fd000222ac4548111044a0c4460388a100f20c0c5dd81f301cd01e608c800111522274450830300f2030c44d40798002229c45485a701fe226410d81f90e75010e01180e10002010c03c82a7038222ac088808880f3008c0888023000201e40218023023215a42ae82970f8e062c0bc808980862f2c00088b1114e022427288ba805706a44bb400d80560032044cbcb0b4212c42718c730111010e0118111008501ae2d085a303e1010e01180e10f8e000402186111156263c4ad8933027a06540e381cd1292265c140813f033a07645dd8385048a01cc035819b01a61e2c24e8176833b256c2e3896d176213942fb80d30c9a138c2ed89910c56146209ec00100f3021445540438046010c03c8048810b011c03cc0310b52168c446406d86021e440ed871280d7168428f405386be014c13f87ba80cf00cc5aa405391f623dc180827d0f3d010e3e381190002229445888a1113a08bc143802d11760ea427288a7177630e410481f311462264039802706be2342016c0010b42168c27188b30c420e7403785d70cea17cc0168183027a050c0f888a6805b168463940238002169c0168bcb0046246c490889f122e1fd4258891f074a010c48c805300ce06f4186891304320bfc0fa873a80cf246448d85690aba0c3408982ff11ea0a5c13f818b0dca05140d5891280a7246448d8bcb122e08ac000889f122201fc1818053032a06f44748bae80a7246c488891906060c44000889f17a624645e589170b4e244c10c81f50dba166c0d684a9124d010e0118921005a2f2c3fa84b1123e0c6c1d2891b122e08ac000889f09c6248c02980431221014e2d0808100a5008e01180670346263a033c023024e00b45e585570ad2169c03c8067057a01ac0ce81c5037a0c3410c827300da02141ac85570aba16642d182ff0fbe0ac43b2406d8b462604036894c810b0af4042843f0b462544036c2ff03ea1c62035c067057a01e4011802d179615a42ae85a303ba044c14b806b036e08b403681e1120d08b62d1890f05fe09fc3c8406b8ad215742d18297032212a408b80e300d626040f0cc5b05f901ae2d1843f00d6261460f86e283bb01e4186419d804600045b04067805a2f2c03c81a10002169c453896b12e6019c0ca81bd04320bfc5db88cb040201d43af80e786c22eba033c02d004615a42ae806700022f2c02588a680f300b4011804301cd01ae13f80e2808707042b4855d0086019e008863b0315010e0e0804a804700b45e580010b4e168402180231156263c4be896d00ce034c272806b009600c4019802f17ea086410088df0d4501ae0698bcb12da25f400088ab0b4e16840e281bd0a8a265c4a482190a5207d43aa406792fa24cc03f8bcb034216842588619131a0c6c029c06f0bae19d43138c4d0a49008e0218311005a2f2c0008023116201ac49c4023805a010c1888053004601e4033417b828a05c2033c311179606844b5897b125e0ea403f830300ce00bc0258195038a06f44bc852902f5019e49785a9021606744654023805a))) (q (ReplayFast.packedGroup 6 0x5da15ec6eb0fd1057e15e815e8feb098417881dc8fe3163438943dd84f20f723f7c32d091916f62de83dc8fdb0b3c08d813c8fd3120460044e78902139a3f0c585097d1f7e2c584be8f930aac3b14755803602ac3aa47c7899621522abc6470aad1f16156882a8f87090c10f47b587a2006a3d0c58708191e7e13c865a8c732cd431c85d6896b161425a479982ee167c2c384328f2f0f4c2b843d9878e111c31c83d88f2b0d3c25f45c38b86124a3c8c247061910662118419108513ae24084ea800b01f4002431b82d60c6a04ac08d01290906041824081f30b5c07c46378aea18da2fcc4c50bf11e2e26185d88ecb16841b8811b0019156625285588ebf010419e4755863e06a2395c4a1000518c609c86308e27098414a45c78b56171a383c4d50c3d1bae2608176831f05140c745f38be607820bfc25b03b905f60dd8ba28007000c0bf413f827e06640be46e9866617da170c2e105c61c3a371c44903811b762c0857d111d036606c89cc825b04b442846d7859e081c5c046d3856a0ac43b546c986661bd2362c4c30996213a35fc13f045e05f235ec14702e11aee2b883030d63121c00d46af863a0d3a356c4a706a105360a681ea8d531414244836703391a960a281928ab3157c2ac85650ad6070c0a7c14f03191a8e4ef80cf15191a5e20e841f0d271084437468d80260d3a32fc4a10cbd1a2e229810e8d13113c0d44681878e0f62233c68108cd1a1e23685ac8d0711442d8467f889e0f2c0d445c58046030a1bcca3f06f2272a270c56b0abe104a25ec577169512e625e855f0971000e005800309c10d162e28bc1068919f62c381768cf703444f146798196273233ac9e3018e2742339c0db01ae033c5444671957e033c522466d8b1205da333c0ad02f1199604d85d68b5f0734026417f8b5e05fa331c13f0cbf08c40bf4635816202ac22881aa800b0ed400286348cb30c7c1b440b9829e062a045c08b0171195e1e88653865a15c2328c09100220974055464d8aee2d6a279c4f3065a0daa325c1350c61139e10d827509cd19062d185ac8c7715ec2ca46378796163c2b8449189021242318c44d08ed18be2d5810b021200dc032462d8b1e1032177c25f0142078a14dc29b05dd18ae0b382168c4f09fc56b462588b202da311c47f0aa518863108a7906ea29d2310c37706f22aea30fc58502ed186e55a828115cd02de05b8aa101b627ca30cca7b05022a0a30bc4d5032510be21785ba8c270ccc248461186be2cd2307c449085616c2303c4810925170621283c707b50f161e2841d07b514be10d8273092103d610d85c10a5d03c630380f1152203d454046078c0e2b2a29dc53b0d0918362de83d88c0f2a3c07b8a7c81e303c40798a5e8c0706ec0bd4601828a06ec0c6403b807601920a9c15302aa15c22ffc57102aa0b3a2fec22f17e117ee103814703d106ce00b852b0a2e02b20cfc19f145e0694572419f836a067c0d98a228bf3132c42645f7890212522f9c1a10a0a0da22f7cb7516ee14140f045ed93ee13944f645e98082006a295c4850b1a15c2120c52b0481179620183548427084c03245e3861e04142d645dd85e2098409e45db85be1caa23cc47508f2112c1e045d988fe124a2ebc3c508320f6a2eac5630335174e22485ac816711240d540af8166003c05745cf8c8e193c5c745cb8a0616b22e4c32506a1171e0d585611711170e1648662868305645b9433b8676004c1a045bd84f208a22ddc587171116e612d81e28b6f096c0cd45b58b1e0a5a275c21b04ea13aa2d8c3cb038116962bb85ac8b3b18f4309459982720c3a2abc64f08c514ee31e83da8a6f0924189429d853a08aa294c16707e1147e05381e28a33091c1894311848e0c4228acc0f0bc9140612d813c89ff029c0bc44fd84860c3227dc48109d5111e1e3844689f30db41b8831f16b9138e2e5862489c30d1c264c5b7008912c6241819c88c3113408744418a1a0e6221ec16f02e209740cd43f780ee00a41bd8056860b00fc1824051891601421fac44f17390c9e19483270ae10fce225839082eb084c0ba43f184b22dca1f7c3ed0b590ee628281b6875314e4126438b8a7e16b21c2c44f0b590e0613082ce82e708440db856d0296066c0b9437d815a02cc0488b7286c70c5c1a2436186060cfa1aec00f00910afe2e182be86b7140c0db4359889e07021a4c31d08060d3a1a1c01906790cd60a48170864715cc2d6431b813e058c00d430587d60cfa0bac38d00c9025600a8095033605d2181c323064215c210ac039042a0e3c032429b84ee08a2149c2930ac60a6a0c0c18117ca0d1a141c22f05050c062298b7c85fb11445bd42ef87660df2175c6c50d490ba616d8b32859719e433942c98cf2195a161c6750c1d0af633a85ec8577187c30642a78c3e180214ec61f0bd10a2e3298650850b194c32542798ca6190213bc6530c5d09d6336866484e719b432c42518d1a197a116c61b0c6d08ae34585a484531a242d2421b8d0e1692104c451171505462c38150840315cc5b141e38aee09da0f0c5a109f507762d182ca838315d41f841b78b4213fa0d8c57507ed06b62ba83f2835715d41f741a98aea0fd20d1c5a109f906862d08500833b168427c419b8aee09d20bcc57704f105de2b98598828715cc2ce413d8b460b22011c357004503fe2bb8b6e81fb) (q (ReplayFast.packedGroup 6 0x56404b8101014e03ec320831300ce04bc05b850f0a7a1e62097c87f0c4a1f2a05bc5a3116204bc22c84450c9218f42eb80b70f7904be43588810b8218fc139878b1186181a04dc4531161010e42b87430136010c0978209045608e441b835f04ee07fc41f422b8136010c0978209104e1dc446081ff09f6204a104c267041208e45cc864504561d5c308875084572e64322822b054e09e43c6889310fe0574222829f01c21f2c1308829059e1c240ec8237040509e61af8b35108908e616c88cc841308e413342058dd6226a0ffc58708a210b445d814306621304248412f8086026c102812f0b0e09e4104825b03fe082416d8857107e0d7c13b427990ca2094474412f84b608e4097827908b2107c5c8846505b6193c3ab86470c2109e643f875106be0b6c13b88d310d508e642f874708b208e2137c1bf02ed08e616d83d8840b026c12d88d304f1010e04d8043059a081411c87470eae1c441af88c105360cc419982bb0e9908e642b82db043609cc11c815d0bee0cc441b86e9057609ba11cc77d06be0a6c13b833105761dfa102c2390e8e1d5c3a882050e2108e611c82db04562e64153864505d20c1c3c6887f02ba111459f829f01c207641c087ca860f0b6c5cc864506be2cd4156878285d31df442f815d088a0ba414f80e103b20e043dd42cd84ce202c39d88270ee20d7c460829b113e0cc440982bb88a222ea133c80b1036209c3b88205879211644608b488087026c10280430412096c183874703ff1d5c133874c8087026c02187470eae07fc3a8404384b6149c16d88e30085081612d8205041209e640588271026099e2128274840b202c40d882703ff0ecc1e4835f08b2107c22141f784f2237a04dc4530b4622c404d885a81eb120429681f703fe170c27440eb86ae08e416d822b054e081402782e9043609cc2fb84e506620ec407a409b8e860f941ea880505b616fc11586850cd20aec31e826701d60b3413785c101361dea166c58708a615cc1e5842d117616c405283370d762364261885084df0ab43bf426788a60b3404b82670b8209ba133c58708a615cc1e588bb014a099c2ff426f859a025c3bf869302ba094c13743e5900a1d0c183c2db0b7e08ac30e82a7060d0f66097841f17210f561ea80e10a020f641f288c1055a185a280c7510e76107c22284590b9d0f662d184531162238430b8043843616fc5cc80430c3a191431a8307825e08e4183850107b118d6222888087b30f64174461790362d1c22245c7839e185c0eb43d588a60f5412d82cd012e098412985c707cb1e0c20f83e4859b0b3408445c7918208ac15d826f02ba1c5c14f873a87cb233c4668b930ee10b3608a82cc87ab114c0ee88ad0b4622c41ea8115021615cc00a88cb00222e041f280ff0c6a0e3c45143e588a6077445682cf02aa168c45883d5114e045408585730bfe16141278015018205340088b8108ba165c2d68b7303a20e3c02383e5055a1b921f2c51d119e1e343b0876c87ab114c46588ad003200541ea83e107ca22b400c845307860dc42e3839089d31204274476d963a2b7c2478b308ec31d8428987888bff168c2ff88ac89232dac2484267866e099a1d8c3b107251d763b682a50eb91a4e34988ac8d0313ac342460d90021eb414f877689f718343b584fb0ff118363b78425114a22cc30644fb86be227c39643d982b203fa13ac35f06661a041ec863f01c209d427d82ce91d7168c45682cf002a00641ea81528f3f0ccc340879f092d19be00880150cdd02c6084810b006e02c2420c7830ec6233c1fe4557883e20e2231c41d10810a2e145846288cf1094233450185ca076428040f584720b6c07a44438aae110a46fc8df0b8123a640582b30e05239e1e8857091c7038447148e584b6238e5c080fe91c3201416d874291bf025c0cd466f8162219a145c28b0cdd23761e4845907f9236e08a862e91b308e4096852c8d27004400a86928f8b1f14430486981361702433c06502191f161e38b388d2f1094423440f8226103a349c0b11195106e36987c50ef1106620d841908521a5c434441b8d26106c42346938d26219a20dc41b1081235e1e1839a8f0303a43fa47618f0218943b048d584b6234e053819a919f11643c148cd8ee20b6c38848cb83ba045408448c988422102133c26704d2006a372c2a1055e1b92462c3710731230e43e84c10c3d230616c82df0e7522ee1e5842d035522e61a784ba916f048c166420189aa080235dc5a30036099c35d47138b1a1c4a45ac2f1061d182e1e5860a90a7132c42948b385b20b7c39b48b18a120c8a3d0c50b0c81182e21687a08aa3182c2a8826e915f16342438570831315ac2b0818888cf0b6c23348ad83d60b3a0c4c189097d22ae30582c904de22ac24a475580261d52455c331012e06a2454c89b0e99229e2b985a304c216242b848a5866620c2451c5a31695228615a87708c1b0f1c30647f185e2061c3f8489b85be226a44fc2df04ed08a616d8228913b05743a1489b82ba1fa244cc5870ae122361fd8a6a89f7076427d43dd87ba196a437c2610bba0bc42c4814d052921b6214886c90ab09241864467825e119a426c58d05311c4e2ee82f10e2520a62c488248e27053438944eb85921bac249437f8ac605da13bc33304521a14275827705920dfc0fe86e88ca70cac329482589ae) (ReplayFast.packedGroup 6 0x49c224847b07d603de10680f701e6192212bc2570581192606d86490232273a327c0d50c93049c33986788c8f09f455346458a0e0a7a321c11302110d761ae80c082df05bc0bd863f84b200f40cd4639976e073a31ac50b0431189604680c0876f0e741db437f86fe2dca30ecb9b0a9a300230bc0a7172d18460ac83f0882315bc2b18410888b15dc222460d8b42141419145ff830e0a4a185c2f50615020e04183a1175d10a6020842889d31e943d386390f510e961d2882082ab07b40f4815503390e162848384872b0c240ea427f84fe09f455542418a16091c2a24227844e0902103c50309d106ce00c81b282e7081c0b94393872a16ac1c945f784fa1afa2f3c2d10b79173e122816703ad170e0b38b728b83097c0cd45b182ce03fa2c1c3c701320f6c2f380f88aff109c436457383e208722abc0bd06a2104a183c2cb060d154e09c85368a57045400645018ada157c14b44618272118227dc58d09750f161e2882a89f3163c47342678dba099a275c2d9021d111612c852a8407076c1014087810e111403644e98a360782240c58b0f2d119608e812303b9111e155879c888b2eec36f81f90109051e0a381ee88871a8c06b80c713e11036085810f081a023c08d803f001a10a618f801a883b0b5416987108837091c0f88218881b00643b243fd96d200321f2c1a907b315bc0cd43d58532047c14a43c58fee0b9c3e743b18b1a0b2c2b84381863a0b321a0c42911910c1e2c7879685d307a40db42d9813e006a166c25d04be006a165c26304ca006a163c427085220ea15ec69710790aee2c783d304ca15c2151c56f052906d62128556833f067c0dc81b5034e285214fc44d064509e604880930ae1099e2bd887c847320fc20e884482ff109c0bf40e1907a107442140b1808609e409c88b50162099c07040b184f202c402182390862217211cc043089a04e411c429b882604842064279808609e409a8043089a08e611c8474850b11342d6427984ce010c0588431083509de2b18b8884eb0c741a9426983aa00b40e8426791aa02c207dc4cf09961bf2058c0fb04c2096c07080b081f7099c13480fb016109a65b980e91701099e10280b084ab07d45b94205856a20120ffc3d10cae0cba0aec15d0eb103ae1998834816303ac42e8043085e010c13480b103fe098412d860c83ff010c13481ff016304e405882c7061d07fe130825b04a60954133820503fe1cb2102c5630409099e133870c83ff0b641e384810d0a1cfc0ff871484cf0f1c24087730eb61dac2c182db0aa50956130825b0eba0ab43fd42518a1e16b2075c0eb10ba10bc02140eb81d603a4021844d170222b45b9866e81d703ac42e423981d222da0fbc509077613e45b240eb90ae010c22685a3116203aa058c0430272113447280b081d703ac2c2885b0e8602dc42840eb8ae603a447540b78986144c075404383ee010c05b826104b61f2211bc58b0ae208ae24286b0845322bc00d40b7816e2122104c041067a07ee00c8170816f07dc0fd8781016e1d8c155804283f7010c05b88a083ef0ac402140b791a602da0fac16302d6006a05bc04303ea02dc07dc78101c31dec15187b2816f03840fa80430f0202dc15587ca816f02dc07f81590c0e07dc32d40b78f0215dc21184cb099e09d405b8b731702066c07d853705561f3205bc703016e1c2a070c1f5008621d4070877f11520a8c26287bd0e2621ca070c8750f021ef4214857f03f60d0407041fb8996133c43b870516e62e040cd80fb0a6d07d602186d302fe2384342863d11bd05fe15a8812825f14241cd410186660f7437440f587a214aa021c04310b903ae07585bf17321fa433482510a5a07d427440eb81ea19a432a86610c0e07ec27440e18b2a2d0430340b78a12228a021c0b70086221a05bc043016e03ac05b804304121d0412d858701c22dcc0ac82bc81d71d04075877502ba161c15e40eb85be1dd2070c2db0ff902de2408043016e21bc07080eb016e010c2b9825b11ca066c053810101f61904189850f0a7a167c20b886104ea21c2075c043016e21bc075848101c31d4c3c280e105be1a12075c5a308a622c4021825b16e6066c0ac8097014e21ec4448871078a18fc13986070f16130430f8884816f010c05b881f055a1e12070c7c110f608ac3c240b78086096c07580e108a202dc0978229050a096c471823681c3096c46980eb04b6010c070812f8e8a04bc3a440e18086096c07580b70b4608a41428323046e038446d817e846f1f1443840b7816e2032075c25b11a6010c3a9804308a6168c458881f11ca0384229825b04520a144448b7302b203ac2238870825f1d3c20e8274816f205420e8275100d016e02d868a8087010c05b8209025e21bc3bd823705421f2a11bc4810b0e1a1444e84ea816f02dc097804310de08dc22885bf0472190c43f88dd0f9508e624085bf0d0a190c11c83c908b20ff43d942398ea21efc0ae825509d61584455423790de1a1431e82390d0a18f42408869046d08e643f866510e908de43587bd04570f240ffc2550b060b2a05bc12f008621bc05b8783079216fc3218840825f010c0ff886f025e1dec104c5870ae6096c4728b73033605dc07d8101062619040e4853d049907fe05b804310de1dec097c2df05421c5a05bc45d008621bc2b9825b11ca2dcc0cd80e10232))))) (q (q (q (ReplayFast.packedGroup 6 0x11d62c28b8888c70f0423943ad911e225c289889483030eb42508180888b215408a85368887148c0ce44218842109c41c41b5836a118c41d440f889e06aa130c40f08e9022e13082f101161fd20a7c14f053103e607282d702520b9c07c851504ad100e13b8b7287f710c42cf43d78276193a1dbc50511450ebe265885c875714d42d643a7874e1a74168869a874f0b6c16a86b6874b28dc1bb8a348743188455c435d85660aa43ce434b803e009c0148a0a802b004400a80ac868f00fc1b043458d921bda19cc37107250bfe5668a7f03fa2b3a176c2e710090116022839f06890b1e085803702110a7626483a4850f024c3da42838a0e0c8a114c259088a08a213ec2d7053908f601b80628477140c283824e845f15542ae8b5a845b00640f442238a160b1a106c015001e05c20e8c44f116107362848b3a838b16842e5418386721a2209fc63f07e1041e12c83f1172e0c3414a803d0c05035e0838a8b01ae27ba083c0c7019e277206ec4591101036606c8aa1019e280a06cc0db019627ca066c5610ade0a5a064c1c30619022e2c48c24810308ec1db407f85b616fa033cb7302f2024401b810700c6113c05640478886034406f80d8806b17e43628858806705bc0be400989ea07c2003c4ad096615c2001c06714ce001c1ce8a65074229ac0018a630012100c534400980ce299c00383a114d604845298117019a295a003c20d14ae001c52f811f0479001e0338a670066002401a89bf0006298c0038a53008e101c1a3404781ba29a2003c1c514b6019c5338033045e000c5318287000e14441fc8195008d00d60e28a5b019200d2026c22d076900d60338a67006600240e283d714b500ce03e8081091d002624c8009137e000c531818306a1002624c800314c6071452d803306a20c745308025034a0022019c1c50192296a001c1c514b600cc529811f14be08bc0338a670226295c0408035137e0e7c00184a1009a29ba001c1a5000501360338a670066294c0898a570102071452d811f14be08bc0908a6b0b5e149c24c8522806b071452d806714ce00cc529811314ae02041cf811f14be08bc5f88c1517d60134024827b006a0d7453083f906c501360e28a5b005a013452c81950d7d00ce176806714ce0e7c0e28a5b0066044408b8115137e29545358a5f00fa0fec141406785fe26fc09f8a5d00ce01fc045413f838a0bfc4df807f005a0d2c11a81d080ff0bfc4df803314ae071452d88bf117a073452e822300fe04fa0e6c1cd0a820934112c3c3167a0f0209fc2ff137e2d4c52c803314ae071452d80cb14a6047c090813f14be29ac60a85fd07560894531413f838a296c08f8a5f04fa04fa112c3af074e29bc53283250d59032611780c914bd054e0a981f08193045408f80c914ad07160e28a57041b00cc0898224838b0d2c06d89bf037a0714045c20d0115123e52b8033137d0d2e02682ff137d08961128a52808f1a3402340dd8226037452b42ff81b6295c089862e85db032c52b408b891e29b2019c20d006629b4016848e8067022c53181150066297a045c08b14b607141a58013008d060e00980488117013408a8a5f039a297413e81130116294a019c03314b6060c026408b8116089606789be81170bfc11280490026022c30a82ec8117177c04583f9069d022e0458a550196044452b43478d1a01220c1cb5314b206542fb85f50bc209f40888113068e17a452a4007850e2fc45f08c15000e060a064c0c914a517a60458a528b5f0e8435c434b89560d4211ec0cb14a5065e18185e8806700cc53784a9038a08f2019c5af14ba01241068a61068e00cc52c819714b607140264197832e0d2c25086291766198a1a3c11314a6045c446404580fa0112005c4a1075a2fac60a83470016197a317c0cf14a50d2e2508317075a0d2a163c5090c5d0af616382bc8c372dcc5cb8457807a02b2202c50b048a1a2a1ffc40507fe15c21dbc3b71402033c54f43b781be19ea165c2cb0b690d961ba83b709ca18cc22b8364876f0dd41db427f84fe186a339c2db05ba1a7a327c6730c9e19d204cc3c701320f6a14ec29d01f11abe0c381d48a971a1c2a546a3893e28f22eac5d502ed123e52c848f14c117b62f689e68d2f284c2728a248d27142c191468b82ce086233cc4bf01fa0672337c4bf09b9199609c84748cc3064c0e7452f88fe14ba04ec83d0ef2027436741e78a0e120c0f041e583ca079c0b8465b889e1832201c40301f90afe16b82be84070b54101434380220d0a183c307003519662d5810a8c930ff418f800c8c1f00fc0d542078906081a2f5c45103510fce1dd83f286bf146c25842a38ac20a8a1a4c3ad0e55076e0ed835f0fc50b060c381d081e7135c2cf404f841a013c1f580f30477032c06d80dd13e104c62ba85d281e7049c027844907d611ec098844907d611ec2ba80f282632d3408f800c80d7054c0f4404f81aa1124106806b009e049c23b847b05f6117c06d89dd069227641cf8073026217ac11683b506e60ddc32c89da809f0834035804f08c2036c160860f13c21abc36689d907f6273408c89cf169a08ea160c4690242277c06689cc847710fc4ed40f783f2088411d40f3862616b41c480f280d70b0403583890b4e11240938575062603ce1c583c080d7112410680f3024e03dc1f584750aea047403585ac8583) (q (ReplayFast.packedGroup 6 0xb6c38e450b8e5e0b543e9424582ce08662858245043116762bb82848433086410f8b370c71060e2b78182898f16742634033848e00ca30ac5a10c29184e1dd862e881b114430943858b521032162c2c507090d961ce8364845315dc114461b84b2186a019c1c900651cc601f837c8b8318942e080c08e13163412c81870c570bd414a402f86c602a42d88243005e1c243a6899d0c551a0e05386828e3f1c7c39882d50fa91c7e16d82d10e3d175e40e88110bae2062392c7250e6e0b543ed472585b60b443924513806e00c428981ce8e9b090c1b1816709fe02a438480630a251d1e2c5856d0e8e0b323a4c1f100bd00be0b3802f133a1c260b38049039d1bf62b685630a4212fa35dc529094118ae0b386fd0c550f3e35d84a083c715bc1e783cd03ea078a243c4870e111d1e1a684be8e8b16340c383d4817b09642c68187053215dc05e80f503e91d0635b81f502f11b6e1a687188307097435b818305991a462b783cf0d1f0f3412a42e38d1e1a4417186da8e7f090c0eb473b8236042a39ac10f0e47083c03246e3818218941e786e28ab71894040412585f204ec09244138ab6104a262c4c505b60b4439146a1884e203a16ec2dd0d420b6c36142dd85ba0b8c39a473984921a960eb86a503a91cb6091830e8e570b543eb47278e2e05ac0b182d88e43092c187871b8246105238cc56f05351c5e5b9817901460b32355c54902fa12e216cc2cd05b2066a155c2ab056a1aaa09ec25b01fe04f408d8b80827b096c07f8b7f02791c4e5b9819b08af083422b467384ba19ca388c01300c11c362c9844684c3116c130470b859a1c2635b819a8e071c0c16882db0e4d1c0e39c82d50fb91a3e16b82d50d1d1bf65db81d68df7068c25046eb84f202b2087c039007a043a374c31d11711b961d086f48dc30bd436945578b1e155a364c5190d8304543c844c58e6a0b543ec42c184b2186c15dcb830575068e16084c503460ad43ff43a7874e1b2416b82e30e31133e00c801302e10ebe08c829283470bd41d7830d04920b042ce415582aa068a160c2c1075e163436082f50dba133c36fc25907e205bc14a46dd85ea1e42369c133061d133e26782b10dc11b3e2ba851707611b3616d87208367004c0d946b781521ada364c2dd074d1b0616082b50d811b162d5846d0a85183e30781c08d83133c37846bf8ad6102c27d42c1875e0b0436986bb830e163435d42c189820924160802d0d5d1aee12c83d4875f164c1d746b98c36005405e83768d6f028400d46b1817a07d234fc18502c6074a34ec1f507e108de1e882368d37096c5b9816b170216dc04780ac8d1b145c314468b826e14da130c3cb089210ac13046898a1212f2319c85d09430aac3d9448f8942123a1d7c3af10b50bb6225864c85cf0b9c3ce82e705da1f42173c7e705ce1eca2edc3e9033510762ed841d0ecd095e12b86330f3919ee0208516856f0aac15b86e68beb1bfc15487b0874b06a42fa83cf079a05b40b2801a87430e840678379874a0de41ba837b13910436619810c8ceb292c0678ac28bb70b4c2ed4257855a095a0aec15d0ef1197602481d28c6b18d43e882db0e35190e08c86428c97046c08a865d0c960e3432c4673802a078a2cec4cf098a1bea2a3c1c90a8d03ae42c883501d6167442346658ce61b04171872c8cc710cc5ca465f8aee071232ec3c10c95191e28683228b3b0ecc58c4257854a1d6a072c0e50132167412b42038406181a02fc50d00be0872308c6110fd1080e101865c8c8b059c12181790de6075a31fc105062518d616a82d10e5903ae075883c8c670a843b544b786661fea20fc41f096d18be2848b5c8c530cdc20742d981460b62223c629088e200a314c2b5054a1ec21d2c3a5138d189e0678aa68c4327d406d8aa28aab15543238aa88463033c0658a0480e308c403846158a0a112c2d245f58bea078a28fc0a70a3e15bc2f54613814e147c2b781c08c0714242d245fd861202022fcc1050a3117de2b786e28beb15bc0d441b1814e06c22f4c0a707b217aa2f0c50b0b4911ce22484728bbf10e404045d18a460782263c6ff098e213a270c041087913361d68b1689772b8c0d28a2a882715b42b185690ade02e425d406b80d606da0d8c45103610ed642987c711210a9e17a830e84070a9c10140fb81f6216426686fe837b06f45e943778b1e104c27085670ade0c1a02bc39d06ee0ed42e8805689f3145c0d4430789f20c1a14bc259052d172e2d58476874318841d08a7706f62af21d1c39f07460e7459044e388f6045c23943f7819e031c4eb436382ce05e21a4c36309c60fda112c541044a0ea2038c071069116be22c88448aab0a043134535851a064a125c11f02260c3c125441f87f20d0420f884687bb0ccc1ee8612896f0d044214425802e2da21cbc5630ada12da062c397018a0e42095c12b084a160a28ac351082901ce03980568a27070c4ce8216870b158c2ad85690ade054a07bc575070901d603a80f6845f112c11742838b420a0a1b1c39f06c5021e5e3808687e714241f945118b421912265c2470c69099e2c98266847b040c11e435f8a060d7a20dc50b08350ba628182e8812b16143ca400f801e0252070c42101c1132613188ae896700f45c6418184620602250c1230b3112662268b84891f1134332415f82be1732130c2610165) (ReplayFast.packedGroup 6 0x42d884db02f20df401b8013080610cc30a8b730ada15bc2cb827507e216842bb8313044e089429fc369069f0e8441b420d841a0796000825b0b6e00f4056808f03ca0b3a14bc34f06a9083614b820d05ff038421b80fb05fd12be291805103c10836000859f02ee187c2b1855f033600f42578433015a11bc141820c895f0c4c38e85fb0a0e174214bc4af16f200042fd84df09b6161413a8b89061210cc2cb846f052e0a0c0be83a909b6120c3f080fd034112be26f857716ae09d4000871d0b2e16842bb816d09b6120c375864e800312bc00080e58de605e2000c4af0ce60fc400080e50492075c26986608a270dfc31940e5895e0394272c37f0585039625780e508060b0a072c0e5026e10ca01fc03f067d039625783f1000209d4189830f16e603fc0bc85b10a7a14e42a086510ad2158c2b6837d0b4a004c01b80e508061e5426e40e585ca105c219844b06de0e843f186cb0f46039441644cb89961e441628b72895f00b427284af0a26167c07080e3000215dc29f8855049205ac0ea8633172e186c357828f17061baa29fc4e5095e144c2cf871304b218ca289c001086e05dc30f866d0ac61ce438944af895e1b0400044e589ca2de425744e5895e000412482470a7a09d425d8457008d0ce619c8454872f0e5c5c444bb886e10cc2378713097315a419144af895e09d432744af800214dc13885190e2512761dd853f0d0e0db42e2434f81fa0d3c25785c5064d10fe24e86a2866b00f419a42038e2a080c3c94231846218821d1c4030c650e6e0bb83978ac61c4a000c00110ad0e361d087b683f707ec19f438387360db2000c577000200b45b981790ad20dae2b1856d00621baa176c017002602b2000c2ed0002164c07084370df60bfe13a867485db00042c984d9079e137a161c3f10c650ae629083968003000442e428d852618ca13ac5c104b21cca117c5210971069e319800384b21634315400180021be4001861f0cda05dc2b18b73031e069c0dcc19f0e01069e2cf81770aba158c5b98799033600f4056808f0c3e147436b81a708de1694108820c834f05dc2b18b730bf6187c0cd803d015a005c3cc866d031e1be438e822f06d21c04039c1b90ec2069c03941b98372069425d8af909ca2bba001c0010006136a11cc471062508ce5068a1109ca2822001c0030a4205e41be801307e22dcc12e856d0002062c04a422781720252037c1af034a2b6c56a84e515b101362d788488007000c2c28b890866013400180010a4216145c4843300de0c3c23782270b4a084412642278b0a15942b4800d0e6603f414b817d0fc101be2c284c1061200ac126806f02da16145c48433082e05640568017012a1594176812d907e1e7c41b406f823e193a015c3090aee2e8c252828d172e186c13c8079019601ba001c4db000300040bb856303361bcc383807505f6000432281770ac62dcc0b5819b00c2058c336851d032a1e6434d85c1015a051c00b808f067e002c0dd800301b6033c5528a97155e2ab4184802b156d000e03a859f0a3a000c4fb84710196281a03ac12d10b501ce34b8a1a800705dc2b18b73028e147419c83710742000c3b0401d944a08cc50b400b83260752001c833098620ba000c001039605e4018837c80031c1c28e81950aee000c1aa85130d36007406d80cf00021cbc2e08751080619cc21986870e8619840f784710a1e0e340e1800a803b0bec00185130d361c1c28e81950aee09ac3a88b7308060fc40bc86730ad2097c21984690d0e17041be866103de11c42878383071a00740e1837301da01ca001c7070a3a065400185130d361cbc06d80cf0b821d4420181790ce610cc3a1837d0cc207bc009803703860d4c09b800b85fe2a74552807114e1000e383851d032a0bec0018403039206fc1aa8239044e293450f8a3900161812001c7070a3a065417d826b0b2e000c21985130d3601d41f881790ce617043a187650cc207bc009801d006e070c09b830f0ed60ce408d82750572048c1b5837b00e50ae650781fd145109d651381fd141501d60e4804d826e0c4a001c7070a3a065417d833b04ea1d9c19f8373002e0c7c21985130c3602b422f869b00c217040bc822d03921d8c1d1800300ea01dc026860880e701cc16182b90bda032c14089fa80e7173406c876b087e032c03989e503fa279a21fc9f9087e27fa3b5c9c10196270a3b2c5130aee0184056837d04be024c5c181c90ae2031e043830c80eb000c3b280c713ce01d44f44767807e01040bc476593a601d44ea40039382031c0014763948e28fc2728a288ec3290451584e514a1089e5218a2d044e29323aec50f00c20e4a3adc02d009202a40bc475787d618e619b8638881f113c348840f03820cdc05081838306095237cc6f917a605e23a9c4db0ea307243a7cbcd061919460be818b16e619440bc40dd81ba22223a6c1150e391cde2b6832e890f15b424284868a63130c3d5428b851614c2399cb73033600f45af44ad895a0a62072c2d701c90c1601f8305002e02b2398c02f09bd1cbe2c4872b85ea041a2f2c5e5065d16c639881788a27090c1b185b102ce144c1be471d849a0c4a1eec4c308fe0f721f9c37107e51b3622583bb09c515f62bd857d102d108e38f84230e3a0b4436647118e220e4a38ec72b0e6518e60c1819a8c5f10ec14d42db85a2))) (q (ReplayFast.packedGroup 6 0x15e22483eb033615a43ab818e800b00040088005016615845c48633005302cc2b0844907ca09c405483d5028a145a002c001000a00442188632800b082c000801108920f9400e81d1046610c4224845f0aee08fc00280fd0726143c32085a5028e014c04480d300da021406183b5005201dc0ed8056800b065422f8083000600d428e807516522c9458f8a8714a20dec1cf80290009020e0ca82fb037605340c38313006a147403a846b16522a1c57e8b01166208840fc8082847f117c26780fb02de014c00185a506a61474287837300ea2ca45928b1f150e2be4528839f005206940024233802211c4153420b8002004421881e1835e18ca0e8c5f117f106be26f84d9037e000a037c3eb07450046008806f07e20e8c000817916e615a421c83e906fe0c8c29e874e80df00040088b7304ba05e4054801d0e1615a403783ed066e063e28785a480df00441f883a300220fc42e0843900de1c1c22e81e080fb06bc0d2862680df00445b9800102f202a400e85770ad20fa42d683c300de03f43ae406f802210e41bf84db16e609741f8856d0a42089a008c06f088a01bc00080110872107c07180f7003a08240c78001002210e400e839b00fa0f9a0d3c439083e09ec1aa818188ba01345918a49165a2bcc0d28180831f01bc00080110872107c07180f7003a133c3af801109ba00740008439073601f6054817b034d00460378b870022135c4148738802301bc5c38527003a0004008859f17122e542b0855d0ac617040c784cf03a2066c1a980a9067a01a435e81ab16ce0dbc1df804d04161b92008c06f170e00740008577002205dc336855d0ac6063c0e8819b01520fac1f48069099e1af41df807d0a4a152203ecb8702ee15740e88527075601f20dcc231051a0bfa039c0e700e61b92073c3a1106101f61a98b6706de013403e8700802301bc5c3801d099e0d4c037801d0372000401785970aee117402680e70022133c07381d106de2e1c29381710e5e02a401c818f0b6e0f940a38701041701f429c82fd062501f603e8a2106f228ec4318a4e80fb06945758ae915e22bb457b8ae1062e01f41b24011802205241f0843c837315043a7406f80de06e4105803509b20f62105c1b900de1d4c2cf41b980de10e40dc874f039205dc33685c116ce078628e8075009a293c0678ac6837310e403784db0cda1ecc154870080df06e41e7806f08ea21720dcc06f08ea03ec26f83d880df007421c870700de062e3a6830c80df007421c8707049900be02083eb08790076000802f03720fc4265801d09b6144a00ec001037205e40548b7304ba132c1f8802f003a112403784310e62062c15c401d800206e40bc80a909962dcc01781e10b561434037801d06260c3411e82c5042d01be2b783f1080606ac26f823e803b06e45b9825d07e20004017818b0996007407e86fc803b06e4265800102f20fac0f0820b015214340318b7304ba0fc4017818b077a17040f984570a421b940378199035e28744e2801d14360de41ce834b00ee2342037c555071a01bc119445783720fc42e08309087f013422e80d883c32dcc12e80ff0ae62dcc12e8179015215a426583f1005e062c03180670572191c26f41b98d92000421f81e1005e15dc26d83fb098e014c2e982110cd606e221fc1e1000200bc36484db07ce10e41cb866d0422063c0dc4413883e14741f7c075165d0e5e21c8ba1072d0f9e2cf84c707b3107c026845d16550e5e21c8177064608be2b185da83c300040f080fd072e1b240b681650e16005c18f8517016610c4017873101f6014c1148ba3045d0e5e0f0800102ca05b4385831f0e9e091c2f8821106da113c46b423f8702104a0f0c74f02ca00040178577048e08440f0861f01f6014c2e9823f072e2e5c0cd818b0ac615b43748412872f08442bb83ee847f000430f80fb00a617c41b583bd072e08fa1cdc3d903590e5e0008577172e09640d986b686d7113c1cc41e18422091c000802f09be16145c481e107d60f9c25c819a83c317c40008247005e137c2c28b8908620f0c1c9816503c208fe2e0834e83c316145c48b9700060f842ac823f065e1ada000c577000216840f0839716e60dac0bc4397805a07860f0874e84eb0cec19f831f0a0a005c24481b703d202b42db41e183c20004124824304ea0a061f8867316e603fc0bc856d06fa004c14087070c6509d61cb82750c650e5e0f081c90f3204dc0f0870702d607240bb8563033602b400b80010abe058c1218249061e0bcc14042ff887e286424d8a24851b08c406d80cf153a127c54c428183d2148c2f9427583c207240dd82750cda0a4c21b85fc841b19b4383800a83cb158408f8489065e0d5c5b3804d09d22b041408af283c31be40f084e505fe2de417f81e103ca0834360827500020c242fd839b040e180414642ff8626083412381e104ea0e6c21b808083c307845bc81e105fe19cc000820d0a06091c25d80ff080607a424541e185fe19cc10680010a0614641898b7301fe14e40f481e085ff0bfc5bc84570b6e0bfc10680010a06091c2fd84bb072e122a22bc2ff041a2de4123845685ff083417f80008917081c26e42ff8a061464189853908ae16dc0cd85fb03c315b40f0422586b6122c0b8420d844a083417f422589be08361068403086604dc112422783161f82112c20d06fe) (q (ReplayFast.packedGroup 6 0x59c0df848f014e06d404b85c101d60ef428781e501fa0d3a001c0010006043c0a3848f083e038c161804100c6001419f8017064218cc1148035029b292c06d867502262b4a0a3c0a70c71043e001800101d700a419d8343014e103433d81c0812b147403a8a4d019e2b12042c1ed02ad020e52580db15a501e625080788007000424780630002020c0d880e101c612f428280050586000c3198709006a104a001c0630002020c0d880e101c612f428284530c9a001407d8633082605bc00140838002001404183c10931020e00081b101c2001403180790942068c1ec4079877a03aa031c00509be01e426c400b90b220d41d98846800b002c000800500c61d9c5c3808308660cec19f8bff0b32026c00c831f0b8a0bd40c940838052029c04284ff0eae066c26b82090ad21a4a031c001086e10e43ab80a708a204e4084855300c6082408d831080c711440538461068615dc0e285b9083600ea002c00b000200145c4855d0ac6026c0cd80a706750016005800100c6020c053840d000a0702041c00b01c20cec071860280c7002c000802988a2114c19d400b805215dc00581c50002018c5c385e9086604e42a98bff0b320bd40c8849d024611da031c001086e10e4053851f0bd604e423083a50ace043c07b8064805300a4000859f0bd21b240318633010604cc29b40838b3e03840b78003098e292c57a81a50e01018e014859f058500a600580010bd2123c0da80e30b4a14f4008c1330625002e0008451089a10cc0058b970b82011a005c001089a16a42d58577020a178c22e804d023e0362002c567079a010407b833c800300043ad80010aee0014008800b038a14dc12482fc8017018c16180110002002c0b1806f00521d3a037c767063e1c2a014c0630c6600440dd800b0ece00140008b970006020c05085fb00a2148c0d0400b80c60b0c0148011000a00040b5816300de025400581d5172e028412c85a10aee1a440288571051e0c3204ac011005201bc03186af0c6501be0318633000a01bc000801102c605ac38583670782018c0dd80790a460c5400b808305ea17ec14984af034e044c09085ca80f31c24319406f802206ec2f8816302d600a40378063000a000403c86910e161224197835509120cbc1e080950b5606ac21c81370e5a11da04ac577096206dc14b825b03d1020e3fa82f1075d01e6282836a80df059c39f406380520044000837f07f605dc33681630b8208340be8b67009a1ecc06c830904fd00a601482c303c200a62608011000a000432d802907e22dcc20185c104ba105c21885c7046a070c026885b08ba036408a845d009a020c13f828b0f5100a63a88011800a1684000857700220fc45b981790ade158c2b680290a060714098801d07d2100c03184dd07cd018e281851b0cf100a600883f1000a144c26f800102f202a45b9825d0ada158c2b780ff07e21684201801d07d60fa4141832309b61c2c01480fd094e07a40d040298ada15bc19784ed0fc1004600285a1000215dc0088503038a00a41f183ed0b6e066c2b1856d04be097421486c900d500a60088001000a168428181310aee0714014802f087201bc1cd851b040e02a412086bc805f05dc117859e8053004400080050b42140c098802f08720e6c054802909ba1af410340298aee00a40e2402f8aee000400285a1002203dc0e28029099e00bc1cd80a90d7a0da4112402f8a06168407b8577038a165c1ef83e90b6e066c2b6836900d500a612382fd0a3100460028001005200440318085005e01e2031c0010052004404280050b4215dc28385d3072e018a042c1770b3e158c1f5819a802300443198029000a000400885c107f605dc2cf865b077a158c0cd80a907d20a0c26780690a7d00a626f80110052001426d8ba30906133c04a871d022a0ea41864029800200442e080050b4215dc28385d309be136c32d832308ea2e8c1f4845d077a013442d86710052020e026845d106e09fc039c3b30f5100a608a864e802300140008b970022137c01483eb00e601e607d82090c2a0f62039c00107d616842bb85070ba6018e07d83d880530004002801109be096409f80fb00c605bc35e80030bba0f542bc806f0052105c039819f05c62e6c37f407384960a4c184823080df10e41f3406384b204fc5cb80050b4200042bb850702ca174c1cb83e7090606cc3674011972e2e541f482830e5d001600283f102f200040378010809f14cc337401d8aee02e2008c001002200145b9856f016610c4161400580220014345801d000a00440278041041201840fb404f8022013c0008063016615845c4863280c70044000804f0862015e15b85f4809f0014008801d172e074402781f70d160822027c011003a000402780b30ac21caa027c00500221a2c00080110862001400e8b9703a2184c09f84490aee05bc26786bd00061374263836f009e015c189819f02261b9202bc0530756092c039404f893a08e2002c01d0106000400880050082015c224808502c6103c38580630a1e0c7c2d2806d001a013c043830900f1021602b857717462d5c1fd84a10dfe09340cf40838002001400e801100ae2e5422481af01061c2401a80530b4a143c1c4847b022e11ca041c001003a00440028057172a06bc224820902de03ec00180530a3a16941c4847b022601d456480cf14a1) (ReplayFast.packedGroup 6 0x12a401585b28047017400e80230dba018c17a855d0dbd008e00e803d0045019e2d485a70b4200343248382807b017400e856903362dcc01e852900c2031c2b285a1037617140e48b7500a613ec01a40638ad2066c5b9803d02ce0184124808710a9017600e856903362dcc01e80010e9e05f42e2863302a21094056402389be039200fc00d0186021c0be8022803b00042bb80790b0e05440bb801d07e22e5c09f825902e9007603c801f003a180c02e82470602146202ec0010b0e2094301815100c6017403383010625019e000858702ee054441287130ade2e1c2a080fd031e2dd438840638002161c0a888250e26096c2b6856f170e14242bb806b0b9203f43a7405d8ece07ec2d8401d80f200040a8801d0b0e05dc00f84db00c601743a885b080c7191c0b3850d00ce1f0a02ec00100f2161c0bb801d09b6007c000858702ee017407f81c905e60c3202ec0010b0e05dc0a883c300c60454291830d0392045c089817916e619cc5d4805c80c7161c0bb815106260c3c0e48523023e05e45b986731752048c02ec56f0ada07a41c985ef0829007600080790b0e05dc0a8801f0aee01f400e819b16e60d1c00a816d000a017c031848506e2067c08b8312803b007c03c807d0a1a1c1c129825b003a05b402e821d03b203dc17287e7057e1b4207bc0010b76105c0a8830f024e03dc1548148825704ac3d241498f361ad42c187bc81ef1c1437785830d31007600085870e0e15bc00e856d00fa05442bb86eb059a1d1c29081790e0e0d9c0b9874e80fb1c1c126818a80f301f4364863307e201f40b285290002163c12c813f172e15dc03c828701ee1ccc0a740f78b1e06440b740798c660fc403e8529003e00042c78259172e15dc1e5844f01420f0c03c407d800218cc12c813f172e0fc400f857702ae01f407b843b16be001a03ec07d0c6600042bb81490582000412c8577027e0fc40b18307036712242b580510876155a0a4c07d0c660fc40b1800104b204fc5cb801f089e18dc05080510fde123419b814880fb18cc000858f003e01f407b81b104b21c4a0d8c2590a6e134c0c380bc80fb18cc12c813f07e200042bb807d02f605c426f884d0d7e13220d3c1d70956073a07ec24701f9067e2f883c3072505261e183910a1a14143ae407982920cd40cb8571096614341968390803f00042bb807907e22e5c09f82590b1e007c0a8866d02eb1bac3998299037e1294335401f800201e42c782590aee007c1938351000201e41f88b97027e007c0ba858f032309642bb86eb0e6612b20bac2590b1e15dc19383cb014212ca00fc079027e2e5c000816f00f2007c00081750b1e09642bb83cb017e053a0bac00100f204fc5cb816f04b2121c31b401f80f205d403e803509b204fc5cb800102de05d41de8079172e0fc4294831904b2000431b80a10a46065409f800107f21a74028831500ea2a1c5928b29003e294205ec395052901f61f880bd000101e60ba80010c66161c0bb819f00fa064426d80010b76161c0bb8151077a15dc03c834d094e0cec12d81a7022a0c342f885fb049a079c10883390645069e38e816d059906460ba8633033e06c403ec0010b76101c2c3817702a205e41be801306a21c1c255800101fe05440bc80970b76105c0d383bd00fa064415480738f5e01cc3d141a7868a1bdc376869505ae16f20cfc63302ea069c0d9874f000205440db8211033d06de000858702ee136c5d1858702ee0544389856d075212fa0d9c1a70c6606c600085870ea205da0d3c6330002161c0bb8175034e136c5b9856d02a219cc113874f02a206bc2908455050506be2c383a902ed069e0a8817906fa004c5b9856d0ce603fc38385c7048607a429185f30a1e067e22a832283330a241be4191941e066450e417582ea00042c38825170e05443a782470e2615bc12f818f0026133c333418f848e0d4407e417580021d3c12482470c660fc45cb815784b2055c389416f84b215dc21d86b882af163c2bb83cb066905162c5822b097d043e3b3838081fb092c39081170829007e00f804481f7009402240078b1e0a640a28377050e0c9c003835081d716845ba85a90aba159c2348bb5082a046408540e581f6014a071c683057a038a04ac44d0716116c318407989460ffa031c58b015a0a1c375808d0946105202fc5a109060012020c33b00f1001624082370035000e01680e480030004001802d02f10006001800101460122001c0010006025422980eb086604e42cc8041000200140018063012a03ac21980a300be16645ff80fd041e09340e481770aba0a7c084c1230c9503f60008003012a03ac219845301fa166202fc59917fe04e4229860d0e2e03fc5b9801903e215bc2b4856d00be0a7c08d810b049a05d41c783870e0e179423b40eb8eae17a204ac001012a03ac5ff844d027205e439a846081d700040518063012a16645ff844d027203ac391873a81fb04e439d40eb8b322ffc09c8b730ad20a7c109811b0cb1025600080030866114405385e909fe066c2b485a5042a0432031c003000210e409c844d0b3210dc053804182360422001c0010006123c5c485630336029c0da8b950b82100c23a859f000a136c0e48313020a010430680948083000c5c4855d0b3e100c002847509b607241898563033600040828577061a16b40818b950636)))) (q (q (ReplayFast.packedGroup 6 0x1e4a018c1670432134c2e7402d803a170c2b7825d06c602a438585630006000412f856d0a0e04ec016803101820202018c29b064a0d34221402d803a0d8c28385a107d21692011c4330876161c412401d806205ac0118063033600743998163000204ec2bb805f005901a62c3829a80bf02b4049801702b21684219843b0b0e017c37580bd08fa0e9c340406384b60b341168062804700740358023005f135c3cc402380d6007401880010276008c017802d805a0202017c2770e65008e018800100d605ac034801d02c605642d085770866161c011802f059a006c0cd805f07a609e423e80bd074e086c1398073054a1fe425b849480e71e743d480730e2902f62328514805f00040b58017015a0f5c0e58798804710cc09d81190e66101c12d827100460b9c07886d0803b000c2d0801d0a0600bc018816302d61c2c00b80010276031c05e402f8646135c01740d38b420fd2063c15100d70004223401d8062058c0b5870b0a2e01ac00e40c3802e02f606085de803b00040018017018204ec3278017018212242d0813b0aee09c42b885df0b0a117406c8081003a165c118406b800200c40b1816b00d502e608c811f03b901ae09d806b016a000c32740b58336145c09080b50702101c0d640b58c16111a04ac0f105561acc15286c680d71c2c24485170b4215dc13885710b0e111a018c001027605e45b980ff0ade158c12e806b06fa00c404a88250876156c412862f033207a4103409580d60a02039c07308ce1e92048c2a510090226127866080d72dcc0bc809101fe097435b80ed0ada158c2b785a1000215dc044850300d60d9c04a862508ba049204ac57716e615bc2b6856301fe1684281806b16ee05e438c83e9038902260bc8b7304ba1adc044875b02f2000409d8625087d02260bc80a916e609740008089069a054403e408996e6158c38c8083885a111a03ec4d90326197203cc3c70a7501b61b6832e80c715b401c82cc803b007406e404f83d2174201ec03d0019008e2b1856f004500f62d0851d175a07240e3805280730d9c1dc40338912068200ec01d0986007e22c887c803b130c4424011911611644414007842e087c28381528003000c00e801100020bd42cc40018002004400e8617172e0fc4003802b0cda007c0e48039048e00cc2678b690b8900e600883f10002007430b8007005619b45cb801f027e07242d484db007207cc0b2820f007a13ac08a83fc807b01b41a6803d070a0c7c295403d816a0fe404483490786034a01cc5a1099e05ec1b885c4803f031c0818312800f00740088b97003e001c2fc85e0800f007c0088b970002163c12c813f07e215dc00385bb104a05ec19a84010531001e00880010b1e007c083813f04b2007430b857706c22e5c1f882bd087600e4003817b066a0a6435f84c701062bd45258b1b020a06943018344800f0044000858f04b204fc5cb83f10aee14dc0d88163017a14d40034039800200442c7801f003a2e5c12c813f07e215dc01c817102f60cd426e814b0532102c02781890b4a14e431f4039898200740088617057a007c1f88159172e14dc08286030259007e008813f04b2000400e86170aee0fc401c81650a522e5c04f8063060e03d424484db0cda007a01cc0110002163c395401f8a3a0af421d8039006a0fba008c01d0002004409c848f17fe007c2b48b7308b605f431880eb0b89007e00e8001002216645ff8577050a025408440118002007400885690336029c015867d16e6007c2e18063174600f426d82470a32040c063403d8aca0d3426887de803f000400e80110ad2066c053802b01462dcc2d4855d0b4e16842b3803d104a07ec26780790206007c462836c80f32e1c4128001031e0c4a01ec001003a00442b4819b014e00ac33e8b7302660c4c0e4871c805710ec0714011803a004401581330a3100ae00e80010c66004433e8063007a0f4426d834d0266161c01540638e2e05940b682d8807b0074000872702ce170c121864500320f4427f8563007901762db8043020a197a02bc3d10cae15c41c984890a1d00e62bb84df09b208dc39340118072004400e403d8b8e073c31784ab09b100e60008063007a00e400e805d00020564260853d097a18cc2dd8417025900e601e817d003a00042bb80390336027c051807902e2052c02b85bb0cfa0ffc26d83a9028901e600081c900c719f43194039807a05f400085630ada0974138807902e20f0c270803900fa018c1c986330b76101c1d080b880c7158c031803d02fa158c2b6825b00f201f426785fb0d5a17ba05cc6f505521e8a03ec06309be136c1d487e080f3158c0e4806382ee18ca02ec01d08a2029c2f48767028e1c8c086403d846a007400084ff01fe05e45b98717014615bc2b1856d04ba07a401e824900ba043c19286d3023e0d6c099812302361044111843b097a05dc1df806509821d0c37280e702b60aa4101405d849203f201ec01d16e6158c2b78179014600042bb863302ee00f405c84db035e1d1a01ec01d16e6158c07f87170c6605dc260825d03d215b411a8707007a0c9429181a10e8601d442d852d0cd216fc16a87e6807b00745b98563000215bc099802b861e008e08f871a803b007409b82a7003a00042178632803b000400e855d0ad2066c5b9805d004605440bb80150e6616d414c81bf031a) (q (ReplayFast.packedGroup 6 0x1b45878b0515f620fc452837503b61cf2048c4d500d500b6001802c80db0b9c036408f804a0db2036c2f90c6a01d441f84e7114a2c12034c00105cd009600c800909120094019c19d0066141c0f44025804a01ac003831f0bd201a420b81430b0e06d2034c02500121224035804f000e0c7c00180458bd20064000802d02ce18d404480970ba90096035831f06560c5403680250396100a012c3bd000e17a400082f9032a0b9c0128069036900965868a31160e2c0c012804507f211740268b1080db01ac0048489009e0c7c00385e90002105c001806d06c6025c42d8089107e023c3f182d10ff1023e1ee83330ffe179c3f2408980f220fa036c577091201ac2cb808f0012013c003831f0bd20cac009800108660224138804b0b56219c321806c81130064044404f89aa12d2025c4890032013a004c0070e4e001c004803b00320ca4048804b00d620942c2852480970d7c12282e880770c94393400980020be4003800900760034344804a8073122411680388097001c00484530aee012c290403b8012001c01d8095013615744124095800e000400487270e1a0c7c2f483c50076142417c843b057a264c25e403b800e1c9c1b38520803b03cc41285630336029c011400980d6001c004801d0676029c2ea401d8bd21e62004c009000e00742e18167012a13fc19d401d800e00743b3833b005200ec0538c3310cd007603584d5098200040048007012a2dcc0ac8635003902562b7856d065e1c9a036c11d0829002603680070e4e006400484050123148c041c70700d501b60038727063e17a4000806d0866020a03ec71f0e4a040416d850a80db15dc27980070e4e01f4000806d088d023e047865280db0c7c036808f8b420db203ec07d0002020e22380f30402148a03ec0070e4e0c7c2f484330ac6001c393831f0bd20cac00c84f306da13b431780230e0e013a00fc01f110901b62c381fe80cf136401a84cc80bf1fa442b4057809a01d458a40478a3a01d43a18add15f607f4542402d8326074a00ec6850592176442840158a8e150a007c00f0181001e001801d000e096c07f85b702c605ac035801501e600b4056808f03ba119408a8478805b2e242b085b708921adc31483c109c5005600e806b000e096c2db80b901fe05ac2e185a30aee10c405682ed007e023c5c082cf1752005426b81cd038a1b1423684f5069d0056003825b000216dc07f816b003a01ac21880ad011e170c5d482cf17021c1c176803f0172168c2bb824f0d4a165c13c84f109ee1a1c5ae834e800f0004003801502ce017a00ac007002a066c2b18b89000200540bc819b02d60b342b48007003a15dc01681cd008e05e418c82f90232044c38683c5012900b6023825f00020304127808309b21a9200ac02d0002001c17c806b01e6024417380cb05f20372003c02d000200742bb80150b86059c1b1856f0ad2158c1be85b1002600dc02b847108de044c00385ad0c9a08ec1b8834e80af015c1b14015805a000417c801d00da11c4237801502f2066c0b1816b0ac6018408984470e0e2094291806704ea01f2033c19b0ac62094383857700020be4033804b00fb0b9c03a83f7156d019e17c82e7106e0fdc06b8a7306f62ac200ac06d005a01ac182801500020074383819308e20be45ec806708de15dc03e81cd00960e4c12787ef039e1a940b585970dd501f6000801d0e0e15dc237847105f22f6403385ad022601f40e2883706da0e8203ec001022600540c982f917b2019c2bb824f0a1e073c352816b0b2e1bac277834e80db007402b819b04be01ac21780c10c9d015e00e806b085e189400080bc80971684025402d800200b40b3805700bf100c2234057805a0d8c04b85c30ad2000400e8449085610c41f5862500be11c432685a5047a141c386836d0742015c36a405f800210c41b1842b00bd00b600e802d00da17dc0cd406d805a0074224800105f215dc05080a9018606ac036833d063e01f40068113022e036c06f832301e6143a06fc70d05f20f1406580dd9566033c51840db838a118a068c42f088d032e06880df13d501f600e802d00fa1b8c04040c7878211ea061c56f0d1d01f6130801c80db0cdc0c1405f8e1a0be431283c500e500c61aa806c805b0074218806a803b007401685c304b6017a016c01d0b86059c2b18003006209741b18001027602a435b802d1712097403e80c30107158c36d402d803a170c12d80030002097c035842d0182020a00ec01d005a1a6c016805e816b093c0d3808881230054000873304e2093c0eb84d5011100b600e813d005a058c0b5870b0006005c000808301820544223402d800200b45b98563104a111a02bc7eb0f7203e4404402d803a04f4001802d02c605ac38580170a2e000409d80570122066c0d68563063a193c14d80c08123058c0b5851700020be409d82710102005c000857701820f0c1278ba900ce08dc35284d90b0e0c9c0344057800200b40b1816b01061c2c00b82f90aee030421680b508120f0c5d488c704e20fa403380570b5900b6000813b02f22dcc177856f0ac609743a0802d00060204312829b069a0222016c00302f20004016808385f204ec048402d8106189200ec01d0b86096c0018031005a017a05ec2f901230b9c039c07301b6032c4f540739536033c4fe405f80021b4404887a90256) (ReplayFast.packedGroup 6 0x68c016816302d6145c05983310a5e1244425402f868200a601080250c2e00041d381a3005100960098021000200b40ac8b97012e00bc01280010042004c0168159172e025c01781a3000200ca017c1a300fa1872009c02104b200ec00982f7075e0772009c02d0026008430b803b007a007c28185a1034600041d38b97012e04c41a0802e8027164c010802d007600f407080310b6e025c133815903460004009403d82d6058c2d082590aee163c183829909121ac2018c5930042068c07080010c6a00c201dc02d02d6058c00f85030b4200840d18259000215dc0df81bd0076185c28b81310e1604ec2448571052208c201dc577005a05ac01082590b42058c01d8307037e06ec00f859300a22e5c2bb82590b420c1c2448503004e152c0d9403b805a06f40df80210346164c0708437029900c61338b9a803f008412c8745004209641f88163007e006401080310076007c1f8861700020e9c5cb81630142163c0d182590aee0104037803d032d01060ac83cb082e068c12c81ab0b5218dc23e8c00807f0084018803b172e028405482590b42014431b403b805a056400080210062185c33281a300760cc45b6403b806200b40b581630a2e007c20b85930166107a019cc0108fe0ad43504031800205fc00f40278126155a012c4270e3d007e01082590e8a008400f86170346096400080270b4603fc2db815902c605ac050801900a218dc1338024805f2e6c2bd86d90fe6208c094827c805300a45cd402d87e2008200fc02104b21d140108259003e2dcc0b18159172e028c04b809f000215dc01380b10b46068c028830704ce004e2ca86770caa124c2ec854f03be0f6c0094027804209645b9815903460004013854d0af6131460040278b2a2e6c33b8655004d00a615a857c804f1c0c3c584c4803f008412c801f030e1ccc426401f800200840d1801f01fe0564012857b05ba1a145cd863d0af621cc04c86d8803f008400083a7034616fc33b863b0d0a18f415a801e804b165433b865517360bac3c582dc80430004386401f901e0264361401d8a0a034a00cc1eb0fd9004e3a5807f101d003e1f58006801302ec062400785da00fa002c1e30351000e2bb8007000a113400981c500061e8409e4003800e00142bb80130012000c0e6855d0ad220940cd80a7086e1b32001c001000a001c22685770026071400c81670012003c041844709ae0fec412856303360b9c19d855f0ac203cc17c8003003e0dbc00e401f867600c200cc01316e6158c412806a8027004c12d85c3027a001c009808304b600042e18577076e000c00c824f0d49006600280070026096c00180b9026a020420b88d501fe0564260812c8027001c3938005003210bc00980010106000c173801701820be428e808e8033020c009851d00021c3417c83c500cd004e003872700020be400380130336029c002806b16e6168414f8505067610bc041835505ce000c2bb809f018200642cf84170089006624485050676072c00c832f0ac22e2400ec073020611c41a740198a0a168422686530b2e04d40634013800e1c9c0098005089a00640038005000205e427f801d0806105c28880970c6a022200ec08304ba1364016401984e2059c086806300c90026002800101a1001600385770012168c12d80ff0e4e170c0b180430172122400c86a9000a140c0ce83250ca611940108193003a164426b854500ba071c0dc801f01b1008619284d3077e1aaa002c00904b6170c07f81630002001401281930041009600e80070012096c46a8025040210642e180430e4e00643548040804b0074004800711aa10ca010c24f04d100762bb800904b6168c00387270b86010c2448001003a111a002c009000e096c2e180430e4e0064354848901720c5407f816b02c623542d18577032a072c0df806b000a007421981b500ca0d5422e8181009a18645918af3165a01c4524401d87a2226200cc00700121c9c12d85c30086122407f816b02c623542d1857700d600bc2918005840200142194009800e1c9c00080070012007422340098012009400c808300d21aa403a800105f22c5c42d84c30a620a943ff40198012009435480070066020c0a3806900020be403a8019086606d45894019802615dc00082f9063e003435484d90b0e0d841fc831d003200a4116819515f62c2c58480270392072c1388aff14662a4c010807b0539009e18f800d06e603bc135819515ba050425e838f07122a145878077004e01540fe815e806700040348033001200943548007003200a404184c1045a18d401d815900bd00ee00082f9000e00a40238bb7016900ce0048083004a1aa4034831500020be40ca83c300660fe4001807514662c2458280fb161d00ce004800105f2117402b402982ce1d22012c083004a0c7401480070bd2000400c8009006601a401d8167005900ee0f7806c806700941948007007600640048032805300040038025063a17a4004803b012200a426c804f02ce000c20182e705f210cc203808f80ea28cc0678ab6809f001c004802500760c742f480910002026c014c329003200ca012c007004a000417c808f001a013c2bb8028809f023c01280190012001c00085e9017a170c0f78095090a013c035402980520cec053836304a102f62b78736813700640f7809585ce01b617c83bd00ea))) (q (ReplayFast.packedGroup 5 0x61c2278439001e00bc28b801b004e00c2004c0090055004e17a80bf0bfd00363708032800b22543c78883111e00d4303826d0009002e3ac8895112e02dc4474007803a001c019801700320bd442a800905ea13f429182f50006002c2d5830f022603341498501030a2d0c2f980130341002e291815500960da2004c2f50bfe02fc00440078066005c17a80068013117400883bd0016107c21c8b26800f15d422881c5001204cc00380210486003429186a9003e02fc165401f826600842ba8451038a001c1218039001b061c3f882a3003d0026228803d0aea071434282c9000600d426c80290486002402481d702b2003404b8022807b17fc08c8133000e042c163824300c900ee06482928073136401a8439083e11740088b2a8067000c3bd82ad100900c61ac833d0359009e132808d004d00be307856f07a900162c08004805b00b438782d50ed100b616f82d30e5100ae28e83bd006a13641d6800b1651008e10d82730bb2008c3c34029909e086c139815d0bb1005e00b8204803f00e400f4027830e213200fc5a1003d002602c8008801b05640b08169001a125a012c263030a0f52011c6850aa23002010c0a500b5005e0008016803f120c1d840198fea044445a401785621dea00ac2f509f9004e00b8754801f0f34314400d866213e2004c451014a0432003c133061500161e486228007000c002858904b20f541378006800b001442e400787e2000a002c6bb079e004c0108259000a03fc0b18018800b00840d1801f001a00140038617089e163c28482590aee2e5c05480a100121bcc030800f066e0e641f8865700a615040df80870529003e00d81f5030a009434f4009972e0284054844f0c2e1a7419b8061025d001e000801f0042068c009800d000a001c00484230c2215fa003c50904b20eec0038b730b3a166c00a4007889614240038b97001e0bb41f940098042001400f800d0a12068c12c859300122dcc01184bd0056072c4db4009800a007c00685090026008401180070aee16a41604007972e0bb40038027118a00dc0564005803e003401080290c2e113c01683bb09c60014054800f00c2184a002c44f0042185c00f83bb0a12004c0048004805b003401080290026164c21c8259172e00b40c283d50abe058c042402d81521a3435b40298842007c0068593086e1b34009802100022e5c04b825916e605640d182670b2a19dc0ef86550c0e0ad42eb40258a82073a006c02104b200042bb80250c2e0e9c014858f079600b420b8b9701420fc412a8041063a0c7c181862d02460032016c1a3173615ec42840298052008401284170002004c30b802f074e) (q (ReplayFast.packedGroup 3 0x1a002c0050e020abc3bd4009800a1c02003c2b3100900160198015000a001c001801705c200b43fa800901d21a9a004c01705be1d62003c0050006022c20e40058066001409b82a6800b005c42e80330cda001417a830d017e070c1494005800a00cc33184350832005c22e8011000e2b4443c80d500f1001e0998663086a106400180af013a11740088a94800b00cc17a8005006619b4187811300750016019800505ea2152002c0070066005c006800f000a000c0078009089e136401a8575075a14744de82bb112a1244273833106ae19fc05580370882002a002c003002e1a141648004801f0024009858d004a) (ReplayFast.packedGroup 1 0x1000a0a843d94001800600043bd4003800a095c002800700060d743734007854a0014001835d0de1001600280090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23928 : (runProg 6 (evenMask 217) (s23928,get4 s23928 0) p23928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u45 := (R (R (R (R (R Z5686 u36 36) u63 63) u100 100) u109 109) u127 127)
  have u50 := (R (R (R (R (R Z5697 u36 36) u63 63) u100 100) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s23928 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5594 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6789,Z1088,Z1088⟩,Z2219,Z3534⟩,⟨⟨(R u7 Z343 7),(R (R Z5815 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1349 28),Z6937,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 (R u50 Z2512 50) 57),Z3874⟩,⟨⟨Z685,Z6200,Z685,Z685⟩,⟨(R u28 Z1612 28),Z7732,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2771,(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨(R Z942 u3 3),Z6512,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1951,(R u57 Z3032 57),Z5387⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5643,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z6815,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2252 12),Z3632⟩,⟨⟨Z476,Z5972,Z476,Z476⟩,⟨(R u28 (R u12 Z1397 12) 28),Z7199,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2632,Z4932⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6272,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1694 65),Z7822,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),Z5228⟩,⟨⟨Z976,Z6636,Z976,Z976⟩,(R u7 Z1986 7),(R u126 (R u121 Z3155 121) 126),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5673 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1207,Z6872,Z1207,Z1207⟩,(R u45 Z2313 45),Z3713⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6036,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1470 u61 61),Z7287,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2666,(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u1 Z817 1),Z6348,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1764 u100 100) u114 114),Z2923,(R (R Z5251 u36 36) u100 100)⟩,⟨⟨Z1002,Z6714,Z1002,Z1002⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3335,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5737 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z6893,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2463,Z3803⟩,⟨⟨Z599,Z6112,Z599,Z599⟩,⟨(R u62 Z1519 62),Z7575,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2731,(R (R Z5076 u36 36) u100 100)⟩,⟨⟨Z891,Z6428,Z891,Z891⟩,(R u45 Z1885 45),(R u121 Z2956 121),Z5324⟩,⟨⟨(R Z1047 u5 5),Z6745,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2166,Z3427,(R (R Z5520 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z6794,Z1105,Z1105⟩,Z2225,Z3551⟩,⟨⟨(R u1 Z392 1),(R (R Z5851 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,Z7038,Z1359,Z1359⟩,(R u121 Z2550 121),Z3878⟩,⟨⟨(R Z701 u94 94),Z6216,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z7781,Z1640,Z1640⟩,(R u126 Z2812 126),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨Z958,Z6532,Z958,Z958⟩,Z1962,(R u121 Z3048 121),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5651 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6824,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u12 Z2261 12),Z3649⟩,⟨⟨Z486,Z5988,Z486,Z486⟩,⟨(R u28 (R u12 Z1402 12) 28),Z7206,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,Z2646,Z4952⟩,⟨⟨(R u12 Z770 12),Z6292,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1701 65),Z7848,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2885,Z5233⟩,⟨⟨Z980,Z6656,Z980,Z980⟩,(R u7 Z1993 7),(R u126 Z3198 126),(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1226,Z6878,Z1226,Z1226⟩,(R u126 Z2386 126),Z3737⟩,⟨⟨(R u12 Z551 12),Z6052,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1495 u94 94),Z7292,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2675,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6368,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1790 u3 3) u36 36),(R Z2929 u128 128),Z5270⟩,⟨⟨Z1009,Z6725,Z1009,Z1009⟩,(R u57 (R u45 Z2095 45) 57),Z3372,Z5504⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5759,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1280 121),Z6897,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2485,Z3827⟩,⟨⟨(R u79 Z628 79),Z6136,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1574 u15 15),Z7609,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z902,Z6448,Z902,Z902⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),(R u121 Z2960 121),Z5338⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6753,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2175,Z3458,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,Z6805,Z1115,Z1115⟩,Z2238,Z3589⟩,⟨⟨(R u65 Z421 65),Z5869,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z7073,Z1387,Z1387⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z4907⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6236,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7791,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2825,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6584,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z1971,(R Z3069 u127 127),Z5418⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5659 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6852,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2280,Z3689⟩,⟨⟨(R Z490 u76 76),Z6008,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z7257,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2658,Z4962⟩,⟨⟨(R Z782 u15 15),Z6308,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1712,Z7852,Z1712,Z1712⟩,(R (R Z2904 u54 54) u64 64),Z5237⟩,⟨⟨Z986,Z6680,Z986,Z986⟩,Z2030,Z3319,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z267,Z267⟩,⟨(R (R Z1233 u72 72) u87 87),Z6883,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,(R u126 Z2393 126),Z3762⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6072,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u62 Z1504 62),Z7483,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2697,(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6392,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u57 Z2946 57),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R Z1018 u92 92),Z6733,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u121 Z2123 121),Z3380,(R (R Z5509 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5773 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,Z6902,Z1322,Z1322⟩,Z2498,Z3833⟩,⟨⟨Z653,Z6160,Z653,Z653⟩,⟨Z1580,Z7624,Z1580,Z1580⟩,Z2752,(R (R Z5115 u36 36) u100 100)⟩,⟨⟨(R Z913 u114 114),Z6468,(R Z913 u114 114),(R Z913 u114 114)⟩,(R (R (R Z1923 u69 69) u103 103) u109 109),(R u121 Z2964 121),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6760,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2185,Z3500,Z5577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5621,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z6811,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2243,Z3611⟩,⟨⟨(R u12 Z453 12),Z5956,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1391 u92 92),Z7189,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2613,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6252,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1666 1),Z7808,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2837,Z5222⟩,⟨⟨(R u28 Z972 28),Z6600,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1975,(R (R Z3119 u92 92) u128 128),Z5427⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5663 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,Z6865,Z1197,Z1197⟩,(R (R Z2293 u76 76) u100 100),Z3707⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6024,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u28 Z1416 28),Z7266,(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2662,(R (R Z4967 u36 36) u100 100)⟩,⟨⟨Z800,Z6328,Z800,Z800⟩,Z1756,Z2911,Z5244⟩,⟨⟨(R u28 Z990 28),Z6704,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2055 u36 36),Z3325,Z5462⟩⟩,⟨⟨⟨Z290,(R (R Z5705 u36 36) u100 100),Z290,Z290⟩,⟨(R u121 Z1265 121),Z6887,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u45 Z2402 45),Z3780⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z6092,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1513 62),Z7495,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2713 u100 100) u114 114),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z864,Z6408,Z864,Z864⟩,(R u45 Z1873 45),(R u121 Z2951 121),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z1023,Z6741,Z1023,Z1023⟩,(R (R Z2157 u46 46) u58 58),Z3386,Z5516⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5788 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6912,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2505 u128 128),Z3861⟩,⟨⟨(R Z675 u46 46),Z6180,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1601 u87 87) u127 127),Z7632,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2766,(R (R Z5129 u36 36) u100 100)⟩,⟨⟨Z917,Z6488,Z917,Z917⟩,Z1931,Z3018,(R (R Z5361 u36 36) u100 100)⟩,⟨⟨Z1079,Z6764,Z1079,Z1079⟩,Z2189,Z3519,(R (R Z5587 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5596 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u54 54),Z6790,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2220,Z3545⟩,⟨⟨(R u7 Z344 7),(R (R Z5816 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,Z6968,Z1352,Z1352⟩,(R u121 Z2544 121),Z3875⟩,⟨⟨Z689,Z6204,Z689,Z689⟩,⟨Z1614,Z7772,Z1614,Z1614⟩,(R u126 Z2800 126),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨(R Z943 u3 3),Z6516,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1953,(R u57 Z3034 57),(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5646 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z6816,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2254,Z3642⟩,⟨⟨Z483,Z5976,Z483,Z483⟩,⟨(R u28 Z1398 28),Z7200,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2642,Z4933⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6276,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1695 65),Z7827,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z5230⟩,⟨⟨Z977,Z6644,Z977,Z977⟩,(R u7 Z1987 7),(R u126 (R u121 Z3157 121) 126),(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5678 u36 36) u100 100),Z141,Z141⟩,⟨Z1219,Z6874,Z1219,Z1219⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3718⟩,⟨⟨(R u12 Z547 12),Z6040,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1471 u61 61),Z7288,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u50 Z2667 50),Z4986⟩,⟨⟨(R u1 Z823 1),Z6352,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,(R Z2925 u128 128),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨Z1003,Z6716,Z1003,Z1003⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3341,Z5499⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5746 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),Z6894,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨(R u45 Z606 45),Z6116,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u62 Z1520 62),Z7576,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2732,Z5088⟩,⟨⟨Z892,Z6432,Z892,Z892⟩,(R u45 Z1888 45),(R u121 Z2957 121),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R Z1049 u5 5),Z6749,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2167,Z3443,(R (R Z5521 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5607 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,Z6798,Z1106,Z1106⟩,Z2230,Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5852 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1360,Z7048,Z1360,Z1360⟩,(R u121 Z2551 121),Z3879⟩,⟨⟨(R Z702 u94 94),Z6224,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7786,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u126 Z2813 126),(R (R Z5191 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6572,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z1963,(R u121 Z3058 121),Z5413⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5652 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z6827,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2269,Z3651⟩,⟨⟨(R Z487 u76 76),Z5996,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z7224,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2649,Z4953⟩,⟨⟨(R u12 Z771 12),Z6296,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1703 65),Z7849,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2888,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u28 Z981 28),Z6664,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u7 Z1995 7),(R u126 Z3207 126),(R (R Z5449 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5698 u36 36) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6879,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,(R u126 Z2388 126),Z3739⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6056,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R Z1496 u94 94),Z7298,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u50 Z2677 50),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R u65 Z847 65),Z6376,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1791 u3 3),(R Z2930 u128 128),Z5272⟩,⟨⟨Z1012,Z6726,Z1012,Z1012⟩,(R u121 Z2112 121),Z3373,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5760 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,Z6898,Z1288,Z1288⟩,Z2487,Z3829⟩,⟨⟨Z631,Z6144,Z631,Z631⟩,⟨(R (R Z1577 u15 15) u63 63),Z7615,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,(R (R Z2744 u54 54) u61 61),Z5102⟩,⟨⟨Z904,Z6452,Z904,Z904⟩,(R (R Z1920 u69 69) u103 103),(R u121 Z2961 121),(R (R Z5340 u36 36) u100 100)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6755,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2177,Z3475,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5616 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z6806,Z1118,Z1118⟩,Z2239,Z3593⟩,⟨⟨(R u65 Z422 65),(R (R Z5870 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z7144,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R u50 Z2582 50) u54 54) u58 58),Z4908⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6240,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7793,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2826,Z5209⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6588,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z1972,Z3071,(R (R Z5419 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5660 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6855,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2290 u76 76) u100 100),Z3690⟩,⟨⟨(R Z492 u76 76),Z6012,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z7261,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2659,Z4964⟩,⟨⟨(R u79 Z787 79),Z6316,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u50 Z1729 50),Z2905,Z5240⟩,⟨⟨(R u28 Z987 28),Z6684,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2044,Z3320,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5702 u36 36) u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1235,Z6884,Z1235,Z1235⟩,(R u126 Z2394 126),Z3763⟩,⟨⟨(R u12 Z557 12),Z6076,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1507 62),Z7484,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2699,Z5008⟩,⟨⟨(R u65 Z854 65),Z6396,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1815 u67 67) u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R Z1020 u92 92),Z6736,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u121 Z2125 121),Z3382,Z5510⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5782 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6908,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2501 u128 128),Z3837⟩,⟨⟨Z654,Z6168,Z654,Z654⟩,⟨(R u79 Z1582 79),Z7627,(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2757,(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R Z914 u114 114),Z6472,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1924,(R u126 (R u121 Z2992 121) 126),(R (R Z5354 u36 36) u100 100)⟩,⟨⟨Z1076,Z6761,Z1076,Z1076⟩,Z2186,Z3501,(R (R Z5580 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5624 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1126 u94 94),Z6812,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2245,Z3613⟩,⟨⟨(R u12 Z456 12),Z5960,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1392 u92 92),Z7193,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2619,Z4923⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6260,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1672 1),Z7813,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2852,(R (R Z5223 u36 36) u100 100)⟩,⟨⟨Z973,Z6620,Z973,Z973⟩,Z1976,(R (R Z3120 u92 92) u128 128),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5665 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,Z6866,Z1203,Z1203⟩,(R (R Z2294 u76 76) u100 100),Z3708⟩,⟨⟨(R u79 Z531 79),Z6028,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1450,Z7267,Z1450,Z1450⟩,Z2663,Z4968⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z6332,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R Z1759 u100 100) u114 114),Z2914,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z997,Z6708,Z997,Z997⟩,Z2070,Z3326,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u121 Z1268 121),Z6888,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u79 Z2434 79),Z3782⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z6100,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u62 Z1515 62),Z7500,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2715 u100 100) u114 114),Z5059⟩,⟨⟨(R u50 Z877 50),Z6416,(R u50 Z877 50),(R u50 Z877 50)⟩,(R u45 Z1876 45),(R u121 Z2953 121),(R (R Z5315 u36 36) u100 100)⟩,⟨⟨Z1032,Z6742,Z1032,Z1032⟩,(R (R Z2159 u46 46) u58 58),Z3388,Z5517⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5801 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z6914,Z1341,Z1341⟩,(R Z2506 u128 128),Z3866⟩,⟨⟨Z679,Z6184,Z679,Z679⟩,⟨Z1606,Z7659,Z1606,Z1606⟩,Z2767,(R (R Z5133 u36 36) u100 100)⟩,⟨⟨Z926,Z6492,Z926,Z926⟩,Z1937,(R u57 Z3020 57),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨Z1081,Z6780,Z1081,Z1081⟩,Z2207,Z3521,(R (R Z5588 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u54 54),Z6791,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2223,Z3547⟩,⟨⟨Z387,(R (R Z5846 u63 63) u127 127),Z387,Z387⟩,⟨Z1353,Z7008,Z1353,Z1353⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨Z691,Z6208,Z691,Z691⟩,⟨(R u28 Z1623 28),Z7775,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u126 Z2806 126),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨Z945,Z6524,Z945,Z945⟩,Z1954,(R u121 Z3046 121),(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z6817,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u12 Z2255 12),Z3644⟩,⟨⟨Z484,Z5980,Z484,Z484⟩,⟨(R u28 (R u12 Z1400 12) 28),Z7201,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,Z2643,Z4934⟩,⟨⟨(R u79 Z754 79),Z6284,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1698 65),Z7832,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z5231⟩,⟨⟨(R u28 Z978 28),Z6648,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1990 7),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1221,Z6875,Z1221,Z1221⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3733⟩,⟨⟨(R u12 Z548 12),Z6044,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1484,Z7289,Z1484,Z1484⟩,(R u50 Z2668 50),Z4988⟩,⟨⟨(R u65 Z840 65),Z6356,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1787 u3 3) u36 36),(R Z2926 u128 128),Z5261⟩,⟨⟨Z1006,Z6718,Z1006,Z1006⟩,(R u57 Z2086 57),Z3351,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5751 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z6895,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨(R u45 Z609 45),Z6124,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1553,Z7586,Z1553,Z1553⟩,Z2735,Z5089⟩,⟨⟨Z895,Z6440,Z895,Z895⟩,(R Z1894 u5 5),(R u121 Z2958 121),Z5327⟩,⟨⟨Z1058,Z6750,Z1058,Z1058⟩,Z2171,Z3451,(R (R Z5527 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5610,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,Z6800,Z1108,Z1108⟩,Z2236,Z3570⟩,⟨⟨(R u65 Z415 65),(R (R Z5865 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z7049,Z1384,Z1384⟩,(R Z2556 u114 114),Z3881⟩,⟨⟨(R Z703 u94 94),Z6228,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7787,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u126 Z2818 126),(R (R Z5196 u36 36) u100 100)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6576,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z1966,(R u121 Z3059 121),(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5653 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6835,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2271,Z3663⟩,⟨⟨(R Z488 u76 76),Z6000,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z7226,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2655,Z4955⟩,⟨⟨Z774,Z6300,Z774,Z774⟩,⟨(R u65 Z1704 65),Z7850,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z5235 u36 36) u100 100)⟩,⟨⟨Z983,Z6668,Z983,Z983⟩,(R u7 Z1996 7),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5450 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5699 u36 36) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6880,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,(R u126 Z2390 126),Z3756⟩,⟨⟨(R u12 Z553 12),Z6060,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1497 u94 94),Z7398,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u50 Z2679 50),(R (R Z4993 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),Z6380,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1805,(R u57 Z2939 57),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z1015,Z6731,Z1015,Z1015⟩,(R u121 Z2117 121),Z3375,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5770,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1290 28),Z6899,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2491,Z3830⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6148,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1578 u15 15) u63 63),Z7620,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,Z2748,(R (R Z5103 u36 36) u100 100)⟩,⟨⟨Z907,Z6460,Z907,Z907⟩,(R (R (R Z1921 u69 69) u103 103) u109 109),(R u121 Z2962 121),Z5342⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6758,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2180,Z3491,(R (R Z5558 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z6807,Z1121,Z1121⟩,Z2241,Z3609⟩,⟨⟨(R u65 Z427 65),(R (R Z5871 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),Z7167,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R Z4909 u36 36) u100 100)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6244,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1659,Z7795,Z1659,Z1659⟩,Z2828,(R (R Z5210 u36 36) u100 100)⟩,⟨⟨Z970,Z6592,Z970,Z970⟩,Z1973,(R (R Z3092 u58 58) u64 64),Z5420⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5661 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z6857,Z1182,Z1182⟩,(R Z2291 u76 76),Z3691⟩,⟨⟨Z493,Z6016,Z493,Z493⟩,⟨(R u28 (R u12 Z1413 12) 28),Z7262,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2660,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u79 Z788 79),Z6320,(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z1734 u36 36),Z2908,Z5242⟩,⟨⟨(R u28 Z988 28),Z6688,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2052 u36 36),Z3321,Z5459⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5703 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u57 Z1239 57),Z6885,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2396 u109 109),Z3776⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6080,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1509 62),Z7489,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2701,Z5010⟩,⟨⟨(R u65 Z856 65),Z6400,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u121 Z2949 121),Z5307⟩,⟨⟨(R Z1021 u92 92),Z6737,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2131 u109 109),Z3384,Z5511⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5785 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6909,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2503 u128 128),Z3854⟩,⟨⟨Z657,Z6172,Z657,Z657⟩,⟨(R u79 Z1585 79),Z7628,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2761,(R (R Z5127 u36 36) u100 100)⟩,⟨⟨(R Z915 u114 114),Z6476,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1925,(R u126 (R u121 Z2997 121) 126),(R (R Z5356 u36 36) u100 100)⟩,⟨⟨Z1077,Z6762,Z1077,Z1077⟩,Z2187,Z3503,(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5634,Z35,Z35⟩,⟨(R Z1127 u94 94),Z6813,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u12 Z2246 12),Z3615⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨Z1393,Z7195,Z1393,Z1393⟩,Z2620,Z4924⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6264,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1689 65),Z7816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2872 u103 103) u127 127),Z5224⟩,⟨⟨Z974,Z6628,Z974,Z974⟩,(R u7 Z1981 7),(R Z3121 u92 92),(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5670 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,Z6868,Z1205,Z1205⟩,(R u45 Z2308 45),Z3710⟩,⟨⟨Z535,Z6030,Z535,Z535⟩,⟨Z1461,Z7278,Z1461,Z1461⟩,Z2664,Z4975⟩,⟨⟨Z811,Z6340,Z811,Z811⟩,(R (R Z1761 u100 100) u114 114),Z2917,(R (R Z5247 u36 36) u100 100)⟩,⟨⟨Z999,Z6712,Z999,Z999⟩,(R (R Z2077 u100 100) u103 103),Z3328,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),Z292,Z292⟩,⟨(R u121 Z1270 121),Z6890,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3783⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z6104,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u62 Z1516 62),Z7538,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2716 u100 100) u114 114),Z5060⟩,⟨⟨(R u50 Z882 50),Z6420,(R u50 Z882 50),(R u50 Z882 50)⟩,Z1877,(R u121 Z2954 121),Z5317⟩,⟨⟨(R Z1044 u5 5),Z6743,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2162 u46 46) u58 58),Z3390,Z5518⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5810 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),Z6923,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2507,Z3868⟩,⟨⟨Z680,Z6188,Z680,Z680⟩,⟨Z1609,Z7687,Z1609,Z1609⟩,Z2769,(R (R Z5135 u36 36) u100 100)⟩,⟨⟨(R Z938 u3 3),Z6500,(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3021 57),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨Z1082,Z6784,Z1082,Z1082⟩,Z2212,Z3524,(R (R Z5591 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5601,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z6792,Z1103,Z1103⟩,Z2224,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R Z5849 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z7036,Z1358,Z1358⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨Z696,Z6212,Z696,Z696⟩,⟨(R Z1630 u64 64),Z7778,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u126 Z2807 126),Z5187⟩,⟨⟨Z952,Z6528,Z952,Z952⟩,Z1960,(R u121 Z3047 121),Z5410⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5649 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z6821,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2258 12),Z3645⟩,⟨⟨Z485,Z5984,Z485,Z485⟩,⟨(R u28 Z1401 28),Z7202,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2645,Z4950⟩,⟨⟨Z758,Z6288,Z758,Z758⟩,⟨(R u65 Z1700 65),Z7843,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2878,Z5232⟩,⟨⟨(R u28 Z979 28),Z6652,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1992 7),(R u126 Z3197 126),(R (R Z5445 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z5691 u36 36) u100 100),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1223,Z6877,Z1223,Z1223⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3735⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z6048,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1485,Z7291,Z1485,Z1485⟩,(R u50 Z2670 50),Z4989⟩,⟨⟨(R u65 Z843 65),Z6360,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1788 u3 3) u36 36),(R Z2928 u128 128),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1008,Z6723,Z1008,Z1008⟩,(R u57 (R u45 Z2089 45) 57),Z3353,Z5503⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5754,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z6896,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z6128,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1554,Z7602,Z1554,Z1554⟩,(R (R Z2740 u54 54) u61 61),(R (R Z5090 u36 36) u100 100)⟩,⟨⟨Z901,Z6444,Z901,Z901⟩,Z1903,(R u121 Z2959 121),(R (R Z5328 u36 36) u100 100)⟩,⟨⟨Z1067,Z6752,Z1067,Z1067⟩,Z2173,Z3454,(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5612,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z6801,Z1114,Z1114⟩,Z2237,Z3583⟩,⟨⟨(R u65 Z418 65),(R (R Z5868 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z7059,Z1385,Z1385⟩,(R u50 Z2576 50),Z4904⟩,⟨⟨(R Z704 u94 94),Z6232,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7790,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2821 u114 114),Z5206⟩,⟨⟨(R Z967 u67 67),Z6580,(R Z967 u67 67),(R Z967 u67 67)⟩,Z1969,(R u121 Z3060 121),(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5658 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2274,Z3677⟩,⟨⟨(R Z489 u76 76),Z6004,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z7237,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2656,Z4961⟩,⟨⟨(R u12 Z777 12),Z6304,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1706,Z7851,Z1706,Z1706⟩,(R (R Z2902 u54 54) u64 64),Z5236⟩,⟨⟨(R u28 Z984 28),Z6672,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u7 Z1997 7),Z3318,(R (R Z5451 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5700 u36 36) u100 100),Z247,Z247⟩,⟨(R (R Z1232 u72 72) u87 87),Z6882,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R u126 Z2391 126),Z3759⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6068,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1498 u94 94),Z7411,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u50 Z2681 50),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R u65 Z851 65),Z6384,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u57 Z2945 57),Z5278⟩,⟨⟨(R Z1017 u92 92),Z6732,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2119 121),Z3378,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),Z5772,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R Z1313 u58 58),Z6900,(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2493,Z3831⟩,⟨⟨Z652,Z6152,Z652,Z652⟩,⟨(R (R Z1579 u15 15) u63 63),Z7621,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,Z2751,(R (R Z5114 u63 63) u127 127)⟩,⟨⟨(R Z912 u114 114),Z6464,(R Z912 u114 114),(R Z912 u114 114)⟩,(R (R Z1922 u69 69) u109 109),(R u121 Z2963 121),Z5348⟩,⟨⟨(R Z1074 u69 69),Z6759,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2183,Z3498,(R (R Z5571 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z6809,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2242,Z3610⟩,⟨⟨Z440,(R (R Z5872 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1390 u92 92),Z7187,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R u50 Z2586 50) u54 54) u58 58),Z4914⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6248,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1663 1),Z7796,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2829,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z971,Z6596,Z971,Z971⟩,Z1974,Z3105,Z5426⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z6858,Z1193,Z1193⟩,(R (R Z2292 u76 76) u100 100),Z3696⟩,⟨⟨(R u12 Z503 12),Z6020,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z7264,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2661,Z4966⟩,⟨⟨(R u79 Z794 79),Z6324,(R u79 Z794 79),(R u79 Z794 79)⟩,Z1743,Z2910,Z5243⟩,⟨⟨Z989,Z6696,Z989,Z989⟩,(R Z2053 u36 36),Z3322,Z5460⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u57 Z1248 57),Z6886,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3778⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z6084,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u62 Z1510 62),Z7492,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2710,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z859,Z6404,Z859,Z859⟩,Z1871,(R u121 Z2950 121),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R Z1022 u92 92),Z6739,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2136,Z3385,Z5514⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5787 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),Z6911,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2504 u128 128),Z3859⟩,⟨⟨Z663,Z6176,Z663,Z663⟩,⟨(R u79 Z1591 79),Z7631,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2764,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R Z916 u114 114),Z6484,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1928,(R u126 (R u121 Z2998 121) 126),(R (R Z5359 u36 36) u100 100)⟩,⟨⟨Z1078,Z6763,Z1078,Z1078⟩,Z2188,Z3505,(R (R Z5586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5637 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u94 94),Z6814,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u12 Z2249 12),Z3620⟩,⟨⟨Z472,Z5968,Z472,Z472⟩,⟨(R u28 Z1395 28),Z7198,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2623,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6268,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1692 65),Z7817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2873 u87 87) u127 127),Z5225⟩,⟨⟨(R u28 Z975 28),Z6632,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1984 7),(R (R Z3123 u92 92) u128 128),Z5432⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,Z6869,Z1206,Z1206⟩,(R u45 Z2310 45),Z3712⟩,⟨⟨(R u79 Z538 79),Z6032,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1469 u61 61),Z7284,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2665,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6344,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1762 u100 100) u114 114),Z2920,(R (R Z5249 u36 36) u100 100)⟩,⟨⟨Z1000,Z6713,Z1000,Z1000⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3331,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5724 u63 63) u127 127),Z293,Z293⟩,⟨(R u121 Z1271 121),Z6892,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2454,Z3801⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6108,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u62 Z1518 62),Z7565,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2718 u100 100) u114 114),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z885,Z6424,Z885,Z885⟩,(R u45 Z1879 45),(R u121 Z2955 121),Z5323⟩,⟨⟨(R Z1046 u5 5),Z6744,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2163,Z3425,Z5519⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5813 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1347 28),Z6933,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 (R u50 Z2509 50) 57),Z3873⟩,⟨⟨Z683,Z6192,Z683,Z683⟩,⟨(R u28 Z1611 28),Z7704,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2770,(R (R Z5136 u36 36) u100 100)⟩,⟨⟨(R Z940 u3 3),Z6508,(R Z940 u3 3),(R Z940 u3 3)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3022 57),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z1087,Z6787,Z1087,Z1087⟩,Z2217,Z3531,(R (R Z5593 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23928 ok23928)
