import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s36639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 774704904257503260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 8412634141893413404744) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143297191) (lf 8191075027137100775446) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1117009263874277460) (lf 14295916739) (lf 14295916739)) (node (lf 13503516619794991923246) (lf 8781532972581023940640) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 14362435670) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 1117021358502264872) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 5534653800828964536328) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 891813893100847152) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 1026926274868150296) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 105565330604086) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177982622) (lf 1071957875511640072) (lf 122610177982622) (lf 122610177982622)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 119860189937736) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500738601) (lf 855785094336987158) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017446539126980612) (lf 327691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1035927976698888232) (lf 16040583343) (lf 16040583343)) (node (lf 14564368595) (lf 128657222615126) (lf 14564368595) (lf 14564368595)) (node (lf 17248936113) (lf 8560054952304818077732) (lf 17248936113) (lf 17248936113))) (node (node (lf 47832447000599) (lf 15704612970) (lf 47832447000599) (lf 47832447000599)) (node (lf 11806208975238779502624) (lf 8486367059599694495788) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136354006221012) (lf 8191029983444245594120) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105565) (lf 999903583229689918) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 981896874993221656) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 8412679167994082541622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 8191327221019652587528) (lf 15369789603) (lf 15369789603)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 11745452195) (lf 7822338307344378200092) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 8486457149184428113996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 828753601236353050) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1035937872303685672) (lf 12953460881) (lf 12953460881)) (node (lf 119311441748167) (lf 9150621013826612281444) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 7305703377987562766374) (lf 2023651) (lf 2023651))) (node (node (lf 1261056276323049480) (lf 1053928081825431576) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1597507) (lf 8486421102795223040044) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 1071984267011932264) (lf 3293449) (lf 3293449))) (node (node (lf 864779649745649808) (lf 1117010363385823256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425509) (lf 7010483400919983849484) (lf 128108474425509) (lf 128108474425509)) (lf 3227975))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 981870487116922908) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 13690994764) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 8191102054232423186464) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 13422362635) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287311014) (lf 1053959967663112232) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571222) (lf 891789700288266252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 7969885243834116915238) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020239958042) (lf 954857684640038936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55530505150531) (lf 1053936877919010860) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241755165) (lf 6494019600652427411464) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 8781650087062056714310) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 819740897712603164) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 117660629778496) (lf 128107668906183) (lf 128107668906183)) (node (lf 108203214782563847118798886) (lf 1044936278015803404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473749)))) (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 9150359765465805717532) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 112163608428616) (lf 129206509461699) (lf 129206509461699)) (node (lf 8781695141208057757862) (lf 6272631657866327261206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 106507) (lf 100064618266664) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 963864884028997672) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 126458065109076) (lf 14430134419) (lf 14430134419)) (node (lf 16040943823) (lf 8191327234213792120864) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 66526426865689) (lf 6493884492663606050824) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531562716496056) (lf 7305793455477668479024) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 8486403093894271664182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 8191210127429340741640) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 864776896805077020) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 8486529204579442917448) (lf 13758980293) (lf 13758980293)) (node (lf 136904835916005) (lf 999900282413105174) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 954857684640038923) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 954868679756480552) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832836821) (lf 14630518874) (lf 14832836821) (lf 14832836821)) (node (lf 1941681) (lf 8560081973902582349860) (lf 1941681) (lf 1941681))) (node (node (lf 118209782210711) (lf 85764591550488) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691389089) (lf 7527172396562072010796) (lf 106115691389089) (lf 106115691389089)) (node (lf 1794139) (lf 7969687068957837836296) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 1044942878038360132) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 13690830872) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 1026920777310273590) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442819) (lf 8781695088973470040072) (lf 15772442819) (lf 15772442819)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486421093999130017820) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 963882476886474828) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176132714901618730) (lf 8560181047596826542106) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1302667) (lf 963875882433953856) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 954875276826345512) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 136354743648356) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 855785095410728998) (lf 991349) (lf 991349))) (node (node (lf 10671595675) (lf 105557411561496) (lf 10671595675) (lf 10671595675)) (node (lf 13356277955) (lf 7896161321232462676012) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 7231862342004387381256) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301))) (node (node (lf 105563922088080) (lf 14630469656) (lf 105563922088080) (lf 105563922088080)) (node (lf 57730333745221) (lf 9150503900445091135552) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474179749) (lf 7969732107153134878732) (lf 128108474179749) (lf 128108474179749)) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 126452897726488) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 1035913683048071196) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695945) (lf 126457528238156) (lf 1695945) (lf 1695945)) (node (lf 7315497005) (lf 8560081971703559094304) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 13691314252) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 14630469672) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 882787998591647766) (lf 1777753) (lf 1777753)) (node (lf 1117028512710705334) (lf 8560199068592405823526) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805813403) (lf 1116987273641295896) (lf 10805813403) (lf 10805813403)) (node (lf 55531042086981) (lf 9150611975841031946284) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 7231916385199915925512) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 8560289168072744091736) (lf 3522841) (lf 3522841))) (node (node (lf 10773348921001831055364) (lf 981870486713860124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906181) (lf 1035933474257371200) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608643239) (lf 8560181039900245147660) (lf 128108608643239) (lf 128108608643239)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 7527091322972686172188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 8486457146985404858440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 6494001593950499291158) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 116553870016523) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1053936877918584872) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 8781695102167609573408) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295474323) (lf 1106016) (lf 14295474323) (lf 14295474323)) (node (lf 12819292335) (lf 8633895976193365557292) (lf 12819292335) (lf 12819292335)) (node (lf 66526426767385) (lf 5903633718300100444168) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007725) (lf 8191246178216592326704) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 981894675969933336) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 918834385984782390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 8560172030501967134728) (lf 1859683) (lf 1859683)) (lf 3522857))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331913224) (lf 9150449837458353291292) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 8634112164368642523208) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 8560172038198548529174) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 1035933474257109032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 128657491050586) (lf 1761367) (lf 1761367)) (node (lf 2105521) (lf 8560172045895129923620) (lf 2105521) (lf 2105521))) (node (node (lf 963870386419851398) (lf 900805692213133336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288670369) (lf 8486403088396713525292) (lf 106115288670369) (lf 106115288670369)) (node (lf 104576584825608357357895706) (lf 6493974564656153624584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 1035944469373550616) (lf 53328528777241) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 8634103147273783115830) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 55531981545509) (lf 6493929530858903093260) (lf 55531981545509) (lf 55531981545509)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 9060024331) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 954848889352650780) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695947) (lf 8412697194487219961932) (lf 1695947) (lf 1695947)) (node (lf 129207851638955) (lf 6493992592248802672672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 13690830888) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631495) (lf 720650715424620552) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 972878685722574886) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579283) (lf 119852807553048) (lf 10671579283) (lf 10671579283)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 8560027915313891016712) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8560262135479863541828) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 136347495694360) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098123534404) (lf 954868680561950784) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1044961022799544484) (lf 8560036924712169029644) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244363))) (node (node (node (lf 79790579942186610048679940) (lf 774704906874748956) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646737) (lf 963886874932985940) (lf 1646737) (lf 1646737)) (node (lf 15906726061) (lf 909828290536620064) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187981) (lf 1117009264881107028) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 136347495694376) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603545) (lf 101166210785318) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988264583256) (lf 8560289140584953397286) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14832345243) (lf 1026920777309929496) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342723) (lf 128654404042796) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 8560081958509419560968) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 15369281699) (lf 1116978477548240924) (lf 15369281699) (lf 15369281699)) (node (lf 15638012041) (lf 8486529200181396406336) (lf 15638012041) (lf 15638012041)) (node (lf 135805324288199) (lf 7453178242589612261398) (lf 135805324288199) (lf 135805324288199)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 8412535038512355262492) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9150548940839411433544) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 8560036930209727168534) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 125353386082344) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 900819985864507432) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879364) (lf 1117010363385905238) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248936169) (lf 7969741127546529169444) (lf 17248936169) (lf 17248936169))) (node (node (lf 1745053) (lf 15436144742) (lf 1745053) (lf 1745053)) (node (lf 35738356162593) (lf 7822284272944942678060) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043081) (lf 828744803935240200) (lf 136903762043081) (lf 136903762043081)) (node (lf 892989) (lf 8560262124484747264048) (lf 892989) (lf 892989))) (node (node (lf 14966595743) (lf 1117002666804314136) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 8412670160794827784246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 8560181037701221892104) (lf 7181492323) (lf 7181492323)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 900805693824106524) (lf 11745468587) (lf 11745468587)) (node (lf 13758931085) (lf 128656283091016) (lf 13758931085) (lf 13758931085)) (node (lf 16712016073) (lf 8560262110191096102934) (lf 16712016073) (lf 16712016073))) (node (node (lf 647185) (lf 981884783385329718) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 954873077803057192) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 15435874400) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 8560262117887677497380) (lf 974931) (lf 974931))) (node (node (lf 48929945346057) (lf 981870486713761816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231119024) (lf 7822338316140471222316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 121510733373595) (lf 7969714090555602108424) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1044946176573243466) (lf 3178761) (lf 3178761))) (node (node (lf 87045020344130017658339344) (lf 981902372551442456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486466157489704943750) (lf 136351656640566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 7453178237092054122508) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195205))) (node (node (node (lf 319495) (lf 9060024344) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9150539909450900865052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 1026932871938179148) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 6494001599448057430048) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695919) (lf 109960491696200) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 1035944469373550632) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 720652914447876108) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 128649974317080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 117659287601196) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 8781560015069509140550) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 1117021358502264856) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 116561118134336) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 7969786150348663422988) (lf 61029942616135) (lf 61029942616135)) (lf 3490125))) (node (node (node (lf 79791760605869320014209030) (lf 981870489734168604) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 9150638988642703196188) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 7305793446681575456800) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 1035945571099918422) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 15301640232) (lf 12752076954) (lf 12752076954)) (node (lf 66526426882121) (lf 891820486613844036) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 1044936280029069354) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506840682637) (lf 954868679756480536) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 7822284278442500816950) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 909828288926007304) (lf 122610245099727) (lf 122610245099727)) (lf 3522845)) (node (node (lf 15369281669) (lf 7379472334386467536924) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 9150639008433912496192) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 6493974572352735019030) (lf 131407143526567) (lf 131407143526567)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8486421118188385828936) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 8560009908611962896406) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960357789828) (lf 10470088732) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 14227865684) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493627121710) (lf 7969885240535582031904) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1237139) (lf 119856096346202) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 15704342568) (lf 1564735) (lf 1564735)) (node (lf 53332287332377) (lf 5903588682303826657288) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315186392) (lf 972878686393663536) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214846487) (lf 1035933474257109016) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 7822320307239519846454) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177917086) (lf 7231979435594699227144) (lf 122610177917086) (lf 122610177917086)) (lf 3162407))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601153092) (lf 1035937872303882312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 57731139051561) (lf 882806692101259286) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293082253) (lf 819749699509993516) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 12214255656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832804051) (lf 136353804124246) (lf 14832804051) (lf 14832804051)) (node (lf 1958065) (lf 828759099465662500) (lf 1958065) (lf 1958065))) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047604256) (lf 8633941012189639344172) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1117012018962530504) (lf 8559964864919107715080) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1941725) (lf 1044939579503476798) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 112156629106712) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 117659958689846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772475619) (lf 8560262102494514708488) (lf 15772475619) (lf 15772475619)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 8043699236229295472668) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 8634031101774372962380) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261609002) (lf 909828290133966874) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1053952271081603112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 126459138850916) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 7969786164642314584102) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8633995055385167888428) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867210) (lf 6272631650169745866760) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 8560181067388035842110) (lf 3326217) (lf 3326217))) (node (node (lf 88521290514576) (lf 14362001432) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745223) (lf 109964048269376) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909316706469) (lf 7231844329804901122060) (lf 125909316706469) (lf 125909316706469)) (lf 3260743))) (node (node (node (lf 1630343) (lf 119855827861528) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 8634058096983858167836) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8634103159368411021388) (lf 16040845519) (lf 16040845519)) (node (lf 7315742765) (lf 8560036935707285307424) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 13422911560) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287310998) (lf 1117010363385823272) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076770979996205891734) (lf 972854493581082636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 8191246172719034187814) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 963864884028997656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 1116987273641721900) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 828755799051681800) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 8191327257303536304202) (lf 3408153) (lf 3408153))) (node (node (lf 55528357437477) (lf 864776894657396764) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 981890278326222912) (lf 14564270277) (lf 14564270277)) (node (lf 108203214755541699262988326) (lf 7969876222341210996748) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 94568469331996) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 7896161336625625464904) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076843046387410583718) (lf 6493992586751244533782) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 105562176487464) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 94564442800168) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 128657088397396) (lf 14698569923) (lf 14698569923)) (node (lf 16040943791) (lf 8560262115688654241824) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 14630469643) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 7527091331768779194412) (lf 12953575583) (lf 12953575583)) (node (lf 66526963769417) (lf 828739306377019400) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058409375531192) (lf 7969876242132420296752) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 4228112411) (lf 918844280247222296) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 9150485880549023481910) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517664) (lf 8560145008904202862600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 10920940892388331929636) (lf 8412580074508629049372) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832738507) (lf 8634103157169387765832) (lf 14832738507) (lf 14832738507)) (node (lf 128108608659657) (lf 1044936278686892054) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552835717) (lf 981879282806915083) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 963875879145439272) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368581) (lf 8634103167064992415834) (lf 14564368581) (lf 14564368581)) (node (lf 2105577) (lf 855785095276511268) (lf 2105577) (lf 2105577))) (node (node (lf 819742003734659206) (lf 774704900767711256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197744825) (lf 7822320301741961707564) (lf 141300197744825) (lf 141300197744825)) (node (lf 52232909840411) (lf 8559982879317617229832) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105537) (lf 1071964475802632260) (lf 2105537) (lf 2105537))) (node (node (lf 18144022470681) (lf 963886874261880856) (lf 18144022470681) (lf 18144022470681)) (node (lf 118211393167559) (lf 1035927976699232310) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772442787) (lf 5903633720499123699724) (lf 15772442787) (lf 15772442787)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8633995046589074866204) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8412679180088710447180) (lf 6375989319) (lf 6375989319)) (node (lf 130307900137643) (lf 8191264180520473935898) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 1035933476472012864) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 112156629106728) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 128658296356966) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 882806693175001126) (lf 958565) (lf 958565))) (node (node (lf 10537361555) (lf 109955994943512) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 954857685445673004) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 7305649318299359805448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 8191246189211708604484) (lf 3293453) (lf 3293453))) (node (node (lf 105563922071696) (lf 125351037239320) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933166948361) (lf 112163071557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497435301) (lf 8560027917512914272268) (lf 130307497435301) (lf 130307497435301)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 136348502523928) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 1053928081825988636) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679561) (lf 9150639015030982262860) (lf 1679561) (lf 1679561)) (node (lf 1941739) (lf 855785095008075808) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 13690830859) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 125351037239336) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 747685507328426016) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 8781559997477323096102) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 11543085080) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 125355869110316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 7305703361494888349704) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8781650096957661364312) (lf 3162395) (lf 3162395))) (node (node (lf 10773348923201055662084) (lf 85768349745180) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 119310502109321) (lf 1053947873035288640) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726957799) (lf 8560199054298754662412) (lf 135805726957799) (lf 135805726957799)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 7822239228152575868956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456714) (lf 9150539933640156676168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500755045) (lf 828753600967917590) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 117656804573224) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1116987273641295912) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 9150566962934502342742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1076488969238724782) (lf 6494001601647080685604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1745043) (lf 786443) (lf 1745043) (lf 1745043)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 103971162662587912732344344) (lf 6051207670890045292552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007709) (lf 8560181059691454447664) (lf 1007709) (lf 1007709))) (node (node (lf 10805829787) (lf 109957605818392) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 8412634131997808754742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 9150620998433449492552) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 7969885235038023893014) (lf 16712016101) (lf 16712016101))) (node (node (lf 7527046280383705464964) (lf 864791193073483830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1116998268757737512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 136354072559706) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153052362330144944) (lf 7969885242734605287460) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7896026205551422750854) (lf 918820090991050776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197695665) (lf 8633977040986658373676) (lf 141300197695665) (lf 141300197695665)) (node (lf 104576584816600607743361050) (lf 828750301493461000) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 1044943977549987910) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 1053958868151468056) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 125356540198966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 7969669056758351577100) (lf 57731139018789) (lf 57731139018789)) (lf 3522881))) (node (node (node (lf 1105927) (lf 9060483083) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 8634058123372137234508) (lf 1695943) (lf 1695943)) (node (lf 1071986469458690250) (lf 7969732118148251156512) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 12885426187) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 963886874261880872) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 675616918174089228) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 999900283486847014) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194820755) (lf 6442778648) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 116559775957036) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 6494001586253917896712) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 8781695121958818873412) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 786456) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098123517960) (lf 8486457142587358347328) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1062975421309026468) (lf 828755799320117260) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 125354795368476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 113263389507728) (lf 8412679184486756958292) (lf 113263389507728) (lf 113263389507728)) (node (lf 1941733) (lf 972878685319921696) (lf 1941733) (lf 1941733))) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (node (lf 12819194011) (lf 786472) (lf 12819194011) (lf 12819194011)) (node (lf 53332287348809) (lf 101166210834470) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988130267224) (lf 8781650069469870669862) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506572230797) (lf 12214255640) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853827) (lf 136350985551916) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034775) (lf 855785093397463048) (lf 53332690034775) (lf 53332690034775)) (lf 3391773)) (node (node (lf 11611185285) (lf 10469310492) (lf 11611185285) (lf 11611185285)) (node (lf 128107668906121) (lf 9150611986836148224064) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805324288167) (lf 7969687076654419230742) (lf 135805324288167) (lf 135805324288167)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 8486322014807327686684) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 117661166649416) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500754985) (lf 6494019608349008805910) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217805837) (lf 126452897726504) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 963870381587218472) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262711230532) (lf 14362083414) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1958121) (lf 8191102056431446442020) (lf 1958121) (lf 1958121))) (node (node (lf 1745029) (lf 15435874315) (lf 1745029) (lf 1745029)) (node (lf 35738221944865) (lf 7896071249239915102252) (lf 35738221944865) (lf 35738221944865)) (node (lf 136903762026697) (lf 7231799291609604079624) (lf 136903762026697) (lf 136903762026697)) (node (lf 761917) (lf 8781623053369664536624) (lf 761917) (lf 761917))) (node (node (lf 10671579287) (lf 13422362648) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 116560447045686) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 8486403079600620503068) (lf 11611234467) (lf 11611234467)) (node (lf 14832738445) (lf 136352864600136) (lf 14832738445) (lf 14832738445)) (node (lf 1117020816129425608) (lf 8781623039076013375510) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385055) (lf 100064618610742) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 963880277192015912) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 1117021358502264928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007715) (lf 8560289139485441769508) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233353) (lf 85768349646872) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231119008) (lf 8043699245025388494892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 122610245066955) (lf 8191075019440519381000) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 999917876880851032) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 117654187327512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 6125039685380314759180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661))) (node (node (node (lf 581639) (lf 100064618266648) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 1035940071327137868) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 828753601639006240) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 1053952273296474184) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 1117009263874179112) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 747674512212148236) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 7969876236634862157862) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 327704) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 981879283209945132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 7969741112153366380552) (lf 6510321693) (lf 6510321693)) (node (lf 3211543) (lf 8191327255104513048646) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 15704342552) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 8043744292016778559552) (lf 14564270279) (lf 14564270279)) (node (lf 61029942616103) (lf 8560081960708442816524) (lf 61029942616103) (lf 61029942616103)) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 1026906486007955484) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719403) (lf 128653330300956) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 119860995244116) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 7969876233336327274528) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 1117010364392734806) (lf 1319057) (lf 1319057)) (node (lf 1392794) (lf 1053968763756265512) (lf 1392794) (lf 1392794)) (node (lf 48934106505241) (lf 909834885123358788) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956185305) (lf 8560199070791429079082) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832345229) (lf 963875879145439256) (lf 14832345229) (lf 14832345229)) (node (lf 125908377182403) (lf 864791190456238134) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 972878683709308936) (lf 122610245099679) (lf 122610245099679)) (lf 3178785)) (node (node (lf 1026915284114751620) (lf 7527046286976412385308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 128655746220096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 828750302432985110) (lf 127008828350631) (lf 127008828350631)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 8486276978811053899804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 8633995070778330677320) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870068535266394310) (lf 8781370837496880168982) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 109960827576454) (lf 10469212171) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 918828887084204072) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 9150611997831264501844) (lf 14698602707) (lf 14698602707)) (node (lf 1648378493358686254) (lf 8560181050895361425440) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1269907) (lf 1026940571136852058) (lf 1269907) (lf 1269907)) (node (lf 11732417495893667069982) (lf 16643981352) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865737) (lf 6051162634893771505672) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186360) (lf 999900284157935664) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228128799) (lf 1053947873035026456) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 122609909481630) (lf 7305766411889671651336) (lf 122609909481630) (lf 122609909481630)) (lf 3211559))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 7896071240443822080028) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 1117002666804510792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500509225) (lf 891813891356016662) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479126669) (lf 900814492802809900) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 1026940568519573594) (lf 14295916741) (lf 14295916741)) (node (lf 1941737) (lf 7305703376888051138596) (lf 1941737) (lf 1941737))) (node (node (lf 84023517438318590189256710) (lf 16643981323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187618913386528) (lf 9150449846254446313516) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136354006221000) (lf 8781325793804024987656) (lf 136354006221000) (lf 136354006221000)) (node (lf 17181802716) (lf 891820490707484740) (lf 17181802716) (lf 17181802716))) (node (node (lf 14966841503) (lf 1026932871938015256) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 8412697182392592056374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 8781623031379431981064) (lf 15504007363) (lf 15504007363)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 918820092333621276) (lf 15771984035) (lf 15771984035)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261412394) (lf 999900282681540634) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433745) (lf 12214255627) (lf 1433745) (lf 1433745)) (node (lf 1515685) (lf 1117002666804314152) (lf 1515685) (lf 1515685)) (node (lf 122610110881991) (lf 9150639028225121796196) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 8191147093527231856678) (lf 1859795) (lf 1859795))) (node (node (lf 10404098780955983101962) (lf 10469212184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 9150503889449974857772) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867162) (lf 6493992579054663139336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 8560262132181328658494) (lf 3178765) (lf 3178765))) (node (node (lf 105563922088092) (lf 119853210615832) (lf 105563922088092) (lf 105563922088092)) (node (lf 48933166964745) (lf 918839883542921280) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132933) (lf 7969714092754625363980) (lf 130307766132933) (lf 130307766132933)) (lf 3293511))) (node (node (node (lf 1122313) (lf 9060483096) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214409) (lf 9150611993433217990732) (lf 13893214409) (lf 13893214409)) (node (lf 7315693645) (lf 828759099197227040) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 981896878281670732) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685179542) (lf 14362001448) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061472918) (lf 1071933685383413772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 8560181054193896308774) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606860) (lf 94564442800152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55530505183301) (lf 11543511084) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853197) (lf 7969759126551875895304) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 8560262138778398425162) (lf 3424537) (lf 3424537))) (node (node (lf 55528088969221) (lf 900805692213231644) (lf 55528088969221) (lf 55528088969221)) (node (lf 15638012101) (lf 119859653066816) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777123) (lf 8560172032700990390284) (lf 131407277777123) (lf 131407277777123)) (lf 3539285)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 7084369465202851627036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 954873078608461896) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266164902) (lf 7969732112650693017622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 109960223064104) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 136353669906516) (lf 14698569875) (lf 14698569875)) (node (lf 16040911055) (lf 8781623044573571514400) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 14630871130) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 819749696624312364) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287234073) (lf 7969624018563054534664) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007723) (lf 8560172052492199690288) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 954873077803057176) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315872) (lf 7305793433487435923464) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424553))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 10920940888539839889416) (lf 8486367050803601473564) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906480331) (lf 9150611991234194735176) (lf 15906480331) (lf 15906480331)) (node (lf 16712016103) (lf 7305793441184017317910) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552966797) (lf 94564442800139) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055115281) (lf 105559559241768) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832804037) (lf 125358956118106) (lf 14832804037) (lf 14832804037)) (node (lf 17248886961) (lf 1044936279626416164) (lf 17248886961) (lf 17248886961))) (node (node (lf 963857191810515078) (lf 819740897712504856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691323553) (lf 900814489917128748) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584825608357357961290) (lf 6051252706886319079432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 909835988728627270) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749213) (lf 116554675683352) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023060679) (lf 12214599734) (lf 127008023060679) (lf 127008023060679)) (node (lf 8634112179769926238370) (lf 6051207673089068548108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 117661435084876) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 8560262112390119358490) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 1116998269764829248) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1026932871938015272) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 136354877866086) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 891813892429758502) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 112155286634520) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 8486457131592242069548) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 7969732104954111623176) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 126450683084824) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 7896161332227578953792) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070778040516) (lf 828753600296828940) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 1105944) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 1116978477548699676) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758963857) (lf 128656551526476) (lf 13758963857) (lf 13758963857)) (node (lf 15906726117) (lf 882806692772347936) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 13691347020) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 126450683084840) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 972865488697360416) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543863466164312) (lf 8191327237512327004198) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506840682651) (lf 954863182198259736) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681079912863791333380) (lf 126455380754476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 7969786148149640167432) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 8781695132953935151192) (lf 3195163) (lf 3195163))) (node (node (lf 11611185315) (lf 1035913683047612444) (lf 11611185315) (lf 11611185315)) (node (lf 15638143177) (lf 1116998268757999680) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 8191327223218675843084) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 116561655005256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 57731273498697) (lf 7969741119849947774998) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 9060483112) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 11543085096) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262711230546) (lf 119861129461846) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040960233) (lf 828753601907441700) (lf 16040960233) (lf 16040960233))) (node (node (lf 1286277) (lf 15301640203) (lf 1286277) (lf 1286277)) (node (lf 864796144030826654) (lf 7379562415175108132908) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 119311441764553) (lf 6124994647185017716744) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007677) (lf 7969903263730184568880) (lf 1007677) (lf 1007677))) (node (node (lf 10805829783) (lf 1026930672914726936) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 7969885227341442498568) (lf 7181475939) (lf 7181475939)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 7527172387765978988572) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832738501) (lf 126457259802696) (lf 14832738501) (lf 14832738501)) (node (lf 15638241481) (lf 8560181045397803286550) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582794) (lf 954863185621057590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 12885426216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775720983) (lf 1035953265466703968) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007735) (lf 8560181053094384680996) (lf 1007735) (lf 1007735))) (node (node (lf 18143619768329) (lf 954848888546885656) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197630113) (lf 9150485875051465343020) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610379350171) (lf 7231844327605877866504) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 53328528744465) (lf 1117009263874179096) (lf 53328528744465) (lf 53328528744465)) (node (lf 8486466154191170060422) (lf 126456051843126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 5903651734897633214476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 73735) (lf 126452897726475) (lf 73735) (lf 73735)) (node (lf 33538393350157) (lf 8486457122796149047324) (lf 33538393350157) (lf 33538393350157)) (node (lf 1827023) (lf 9150566957436944203852) (lf 1827023) (lf 1827023)) (node (lf 1071986469458690218) (lf 8191093047033168429088) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433759) (lf 963880280480464968) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 116554675683368) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 693631316683603980) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 1044936279760633894) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698143899) (lf 125351036780568) (lf 14698143899) (lf 14698143899)) (node (lf 15235342531) (lf 963864884700430380) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 828753600028393480) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 7969903275824812474438) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 15301640216) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 8634031095177303195712) (lf 13490512069) (lf 13490512069)) (node (lf 1062977070777794724) (lf 7969759128750899150860) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391821))) (node (node (node (lf 79791760605864921497911300) (lf 819740903148535836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 9150620974244193681436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 9150548947436481200212) (lf 1728595) (lf 1728595)) (node (lf 1941709) (lf 999900283084193824) (lf 1941709) (lf 1941709))) (node (node (lf 11879456905) (lf 14227767307) (lf 11879456905) (lf 11879456905)) (node (lf 1556650) (lf 1035953265466703912) (lf 1556650) (lf 1556650)) (node (lf 66526963769431) (lf 882796794684669990) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 7969786166841337839658) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805813389) (lf 900825483422728216) (lf 10805813389) (lf 10805813389)) (node (lf 125907571876035) (lf 7379562420672666271798) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690001951) (lf 882806691161735176) (lf 53332690001951) (lf 53332690001951)) (lf 3440925)) (node (node (lf 15369347237) (lf 6715389547731715719196) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 125357211287616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608413863) (lf 6051252714582900473878) (lf 128108608413863) (lf 128108608413863)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 981894676372734024) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273269289) (lf 7969786155846221561878) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 100062001020968) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237843) (lf 125358687682646) (lf 121510599237843) (lf 121510599237843)) (node (lf 16040927409) (lf 8560036937906308562980) (lf 16040927409) (lf 16040927409))) (node (node (lf 116558702723204) (lf 15704580202) (lf 116558702723204) (lf 116558702723204)) (node (lf 1441187619047702576) (lf 864785692898099244) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117012018962530504) (lf 7305586267904576503816) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 14020074998952721350716) (lf 8560289146082511536176) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12819095707) (lf 954875276826345496) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 7969903241739952013320) (lf 15772459235) (lf 15772459235)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 9150485866255372320796) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906480269) (lf 954875277631717452) (lf 15906480269) (lf 15906480269)) (node (lf 1925227) (lf 8560289131788860375062) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 100062001020939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 109957605818408) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 15704342624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007699) (lf 828755801064947750) (lf 1007699) (lf 1007699))) (node (node (lf 1261056276323049494) (lf 1026906483658555416) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1153027620231053472) (lf 918828888426643500) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122610245066907) (lf 8560009900915381501960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1044953873154637912) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 1026938369496236056) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964805) (lf 900825485033406528) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 6272613637970259607564) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162439))) (node (node (node (lf 1122439) (lf 105562176487448) (lf 1122439) (lf 1122439)) (node (lf 90673421238057828838834188) (lf 963856088607408156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 1053954470105055308) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 7231871362397781671968) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 13422362631) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 14227767336) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 855760903269236748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 8560172046994641551398) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 864785690750451736) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 8634058105779951190060) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 8191102041038283653128) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 8560262136579375169606) (lf 3227927) (lf 3227927))) (node (node (lf 15235113123) (lf 16643981336) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 963875879816708160) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 882806691430170636) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 79174032212100) (lf 1026906486276390940) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 136349911810076) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1026937269984690260) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 8191237162221244547104) (lf 15906480301) (lf 15906480301))) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (node (lf 4362575917) (lf 1117019159478976552) (lf 4362575917) (lf 4362575917)) (node (lf 66526426882073) (lf 972885279906660420) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 855785096081817648) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084556) (lf 981890277923356696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747322053) (lf 8412580088802280210486) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610177982670) (lf 999900281473581064) (lf 122610177982670) (lf 122610177982670)) (lf 3244321)) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 136352327729216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941383) (lf 7231844335302459260950) (lf 135805726941383) (lf 135805726941383)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 8633850931400998748188) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394278) (lf 6125057705276382412822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 94567328481320) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 125358553464916) (lf 14430134467) (lf 14430134467)) (node (lf 16040943847) (lf 8560199065293870940192) (lf 16040943847) (lf 16040943847))) (node (node (lf 1728659) (lf 1117012563415990362) (lf 1728659) (lf 1728659)) (node (lf 12953575607) (lf 7084369473998944649260) (lf 12953575607) (lf 12953575607)) (node (lf 48933972287513) (lf 6272523563778688778248) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410315055288) (lf 1044936280431722544) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375612447) (lf 1116998268757737496) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 900819987475267638) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 7969849198544423469064) (lf 53332690018337) (lf 53332690018337)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 8043645193033766928412) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601103884) (lf 13422559304) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257893) (lf 972878684648833046) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 918839882200645672) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 1117012562409160794) (lf 121510599237829) (lf 121510599237829)) (node (lf 15906709681) (lf 7969786163542802956324) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782145171) (lf 16644137080) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 136354006204616) (lf 7453178234893030866952) (lf 136354006204616) (lf 136354006204616)) (node (lf 2105593) (lf 972885284000301124) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 1117004865827602456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118210990497987) (lf 119858981978166) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007331) (lf 8560289124092278980616) (lf 15504007331) (lf 15504007331)) (lf 3244351))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 8633859947400709554314) (lf 8412634117704157593628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 116561923440716) (lf 6375989323) (lf 6375989323)) (node (lf 109412288167125515646877738) (lf 8560172040397571784730) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695889) (lf 900825487919087680) (lf 1695889) (lf 1695889)) (node (lf 1507492) (lf 13422362664) (lf 1507492) (lf 1507492)) (node (lf 135804653084887) (lf 128658162139236) (lf 135804653084887) (lf 135804653084887)) (node (lf 16510632146) (lf 8560081975002093977638) (lf 16510632146) (lf 16510632146))) (node (node (lf 10404368998033136959498) (lf 94560953106456) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 112161729380396) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 828752500516749320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8560289153779092930622) (lf 3195149) (lf 3195149))) (node (node (lf 864779649745649808) (lf 1117012562409111576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259986953) (lf 8486421113790339317824) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307766132901) (lf 8560009903114404757516) (lf 130307766132901) (lf 130307766132901)) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 125353386082328) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125925) (lf 1026906483659112476) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695949) (lf 125358016593996) (lf 1695949) (lf 1695949)) (node (lf 7315693613) (lf 7969786161343779700768) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 112159514951756) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 119853210615848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 747680009770287126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 7969903258232626429990) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239958028) (lf 1053936877918584856) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 55531042054213) (lf 8634103141776224976940) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853149) (lf 828759097586614280) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 8781695125257353756746) (lf 3490073) (lf 3490073))) (node (node (lf 10773096719422698307588) (lf 918820090991149084) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490495625) (lf 1026926274868412480) (lf 13490495625) (lf 13490495625)) (node (lf 128108608643271) (lf 7969885229540465754124) (lf 128108608643271) (lf 128108608643271)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 7379517370382741323804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 8560027923010472411158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 116557292929064) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 981902372954128470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911023) (lf 8560289137286418513952) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286291) (lf 126452897726560) (lf 1286291) (lf 1286291)) (node (lf 106115691372703) (lf 8412535047308448284716) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769369) (lf 5682272789415183171592) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007707) (lf 7969885249331675054128) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 963880277192015896) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 7896125297933001785398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401323098144) (lf 7969876220142187741192) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457321))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929608) (lf 8633941003393546321948) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13758980237) (lf 125357748158536) (lf 13758980237) (lf 13758980237)) (node (lf 15638257865) (lf 7969876227838769135638) (lf 15638257865) (lf 15638257865))) (node (node (lf 6346382602072256233604) (lf 11543830572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217476) (lf 126458467762266) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1908913) (lf 7969876235535350530084) (lf 1908913) (lf 1908913))) (node (node (lf 963870385950048390) (lf 864776894657298456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197744801) (lf 8412616112101741101100) (lf 141300197744801) (lf 141300197744801)) (node (lf 104576584825608357357961242) (lf 6125039683181291503624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 972886383511928902) (lf 3227907) (lf 3227907))) (node (node (lf 35736342732825) (lf 1026937269984591896) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023109831) (lf 8486529194683838267446) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069)) (lf 3473729))) (node (node (node (lf 1613957) (lf 9059893259) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 981896875395989580) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 6125057710773940551712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 1117004865827602472) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 136355146301546) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 909828290939273254) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 116553870016536) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 8634031084182186917932) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 8191093033839028895752) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 8191327254005001420868) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 128649974775832) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 8043735284817523802176) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062977070778040484) (lf 7969741114352389636108) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 196619) (lf 40134926082057) (lf 40134926082057)) (node (lf 792728653582860428) (lf 10469769244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679505) (lf 136353133035596) (lf 1679505) (lf 1679505)) (node (lf 15906726093) (lf 891813892027105312) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 128649974775848) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 1044923082735419424) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583272) (lf 8560262118987189125158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537361549) (lf 963870381587218456) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 9150638997438796218412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 995415378645057692) (lf 8191147077034557440008) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3244315) (lf 8781695136252470034526) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565667) (lf 1053928081825529884) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 12885688384) (lf 14564270217) (lf 14564270217)) (node (lf 131407277777063) (lf 8560262104693537964044) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 819740900531290140) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 963880277863219272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 57731273498665) (lf 8191102048734865047574) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1663115) (lf 6442778635) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 864791188308672552) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 1026938369496318038) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1958125) (lf 7305658340891777351716) (lf 1958125) (lf 1958125))) (node (node (lf 14295474309) (lf 1117019160485757030) (lf 14295474309) (lf 14295474309)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 136903762043093) (lf 6493929528659879837704) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 8191327243009885143088) (lf 893021) (lf 893021))) (node (node (lf 12819112095) (lf 1035937872303685656) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 954863183003811894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 8191246156226359771144) (lf 6778806339) (lf 6778806339)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7822320292945868685340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480325) (lf 9150639012831959007304) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899593) (lf 8191327228716233981974) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132547092496) (lf 918844280247222312) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106488855) (lf 15301640288) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 8191327236412815376420) (lf 974947) (lf 974947))) (node (node (lf 48930482233367) (lf 963856087935844376) (lf 48930482233367) (lf 48930482233367)) (node (lf 869299194036617376) (lf 109962706092076) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 121510733439131) (lf 7305631303900850290696) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 972888582535184458) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 14227767320) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093574) (lf 128655075131446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 828747003226963980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821))) (node (node (node (lf 188423) (lf 85770966892568) (lf 188423) (lf 188423)) (node (lf 90671650296583557193433100) (lf 8634031075386093895708) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1958095) (lf 119860458373196) (lf 1958095) (lf 1958095)) (node (lf 1071986469458493610) (lf 8560027928508030550048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695903) (lf 109960223260744) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1026937269984591912) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 720652914045222924) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 1071957877524906022) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 126450682626072) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 9150548925446248644652) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 8560199086184591867974) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 15435874328) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 9150539929242110165056) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455)) (lf 3457357))) (node (node (node (lf 79791760605869319544422404) (lf 963856091224653852) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693858444) (lf 126454307012636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 117661971955796) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 1044936279357980704) (lf 1941677) (lf 1941677))) (node (node (lf 1187977) (lf 117656804655190) (lf 1187977) (lf 1187977)) (node (lf 1556634) (lf 1117018059967332392) (lf 1556634) (lf 1556634)) (node (lf 53332287348761) (lf 882798993707925546) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456441) (lf 8560081977201117233194) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832378013) (lf 918839882200645656) (lf 14832378013) (lf 14832378013)) (node (lf 117111747289283) (lf 7527136373262611120182) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 891813890416492552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490077)) (node (node (lf 125905692565637) (lf 7084324429206577840156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 126456722931776) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 6125039690877872898070) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 7379562406379015110684) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688525) (lf 9150566955237920948296) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500738633) (lf 8191147084731138834454) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 1105960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1026920777309929512) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 126458199326806) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105583) (lf 7969759141945038684196) (lf 2105583) (lf 2105583))) (node (node (lf 47830433718291) (lf 15704342539) (lf 47830433718291) (lf 47830433718291)) (node (lf 1441187619047702560) (lf 8412580083304722071596) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 119311374647496) (lf 7969669054559328321544) (lf 119311374647496) (lf 119311374647496)) (node (lf 2105581) (lf 972881985465417790) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 963882476215304216) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 963870382258569270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 8560199052099731406856) (lf 15369789635) (lf 15369789635)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 8412670172889455689804) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1026930672914726952) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 16643981408) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091))) (node (node (lf 10330573015638421454856) (lf 1035913683047514136) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1153027619828400288) (lf 8412634126500250615852) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245001371) (lf 8781370829800298774536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 1071975470918910040) (lf 3260681) (lf 3260681))) (node (node (lf 106113677893777) (lf 1035945568885194776) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 8486403099391829803072) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 828750301761896460) (lf 128108474425541) (lf 128108474425541)) (lf 3211591))) (node (node (node (lf 1237127) (lf 109960223064088) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 1117004865827766348) (lf 14966972615) (lf 14966972615)) (node (lf 7315742821) (lf 7969741125347505913888) (lf 7315742821) (lf 7315742821))) (node (node (lf 1140957193) (lf 13422878792) (lf 1140957193) (lf 1140957193)) (node (lf 855785096552431766) (lf 117654187327528) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191327264458147414166) (lf 882782501033508876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7453376409769309945894) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521677) (lf 918828887084204056) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530236715075) (lf 119858310889516) (lf 55530236715075) (lf 55530236715075)) (node (lf 6241820701) (lf 8560036922513145774088) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 8560289158177139441734) (lf 3277079) (lf 3277079))) (node (node (lf 1017906985415508131) (lf 774704900767809564) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13490512009) (lf 9150548936441364922432) (lf 13490512009) (lf 13490512009)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 900799099506311300) (lf 1053928083772227612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 819749693805658152) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1035944469373648980) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 8560172043696106668064) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 14362001419) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 15435874344) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 999906877670932548) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 882806693846089776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302559) (lf 105559559241752) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8486367065097252634678) (lf 125907840344261) (lf 125907840344261)) (node (lf 1004422578034032798) (lf 1044936277747367944) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277089)) (node (node (lf 56628540153895) (lf 7895981168451274506268) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 918844281589432392) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 7969714098252183502870) (lf 135805726941351) (lf 135805726941351)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p36639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c7bf4159812605621dac06307690ede03183b68763018c1d84ff78dba3fda7dcc3511f713dd60308f74a1730a8483341bb827606ea845d08b00e142de2d480328f3720a43cd50b58cfa09c2859c5190dbe1c0a1dcc063077142c62c18585215f12142a447a78ce209ca3c3c78710561e9a3e9c7a90fa51dae41d876aa15b0224071825300760272855c02f072d428e049819f2145414602e9050a153074c0fd50a7875a138a3a9c29b0d2502f63a980bca0b700fc02e905a9f4b010c7d250a581fa114c06d50a381fa428622a80da8e671ccc050509f80be414284ec7bd0e711f3e3da87b306491d3e05e87cf0e9d1e0e3c180bca1371efc3e7c83d0f9d413604a828f01b5104e04b84128f8301bc4e44751857e036a3a6c0bd209a0492004c0bd0e9a1d4441d882b0e721f040398009073d105e04b84168eab00d40504685817a1d543fc88250d091d5e3ab80bca13312ac293509780aa04d4092503b8e9a02f23c4d03304051d8639e87a2801f04d4072821d04fa003a091c05500720f34039400f80aa048c3fc87890402003c003903a824701543a0876102451e0e3c182048edf1d743b7503d80be065481e50958206424e02f81a3099204b23e3c7a90f8d1cce39980bca1231d3c05e508fa0fa0c92846c3751f25422e3be81b8a08f074c823508980aa037c04e8073210f1cf43a450858a9e11ec2b9852ea10715cc65b502980c240a211ac08d046942063c788348f1b0bf415583248e6b1cd43c6507f858a09d2079c05d01e541b602e906ca09302440778269209141f641887aca0f70a4410650798dde41de38e882f108621023c7c8290f1d41d606180cf20a11bc636484790a12154437847378e6e1f8a814c291205141ce7ef858a8fdf210c3f75071836e163a418c833106141be3aa80bc8fbb210c3ee506d81ea4142835c6131f1140b6076902ca0d3010c03e506788ae036a832c4630b0501f602e807ca06b017c0d090348f2720ec3c94fcf80863f3a831c82b0f0d03ce0799050a0c30174020807d81ee01f23bec77d0e7b20ac39e505f80be40f282ec05f03420b3c81e505b81d601f2825c0fb03911d1e41e8746a06340c41585049809202ba3c1d04b0f0d1cce3a6883b0e891cc63e380bd0e661d5a396c7830f121cb439887390f8a412282cc751017941268248074a0af20ac3e050558f121fe43e25053868e12e41d2412380e2001409147a1813a0abc3a3883d0f414146020807ca09f025c22880da8ebb20ac3ae504d8eba412e41587508f4b1cc43d2504980120e82816c09102ea40b23acc83b0eb140be03880bd205e1ce2823c29d00c20b34106504587aa0e4a3bdc7bd0ef5410e14e82e49fa301347e8476d907a1db23dec83b0f7941063bd81baa07f030c161503d820604aa81dc12300e240e63ac883b0e713ede04b8fb6a06f1cc43c448179086205a81ac2cf025540ce3c480bd0e621d521f5c3eb010540c605e879f205f20ec3a6502d808e02ba815c061053a40a60e9820c81070174041502780c20a740e9820e80ff011403f502586fa408e2b484aea043145c383501f83b61b1a052c56d0149407628d901b8c621c0a378c4950fc61bc439bc737106d40662ad81b10b15405e36886190dd94056152831c8daf03ec0e344bb8dae0e7425d50138dc20bac38350118dc21ca417687069fef1c9c7fb500f9f7600ca806c1d5009207ea805c0d90b0940260d28314a00f1624802c7dd10861ff2801c2ff03660c7a39ac7350f59400636486f09fff159439247df90661f7a3f6c7ed109a1dc23b3c7370ecd3ff602681fa9ff71f6c7fcc84d0fd93fde31687029feb03e41614ff38c721c0a7f8c7db0fcf21343f34fef9fd61b1a7f6c2c10576036a34ac6950e493fae016802f0b593fa60ee829b048d02960df80a502f93f9e36d84f7024212f27f2c297048d3f8e3768fe18b123f7e41888330ffd3f762e68723095d3f6e00d802f07213f666f182531e153f5e0ea82fa9fab0bdc17d8fd3812a075414c82469fa3017407a807c9f9f01741f980829f9b1c840e281c3032e0ce2272c35109c90006003800104fa080c158878310761e7a7e5c0c3018e160a7e4cfb50e113f1e06380d703853f1603183b30dc60ec23afc8230ebd3f0e1d985e78bce17c43634fc1819a034c0194fbf8d9616f47dec71d101620cc4224fbb83ae1b1a7dcc06308b20ec27dbc45b082d3ed636f857c9f67018c38186dd0dbe0ee27d8c46301b53ebe083848e9f5b1b0436284e09f5711540cc857e9f531ca43854fa78dba1c227d2c0f31f47017403e41cb820604720e2c1cb018607127d0c05d07e20202272c09708b2103a26fc4e50d86137a7cfc19903853e7627084df0dc616027cbc09706963e5a2c0c45300c60f541a483b28afb160406b857c9f3706647ccc4550b0501fe02e80f707ce01fa7cbc42908a2103a7cac48709120b1c7c9c1f903e200ca7c8c6d50a1e1bc27c7c56d0e493e362a9870f07f219842968f8b8e3a1fb4426883e9f131b2437785b71f0f20bc404c8431011096612c8f858e3a1e6c41488469f071c3c2a983f90a653e0636486d309fa1bc27bfc10d02b13df636286c30c16181414f820c9ef71b24312850b0de53de636486d50de13dde240848300653dd60ec829704293dce2a7870f0ae611ec2964f7183fe08aa376c6c90dd9) (ReplayFast.packedGroup 6 0x1d323b7c189028a1dbc09251d580a200ca8e9c1cf049e08d28e8c5a5239f1b9436351cd814e09ca8e5c44d0bb20e828e4c19b021204ca8d4c4592351471e2ab85890ffa1ffc3ee8831093612541df86b90dd947160bb8724a3870c1c17a51c18b2616da8dfc47709d612528dec6e10c6646ee3938704a37312142a251b78ee61ff28dac4af0d8a17328d9c47f204946c614c8314a35f11fc25751ad8e4e46ae3358724a3530d441d951a7901620621ccc7270e490e3e1c7801f0731469607880b2a3470d2c1c851a18e061b042e751598c6645628cfc7e3108d46762a7858aa29f197c8a7519b829e0bea8ccc7dd101216d435f8492a32f15741b48424a32b18d42e6519383ea173a8c8c6e709cd463e37382e2a31b211440d8646a3171b142e785cd00a20d341c85189870e174a8c3c23f05f54616277916f0929460e2ce8652a3030c0c17b517f8aca101c2a1517d8ace45d28bdc777108d45e63fe8588a2ef0d742575175829e15128b9c3811fb945c62d08032a2df1f8c41b9000a2db1f7c24a516b8e561c928b4c7fd0ffe1f7441884950d7240028b3c5a10b3e00ca8a6c55b229945962808494a2c711fc2a1475185721d428a1c5512285458683e831ea2bf08fc32a515d8eea1de4418915b8e3a1ad480051598b3a173a8abd0770dd9455611f82f4a2a7146c7f9515183aa091a8a7c08f011a45128a6c08b01120bfc8a5c1b302c5452684287f1228f20c480051458b2a191a8a1c4790a65002e02c87c520ae40dc82c800b040545060478449100544fe2b28548a27b0d241eb83b0a277012c05851398e8e1efa89bc3a1213a01d2850c19901f6428289ac03901ce08a41e68074a267168c329513181c6107401e80a0a25f00e41e083a1225b42740394f09a25a3c3c1e58f08a25b0f041e28f0aa25700fc05851298af212142a151278cfa110229ec53d1efd44962618542a247066c09550d38692136486950d78cda435a890c1970391447e1f78084a23b06942c250b78b5642da88dc5f70bfa1b1a88cc5ad0d8d40b62b58724866b0d541a986c684d740b40ba804704d6432c19a81c4a22f3f0c1c84335866a1c9288ac4530765444e2b5817ca22311f4257510f87b60eda886c3330e49442e14980f9065a0b0a884c15d0371441e02f81a101b544160399103a10e027a880c1a3025543fe3568724a1fb19bc32c50fb8b3a173287cc54f0e5d43de02380aea1eb03540e050f38d621aa439250f1858643be06c8472a1db19d439250eb8ad21c92874c67704e9439e18580daa1cb19d47c74fb1834a3ec2871c5a30cb1438628a847d2049437e1a1839ea1bb1a2406d50b98342017c85c50db825a00bc1d850d99f860e52845c03502ba422a16dc2db0d8d3ec61508fb0a1af167432c50d58cd61962869c45f07613e8607b8fa0a1a3114c1d850cf88a611ca866c6ab0d4a1c92865c0f102f610ec05850c986920e42863c031072543167dd81faa083200c82050c388c243061a483b2a17f010c7d150bd88a60ee285dc1a120bd42963378724a12f3ef42dd50898542036a82ac0f1087202ca829c349072940ee07d81c29f9b1c743d9831e9f870d3c1a686c6909b0a8418a484b8e4e1c2a424c847100216223d0c27d042e038c01d82530f41210e07d8472908304b437382e0907b41541d047a181121e82399c0890e651e2602c87888f0701643c1483b80c63f0a396c05b0e5920ce22390529057022484448298ada3f32413c56b1f99209603190a49047060c84b400f8306003a3aac0890ea901d602a807480e30154038407780aa01da039c05500e501e602a80788c931c3432446458e1a1912323c70d0c8d190e38686428c831c3432045318e1e14c2296c70f0a5916e636585b88b771b2c2dd414581160512100c0590401028604480a0846f023411b41478116051a1d0c05b07410276044809c873f016c1cf43a580b60e921d1c05b0745080e02c8202840b0164102412580ae04921fdc08f07f5027e044809e892f1b3424b449b8d9a126a24cc6cd09311256366849487fb023c1fe46ef8d921bba299c70f0a6514be387852e8de71b2437944938d9a124a2dec6cb0b7916d636585b48b6f1b2c2db47e990661fa23b2c8330ec9202e419880a903f210c42047d590861f523ccc8430f311dce4218772802b20ac00a4803907640ea3e6c83b103d1ed641d87cc8f671ed43d9479d8f6a1e723c8c7b50f211de63da87788ed31ed43b44801900620023fac8030fe91f8e40187e28fb3200c3ec47cb90061f2a3bbc8030eed206e414881a902b20a440a47d790521f5a3e4c8290f912036414880c9027213440947a98f52209a3ddc7a90f751fe63fc88248fef208c3fb477f90461dfa3dcc83d0f711e0641e87808e3b212c38e484790921c72420c8410e3920fe41f871c908b211c38e472f908a1c7200ac72f0029422e0728055211541ee030907aa10b1c3c842501d8dba4072810c6df20413fa604a8fe89fcb02547f24ff38e4e3fca207c097081d02de04880b681670244059420d80c20832208c0970821105604b8414842b018410a421180c20842107c061041d084e0308212848f025412343b380c60eca095c05f025504c602f81308267017c099408580ba0212058c091016102be04880ae816b024405a412f80be04ba096c05f0259020602e80809eff)) (q (ReplayFast.packedGroup 6 0x18c7718221043a3d7c3578f109a43018c02f805d1b42348425b8d969193017c444806309be3cec02e88f725ae4b9c6d08d891192218406780c100ba06dc0e48d3a9b13017c02e8d2105da218445b81371b120ca469d52e791123cec96b805f00c6137c97382ed112622dc0ff8ff711f14b9e02f888900c6137c47b88c925ce218406780c100be06dc0e48e00a5cf017c444806309be232447b80cf0182072443081b702723a2296bc05f00c6137c030805d1dda357470b813910c13cee444805d25ae35f444492d700be018c26f80611e763cc47148ed3078a12dc46a8ff30dba1b84971c8f9116e07fc44952d781a6033c031805f0b0a160c36f9261890a138a445cd7b026e3462444c8891116034c06785830b0a131c93086ff01a60304239888d1ffd498606980c1237611cc7b7c56521993d8644687249cc312a4392488b9116222406980c108e6223439390ea917f04d473a488d81a6030433a84729117222428f86df111646ec44688b38182034c23986af10524332446c86d1112147c36f888b23761bec02f806309ce01843628e610d361abc3078633067e2234459821d1e0922ce02e8d7c9117222406980c10042005c37f847321ca0472444c86d01a6033c06085190b0a0fb445f88891ede3d82444c2ef05d6033c06985851cc2034418a88b31b1222244454d8980be017469082cb1b112226730805f1112088471e4f6180be017469d88891c01222e44a81b7111522fe393886d019e034c28c85851cc20fb403192e325ca22fc7b086a30d2e498419f889f03fe22cc96b5261819e03048e281c2917f033c069858500be22fc93088f89113033c060813505de072496b82eb1111398606780c100c2017c02e8d5d1c2e04d47698e611edf0bbc0e44ef39ec23bc477185d91de53d867b78f5f0bb63d827b7c5dd0bbe3dba972c6dd23754b8e030805f0dc20b92970c2171ae122ce45d81b711654b7e0ff8868a5bb10d439252db9a5e087c69852d9844208a472c52d780c201747308d3b04423a3a96ac26105854b4e2b38724a5a3018c02f805d1c4a35dc09a8e6e91132164449812111113a8e10e82191d454b3e0fa82c6a59b018402f82e4911b009400b839500c6018444a888d111e226444d888b06ce06dc7408e5d0bbe39e2965c06300c24b262cd860aa58f018c02e8d77043a3c023fdc7e70ff54b1632786510c094b0e13e800a8f1309f43c4472d8e5a080a960c343077a0e7a95fc1cd257b0a2c10142ad8ad612ba01fc03f05590fae02283eaa5773f041d952b988c20eca734ce69043a398a95bc0d7018e072295ac0c7018a1a4a218c43125670d2c20752b18502038c82c52afa03e0832956c0af1f1e02ca955c32905e944a6243906f86b21b1a3d4c53f09c91e5e2b283ff22510ab60758080846f016c2ef81d1811e18fc0e8823704061ea43c54237855a08dc3cb87a98f521a02156c2ad20de1a02954c38d009a174a953c1b7254b458437952a38fbe1eb23f9c81b0fe54a8609682e6a53f20bc40485b48fdb1fb40b1529d8da21bb294dc47d25331b9c36352918cca4a4285ed0bd07e94a5e0208082a52b0d9c949c5950b694a461b2861f0b694a3e1b39198a51b1c8c0be804701654a2e2038440a4d3166c934528988464a1e3ec880ea347173c2e6805123454a1637384dca50719f40568272a5030dd41c28032a157006c855527f8cce0bf40f182ab04bd49f602580b6a1c7025c04a90e2a4f73cac6c083c11e6949e66aa8ecb07823b3293bc8110f2208aa93acebd1d9e18fc76b527383fe3b52938c6dd24df1ca4382526d8d92142c2ad9240a4d7157c91b52698c5617328b6c6cd22d9499e357833ea4cb14649105263812e024c2b38546a11706048455261824238a292fc72924bb18e4382525ba3be162a92cc7e30925495e3398724a4ab0fe47b952539002163a928c5570b1d493e335924d8d0e1aca83fc091012a41fa914c091012a19ec914524b8daa3e22924c091012a0af491652478cee1c92922c72304e5429e37190a6a4871124342506f8ff241ba920d1470e5d48fe06680c9012e024c91385850a8d48f62ca85b6a4770fe4296523988f21252919c0970126158c919523788ee13c424a4ff1897a3fc424a4019804e006408e523587f2191a919c47f0a9148c6391817ca45f00d403845e58bca1b1a916c67704e548ae422880d0b6948a60fa8274a44f025c04990aea44b00d403990870ea9488e39b8494a4431b7c383516da2da1cba90fd19f0925487636486ed105e486e404881f0d7616da90cc29703b2083a90bc3cd044e16cc55f52158522483256bcad715920d9455c521383ba1b1a908c6c703ba0bea907c7ef0ffa162a906c1d3041d482e0478447100548261148ed49a07038c0748d0283cf08640e681e6a40f065c06d520581f2066406d520388c20eda900c66b0ca547fe01791d11eee04728fec6191eda3bbc2ef8f5ca3f73e1c37751f985fa0c7a8fbc48709ae0d5436351e980be47a28fac48522e947ce2ca85baa3e3014486c51efa3ba036c04982faa0ef1b247bc82fd20ed47b63ef8818a25b44b41cf51eb8cb619bc20751e980c6137a8f3c52b07f505160c481010289479614982c2a3c70a4c18a51e1a10e02728efc801108d477604a829901b5476e3378654a3b30a7410651d7887a19dc059474d80ae) (q (ReplayFast.packedGroup 6 0x177c477489b8cfe018c03086110bb2182448b8625113522661dd885b00ba3dec44c90990a4e12a46c9888d10cd364e6d483bf1b253dee02e93010d3636927b0c06100ba0b146a048ef87760a2c477844d0cfe216c306858d0776018c030805f00ba014c6918da30c12060c84c852510d221546c884b1036a0d0c97648ef81a60304239888d0d564c2a428c85b0c1a0eec02e8d7b10a2149c6908d7e913301741628d4c911f165432f85b690a30eec02e860d1af601846aa885b004a005c1df85dd1aea12ac28e839525ee245c8e388ee8ecb183442d885125e616362c687ff10621d940a088591ef621aa428c60d0776216c030805d111a3d84428869f0d4622646af8d71042e22742858da31cc2223a44cc1e107760f0c1df931104364c3c44e861f11324c4e2cd85cea623018402e8d5b2132355a428c3bb111a034c060847310a21ac4988530f8bba4c3a988c725261b15a498251fd8d8a1b04271485180c2018c30483bb111a034c060847303c2216c02e86b310a21c84395930d23fa227448b861d25c34b846af51fd80c2018c304805d0a1647f46d18d5b261f086c44d530d80c2018c304885b01a6033c060805f004a005c01190990baa149c29282f109421b9c08c84e72536160c2d6928b080e195c11f80ae9ec30eec42d8f371ec12146030805f00ba355468c8d811ace07340c1844d0bbe085c07488510f114c2e98293078ad24332982c021002e4c0e7c7811c9ec31834357885b1ec24c0c28584ff11e14c0e030805d1ab635b410b888e919b22040d988cc9ec30eec06980c108e615a43558f60a603216c79bc5271a4312a4866460d9a420eec42d8527095243343064d218c1a184469083c526023cda965c5930b693cde69083c50c1a3cdc42d8061058a22747a5cf4b0432088c3578ec29e973a6410e86af1d4d348642d92f30c1a216c03180611dc21abc9818f0e8c1b216c983860d1e964b2c69092eb8a1613fc27988fb11e21b8c46452cb8776034c06083c1078a3d447b48473083210a49758f649e9718341dd885b00be13a484c852709523d2c1e09305111a4c327a5c06300be38d4446930a8c1b018403186090776216c02f83cf079a0f1c9878d21213214947a58e2d098e04d4965860c9a43034c06780631eb616143718d20a61f034c060806326263d24239888d0d3e4b72983c3bb01a6033c0608063260e4c3c1e783cd26224c4c7a48e8308e622340e4843522d54c4e42d8063213239e4293888d09524c22988c3cd0776216c031805f262642649888e2ca6270f3c42d806300be38cc988c13510d61864434530f8776216c9798063111a017c71a885b1eba149c254930ba6124c2c74253078776216c06980c100be0f041e383c5260a4c1c7a88473111a149c2b4930da61239fc985c13510d94c268b58f3ea60f0f141e383bb10b6034c06780c1213211cc4468435260e3a2c8b581c8a60f0f1442d83bb21320f1c06980c108e610d444680611dde017c1e09305026a21a42ef88671ed94c1671c90991c614bae1a3844501a6033c2eb85850b0612c429492eb0749219e34f87248c1b21ac30f88668c1318343608608a6070874308889d26031bcc41b88010b1215348664f3f819e03040e44f379e6e3cfc1dd80d30182018c98093051e5e0f04239888d26063c9a982c06326020eec06980c1078a0f2c7928473111a4c0e21a86ab0e494c0698083cf078a3cca980cf2f078e3cf279fc3bb10b6018c29384ab1166450279bc3bb10b6017c79b850d25a20f0479f852709564bfe7119243826a39b279fce27026a39ca79bc3bb10b6034c060806300c2017c02992ff10d6213c2858f2f1c4e3b4473983c1078e060c23980e51e4e3cf434d84291e7e3cdc14585df24854bfe1dd885b00c613a4293886b0956450430886f3106e20042c4855b10ad45068a083cd07823cca8a0cf25078e3ca2796c41900c6018402f8053078200e47668e251cde3c0414580e5030601c439c873b0e8245043a387a51e5a0ad421781b3013e377a447c89d238e223a97ed2c3001a0e9297dc06300c23b3411092c70d5e3cca97cce2d026a39e297bc6270dc64b2a97ac4070ca5215e08c8856a5e7142c286886aa5e312c42c252ef8a7e160a976c73107494bae84d83faa5d30d1c1fd52e78ac61c9296fc6750cd6104296bc1ff1c2549862ab858aa00b401424d51378026001c89b512f9c6a04d47424f5f8ce6173279dc03900e60db61b68f118f721cea771c2bd067d3b0608c81c29c3f0d9c6ba42ed8dc20bb493748f78432087447b83311d4d385e23b84929c031b8417592cc9b2f12dc7034d89868644ba44ace9704463b02444c217043235b2158c7610561216e42d88951112348606980cf00c6017c2c292610b0523de02f805d11af38346a681351ca52356030805f00ba356c70a81351cbd217e42f88d711ee143446a48d789ee13ec46b485f90ca217c27988609193018c02f88bb88fa138a44ac0d3019e1b7c2c2485b9e760bbc444885b00be38dc4648d21019e03040e48e89026a01847768859044208747b486af1e2d216e44488c91b12216c690805f00c2385c06780c10392380409d88590442087471e86af1c3d216e030805f1b12385c44488c91e760bb47fb885b09ee22ec48781ff1129216e42c92df10b5362646484b71112348409c885900c2) (ReplayFast.packedGroup 6 0x4bb627a89aa8e67113c39952d98e1a197c2ca918ca56313d4920423784f608da953c50f254d4576364915c90cb184c4324e69a5b239a2939c08925613f9630d9272837703940dd4e238cbe3f9244dc671113523be01d8e22919b233447752958cbe4a52945c5652515475e07891d683cf00dc0f3476f82021dba415c03510554af62b392bc921f067c48752eb833e20ca771c72b1dc54b1e0ca812ca3e7197c8f94d0381ce340a8dfc557237d47d62b391f4a247042489151598ce645623aac0df0ea93e463648f90a30719b48c1453d833e14f2865c04721953fa63268fe8a5874a1496180b2a2eb104c208835722e94b0e00e801f048e0364208472d8bbe1cb295ec14f0a8d4a1606280c7048e00c4208513d88be131489e524390621bba91cc1d3041947ae40585b6a3c34a1481e512d8a2a12ba006c61703c6199c8e040098522084a001c0090006003489651df83a608428e3c59d0cda173a89bd1eb0ca902d607880b48e5b44dc396514188c644ae0d285829e731f7424a4ef99e723d0431f8ef89fcb0da48f94f7b8dce1b941da4f618dca166c3024f5385f609847ea4f4d86d20d9c55b4f37986a0d946344895806a2252796c0eb22553c960ea81fa9cc311fc2a24e2d8d8e3f0c6cdc5a70065364e1a490d09ad317b495c4d1983b23f9244ac0df23c201c20dac895043a06d2487c45b25dd23e633785a9080a194a459c0f9039122760e98214913708fc138488d89e213dc27e8c8090d319942da48658da2164c94f86ee90bf19947c4485d8bbe4af242cc55108f2124a42bd1df0b1d2156294857e90a31a1c30448338a7e05623a6c18301d21d323c4c43b21991d96192858f10021ec20c7c18f097204922c6c747013906d610c8ea480a71b9c173400b883a027a002c3bb01a603042c6883310a20014239888d0eca002c79b805d00c6217c69b8d9900c23564029885d0d3e366c2ed806300c21824359890f10d21cac44e40538d622172005c3bb111a034c060847300c6018402f805d08963cdc0298d571a36364442f818f0972177469a800b1ad21ac435193050c12364c47c85171135002e2ee821f04fa03a400583a5001a004c3c4405387763cdc22580d3018211cc446806100be01741a183bf1a4612e442f818f1a7a357c029869f10b9014e031806100ba18246c980530516177c487886910aa0e9482b81b520b11d9600288510b1a018c030805f00ba014c00b8d771aaa34646ba844b0eca063c25c83430d361abc93d8d670bbe0e943e388571a16432c8664857811209f4071875690a7018c03086e30c15001641983bb00c601840028859079a214c7668f371dc9214e7168859079a001441983bb00c6214c42b8f3710be3a1242bc00510a20eec0319141116639ba429c0d301820eec2398e2d10b200e41e6800510a220cc2c6806300a606a4072818710ae450497d92d10d361abc0388f351e5a1ce4227828b10a6200a42bc0d3018211cc031805f1e6e38d409a88570dfe2176730930490af219476c852722d621740d988569e1b0b2c0074ed98952149a716c3bb1119388e12980a090b3018c42880051e4a20cc0308ed900be38b41dd8f37111a3d341108859026a217c73c48c98b361732427c8350de5001600283c70782214441983bb00be213c46481351ec123264468f371cfe217e42f9308909f0eec031805f2282388c4599242800b0f1c1e0858d0896214441983bb00c6018402e80531ef6063c25c884f22823b2c34d86af24f63bfc2ef80e7043a4bf4002484f8b1a0eec419885107820f1c7bd84b9031e112c427806300c2014c79b8edd000a3c34351860911923d4a7bdc05f1c463d8679b8e309eab11d43634f378e023cda7a8c28b0e6508060e682009e931cdc3794f0f80c6017c36286c109cd38962b988fc90a30eec01280171c4a0e4441988510e4e149a712c4ab1065379e6f38d7707963c926f3c3c5077a35d248bc6d32001232e0108893802e0472419c8330e460eec06980c108e61c84986485f819e03040bb81c290671634879883310be4334449400581ce087413e88030e9a1ce40028070912715c48f4891700c2017c46583c71e323bbc4498e38919715c48f489170776034c060847300c6018402f80531e1e38cc77088ef01ce063c10e827d085210e47aa8de7011e111c81882531195217e419806321e616342b891e900c2017c42f8f2f1c4e3b44781889389720874449485f80c616342b891e900c2017c1e28e251d9a4b1c25a8892906743cc2c6857123d20eec42f83bb01a60304239806300c2017c02e80531ada365468f8d5b0896063c8668da3077e177410f8d8f085210e46ce8d0d1066038c9614eb387860f246c649178776217a477c8ef1e920f3c7a648ef87960f347ae48cd87820f1c1e28f5091970b1475948c98bbe21a244ccd99077a3642428c4ab260a12ac42848678aa248e2428c025002e0e5433c83908ecb35fc1df8d748b1b1634488460d905e1f7424d458d90a2216c30683bb00c6018402e87650b1a36544468527095245ac44c90cd10ce1824434889d836e232a44cc05d00c60eec4468d950a4e12a48b5805d00c6046486688cd0c323662428c85b0c1a018c030805d09d2142c27f84f325d623c447d891711921b9c46087651ab207fc44e476590b64bcc3b2860d10b6214444c889b1ec2)))) (q (q (ReplayFast.packedGroup 6 0x2d769d38c271952514c28293b296772d7433086631675515ea2b86610cc62cf2a2bcc5d0cd22d8256ccad90c32186c55c545398c20d8c61354318b42167ca18543fa8a650faa2ac5010a0a14244c94ad99822189456c54538a06141c61254519906142c60a47879906143c4db43058f0e0c1224bcf49092d50de0a58149029e024c2d0859f1f8250dca18544f8b424fca653c5570aa2329aa26d1f5090a15ec36386e723620beaa24c6d119115106155831ca87f27444cc84ff136912ee5f08bc309762fda977c45b0b09302ea2092ef181650fa7fdc5511ff5511e01181df0482036aa20d449288e5102a25c54f18f150d6a1a9430a89331c464084f91819511e2778505182d51161d88608a887024c01493f2a88330942768c98a87f31d42798c12a87b1b543688bb4a8772d9c1838149025a0b7a8bcd0850ae645e2a1cc6c9248150de2c18f0ea86b034412342f98126025417c54338a1e13d4285898ea86300cca17c14b27e550b6a1684fd0a22305aa16c99309f226eaa15c5a103bd50a60e4817c9f1b15cc7c6515b9072456aa13c28f048d3fa617a8fe90d8d50961a58410a8471684363541fa83e1984a10c663168d507e5b8866918d95076a03900090af143442b541b8c521c22629c1bf06792d765ae866918a550663398398893f1b0c24f8702a57716842cd92baa82f11f428b84aea82b182c303941388c20ec2a08c1a505ed4cc633c9330a81f19e47c752a18dc20bd417b8d190292052c950540d8e1e32c29d9c70f2765502e1ac85cca727470c1839392a813156c2ac8a4a8fd31fc43f48fe6a80f1b545db54058da2455aa01cb710cce331a97dc55b25f550062b98ba298a315642a78c50a7ff1c9c316868f0c124ff614886b298ab31542a9854f18bd3156653855918a94fee0b782faa7f31b942d386c6a7ef01bc0a053f59a320bd29f6c6c50d864fb29d1d3a3020a0bea9f9c2fb05ee0a641234ca5994a153c2ac8c56a7e319d42b4916a994b31842a98ca898b331642a98ca493d3153c4f453ef944e153c51453ed8412183a8abc6c922ad4fae1ae91faa7d318844f953e78c422b429f2c56308fe12bc9f1c34b27c3013c1c9514b8136452a5f6cbed0ab628c29efc6730b36189c2e653dd9796026c59353db8da231a29ecc6e30d8d4f5e18882f4a79f4f3c2ac855b148d4f569ea8bc50ac228a29eac5590ab628829e9c62115694f462b089eaa79f31642b08a66a79b4f34630856114dd4f362ac855b149d4f2e0a19180a79331ec2a98c46a78f1b843635311a622091a8fdc65f23f64a4a9e2c667103d4f0e9499259a4b2203a649c47719254f063fc87c4a63320bc3ee9318a77f114420953118b424c429dec66506d2487a9ddc4ff06ce124a9dcc80b0f594ede0288394a76b08cc17d53b388f2487a9d8c6d1195d4ebe1b49198a75b078c7c453ab8c422ba29d4c2fd108d4e9e2a8855d0aae313a894c6e722514e9639386390e154e8e17d935902b14e8636f86c6a73f08cc8a2536fa6de203a9cec557142d204e409882ca0d7164c368906aa737198c93651718baa173c1c59170a02b0c0c80a53998c422b7242bc1b710ad4e5e37282e4a72b1ecc3c6521f8d9a487a9c9cd1905c14e4604c8166a71f18b4382538d8fca1da40a0538b82424e263f287690279109621292870b754d963689364a70f012405b52d986d2198436688470e5e4b643ec880b084a093c711506f86ae41ba9c2c7050c5a18e4614538389de140464b4b3f8cbe2cfa631c0fd05852d9e18382f696872d9c333866516852d9e5b3866918c52cfe3318661167d4e0623a8494a6ff3e1412e537d8136211c3ec8424a6f7174c2e78635072129069bd937d14821564528537d8ab6158461e537b8aba155c2af8a44a6f301240584fcd83663f329bbc61325390c863bc87b303660bfc17d82f502860c0c8a5832101320a9413953758cc2197c62c53738cc2197c632537181e202c29b7c7e309354db62cd86270b9d4dae0d9908ea6d312340ab8544a6cf114420853658c261bba9b1c66510c94d863169322a33f467c24d535f8dc618129aec35108b210429adc65f103d4d6618982f4a6af0bd40ce8158a6ab1c342ca865f26a73ef42db44178ad210a422884af090211fc20b51e1a3c2137a9a8c6250c322bd29a7c1b3035e272a9a6c6e30c1d4d2e04b8f77095e0d2c9a4c111006526064c08a2aa68f035c18a4941836625027efc58b1fbe1bb29a2c00511bd4ac636992b0a2f31fbc8bc51658a02459437953438a021bca9a0c46d01b54cfe2438032a11f423c80051458cbe451299ec62116054cee35b86eca2cb20bc3ee9164a673126499bc7e3101d3e2e7c59142a66b0d641a585cca6671b1436084dca6630dfc934532f86ba1732996c19b02120562995c81f265320bc37951eda3da1252993c6290b364c8a992d17b02cd232631488c8a6471b743024c0b89ea142c605532180664c7e24486c69ff711e48a18ffb09254c76244812723214c6e8cc882ea0fb41f4377518588ee461298cc50109354c5e06a81c8a62b3f7c379531183aa174a8c2c6d323094c3e8b08f78a61b064c06d518d8e1a4632985c97b073a260a984c4ff0a0230da982c36723e54c0641786ec930306c44c052fd8d964b6297dc1b302c14bde14d86b2a5e70fb41ed8608a5df13fc28084eb1831) (ReplayFast.packedGroup 6 0xd743ca44bb85de4cba24bc9a928ce266a11ac119092e320c11a814f289e046417b8fd527e60b1c01184bb22f2503c33c8c430656174c37e837f289a302a25dc235029e3f5416382f705f608cc9f980230606125ca27811922f2503c33c8c430656174c30886fd06fe51349b682f1191a0b44363847519161bcc41c87b3105a1f9c417881716a627642b884bb136e06dc8fc49d98cc6159c2a3843907ee05f432381a90b3247e45e9449793b208d40a7944f05ee3f541639285281e19e419585d306fe125ca268c16892f08d40a78fd5058e4a14a0793f30046310c37e944f0cf2184417b832b13b20bc465f82d11eaa125a60bd489182e13c44c949d9a862155c11a814f289e0bdc7ea93f306060b1c0119285281e19e498c8c430656174c37e835d06fe2ff44ec8b6f261206dc8fc92a309354a1611a91798232053c8bc51758ace151c8ba92c3250a035ca145431823208d40a7943122f14e260db9388a86308d40a782f71faa0b1c9f980232862155c366944f0232503c33c8c430656174c37e835d06fe50fc24d87e317fa2dcc9d4c70d0cc64ea2a18c235029e513c08c8fd527e6008c98c9178a833159c0a7830b06560ca4392928d018e4a1485892bca63314042ab86791886174c308835d26321bca9d8c6cd0aae4caa24bc4970ba545263699148a72b035c239534385563dc28bcc67328be18d4a2c5147890e3e4a7c6c1b71339247631b90b291d31b3460e483f8f561e323ebc2fd1f1908d611a87d70c6a20fa11ac7d708d608d2457c487074e0d6a11ac7d7046a18d448e4235823208d43eb86350ce622bca2c8143121223a447983f90a0251847fd87f106ba451c9ef86d11231423691186f2923b24744574235846a32cc3eb8637121222ba11ac235197e1f5c31b883f922222ba11ac2350fae248c31a88ae846b08d417782c71faa05c4a0c42358fae11ac2a787d7281a0464a0f908d17fa2dcc64682fd0d9a20fc7fc9463028608d2846c7d70c6e04544578023004200940679434a00f2f2c5688b471352307617e81b7272a1c7259dc2eb0e1122bea218115286219cc11a87950b9e052c84647d78fae22bc59d4b5d890e1b1a59dc1190fae1cac339872502e2517a457c72b281d1f5e45787d7281e45e461348af823222bc64588af183a1f5ca06811918f604642a78c8d16a630545ec90070cc6142c17e86110c4e51248ab48af8fae22bca079179187122be2ab8c1d0fae50344578cb317ca30845af8501200e198c17e86110c4e4ec48ab48afa81e2cec33188af0d56310a59dc557281e0454a218b3b0a022d748bcc6ab200f0014621c67928b2052c08a9443286217342e783791f252d76366948f0e5e4ecc8a3835d0da24f7c61a4b3b8aae19e42b68bfd18762dcc49184ff05fa50c49d9835d219a17323ebc1190fae320c3eb9457183a32fc5b28bef05fa2d723ebc119274e3074a068c4302324e9ca068b3b196211e4a0f8c6d187252343eb852b200d2cee8bc861102324e9c60e940d26862cec62b8cb317ca30845af83630a160bf4a2d9156a6871b348bc861102324e9c60e941f286e519c5e58c6f168e0bf49a154378d9a30eca479342a65f3f54163517982324e9c60e940d22f2310e6218c8d16a630545ec86c905fa215c4db51798d9a04649d3940d22f22cec5f28c2116be0bf442b89c8a2f3046408a947d0ce6050c9d39443281a507c8bc84ff291a2f2c5a388e905fa50c499793b2a2f31b34a479465181130763198c1d0ada506260ecc1d18c2046460e8c47183a315ca069483183a04649d38c0909fe1b34a1b941f168e2f2c62689a905fa15cc0db925a983b520c08c841928fa050ca1b917919061064a2b8119274e5034a458c1d16b62f8c1b1948905fa5212a45c41928ae11e4613836329123fec90f83f917d60bf45b0548989da141c4dd5179a906106408c943728fa050c9d39489292645e460a5437822a0464a3e81490296510ca1b948b2922008ca1ace01286945e6a4a917918ed5256279850d1355524ea4481190832520ca3e8143274e5034a4694930cc219a45995493a81a520c08c8419274e51f40a19489291a1b34a479464a9230e447c985d0a91f2f0c17e8b36a917121ca455435a88600cca1a80d1062a0bd2a32d465107e3fe4a30548d88f21b3420c836309fe124c7fd87e3283e0fe44238bfb05fa2dc2a44c11918f65224610548b8dbe50dc363548988322cec08c9483274e0d8c27f9485290f2f9417e8b5ea90b1b34a06919ea907046439482ef29031c1438586df0a3d401e1b184ff200e2162a32d465187151fe23d85731fcd51f6a2793f31faa007401883910ba151ee68c9479859a0bd2a3bd1b10186065c94651b185f646c417b54758d861522a39cc6128c232a224bc35d092d51c63868ccea8bf0bec17b829928bd46562cd946a8f2b19cc8ca42358c6a19cca2c41cf853e083200ac1cf002a1e5411a546f83aa509aa36c59b0ba151ae1d6935ea8d319cc9b653c98ce617529d3d3a72791519e23c83f90faf13fc1b1849308461f5c3f0546589fe0d8c9d94fe19fc24002621cc430cd219845a74c439886198c59c5463a28631bc1fc8ccea8c311e47c1545fa622091ca2ec01d00620e42a2dc6b9243d5166a278fd50b9d4d0e9d3940d283e4d0aa29c59b239d4d0e40f8b5d105e4d0aa06c70d2819)) (q (ReplayFast.packedGroup 6 0x3fb419f54618dc61b1c6cdc5a51b35511e9fc8032a88711fc0a793f523d950660a782f6a75b14244a9539989fa274a21ec11927324eb421e8c83280f14244e950078daa401a9ccc43d197a04649cc870f0a524eb421e945f16ca501c5f79085175a1b548038af2a80f197c36582fd103e20bc37994038c422bca9ccc43d28064e6465e5403887a32a40a78485014a4fd67ea82f722ea4e3c16882c6a7334eb421e8b6519361b4c9cc8af2a7a701441c993b1806207ea9d6c43d086632fa9d5c82f0fba48da9ccc65f03c64fd2803c5950cbe401a427c84f0b6d4e3e0a7938f23e90296a21814f1faa4fcc17d8d1901494e3e2bd91b0a3db11fca1b443d823210f28a4c65f27513fee3108ae4969f13d48a4481b8c5e4e3a21ec23523da2d3c40d9419087a3fea8f6c65f28053fee8428ffb1962501c37889da9ff742142ca8ffb28ee2d7c5d386d51f12078c5744ffb8a0218849d58ffb29162b4221ec43d10352d3e40d9419169e322c5a99085136e2e6c28786d527324ea40f18adca00f18849d6481ba83208d440d91ed25b2503436493d3200e2dc45fd940313b6307458150078a025034364865f0e5e4ec43ef861f0c42518c803846b158d4f4e8f6948708f24f4c17e908d2877188454a53d388f24f4c846541d862a0a8414e8608a3db2f643648b4f281a4b645a989b7183a2b7240dd419029e0bdc181881b16e22fec17e89db267a4a9a40dc65f283250ec2ab85011036053c9f98fd505f60bdc16382d1242647b423a867f211a1844309862128c22bfa40dc14f05f608cc2b39419236250448be854708ea0fdc24a87e10fc6206c41b9145283950ee0a782f706062f645a982fd136e4e649535419846a10cca0c8cc8814b053c17d81dd00620bdc185856723ea12142bc8549288e029420854198866506465f52a18f321eaa842d08525415066a44943b087a10cca0c545b890e16949ec5419999e32cc4ee945b291631ba21ec14f0ace0bdc17d8fd5058e0ca4a0c832b02fa10f47c7543ba91210cc5b9843316de1b2ca1d548d890e4742a1dc55728e22ff44ee8c1d16092dbe333865f16dd4a868e1830705d2346495086e72875522e39590e4a91310cc6465485a66e2162a41c7b50e8951de23c908c909f2034427547383c2388aa31c369093551868ba82fb0d8a3464303508d8a02155c846524b8b2a492aa2cc1e3247b48f4379542f8c26188457653f58c424ea25a7c6670cbe2d3a9d4c6ed247b3e1c91e52a38a1213bc4dd5223a4461bb2711c2f1058d2d6e36e862d24dd215e1b38c088fef4cdc711457786d20d9c5ff4497a66e47ca219c497046a32dc2198497197912ee39387028867513c25d8433092e046442b8b6516b64e9c32f8ca9190651f42bb89a317fe0d9c28393b28aef1c3495140bd817a1fdc2bb538f875a1822950d3f505c147e617586311f4d2d6e5b282fd17dd12eea27843316b61ca424b82ef097604640b881690e4a0cfc3538fa909d232a46308ffb19054216016942e96b710cc3658497289e4a8439187210a9a15ac9c78b5b27521fd484286e123f14216a308143236242147ea80d50186035c36e82c70d261bdc16186b2a5430464a278433092e08d45ad92a128c52d6e5ad8b3d28b22d2aa31c4970866513c9c793a70d964ea43fa839928c2050ca3b82f6a8c351cc641538fa71e2f42950c6e125420bac1899085058e052c0269462a8bf32a42a88c82a8b32d544b284f11ff54e3e5ee938f09e225fa9c7cbe31ff62f12219c14f097610ca96cc5570a9e31ea652c6312165215e36f872905de12ec937816924cd125e24b872905de12ec0b8816921e60cfa24bc2350866513c24b8b3f28b11f5e5fa82fd16d5125e11a944f167e10cca06945f194a1f5c08c854f0d96401c42b89db136e51f424b48578232215ca308b7090af04642a786cb05fa51f442b8c39182a4a8e1fc92d8a4ab1c9c37082eb271d483e2a784f7241e3dca3ebc6cb254649544ed896b0fae270a92ac54f0d9606dca41857309ee496c2c582fd0ffa2dc43f79254a907153c3658b59183a2b92951c54f189a2d1c4d4857325453296a2f86cb046a513c59f843319494a8e0db84f725453296a068ca516be272460e8ae8a8fb1b7c28c8ff2a8bf513c219945ea8cb01348545463825a42a41725461a8b62d4aa2fc11917962f945fd898917b2516e2818ffaa8b3503408c8c870d9a4842a27c56d273d513628c8708a3db0bec8ba823308ea47b432154498ffa163aa1fc11918f54e7e33a83988c871654321521197ea27545b58cad273e2be28bad21127e510ce2199174a86f159c0a7917d0a9250449775175829e0bec7ea9175058e504417591b0a86b1c347de92928f3b1e744084433829e10cc7ea943185d60b1a219c7270ace1c942b3814f05ee46c4a0881970a8e10cc0be539f8a9e30729aac1ff0bc14d0622d857e88cb11949a0532f8fe6190298cc499266e4a4a984c121027d4b0e1fc84228f97145c7fb43d3901e1f2c1e952a385fa496a7fdc3f906d221647fd87e10286206c9cf82fa96873f0c1c947d788f61f5a59fcb3f168545e65cc89af024231ca3f4c47b0fd142169f982fb005a45e23f4c5730fd24212403cff9100d4a1619a83b8a3f3043c0b893f305f645e6018848f24253d56365935498870da49e14c1789c2138c22f858293b3) (q (ReplayFast.packedGroup 6 0x173a98bc0c5262d43fe33990ff0ba950a62d09428aa2300cc0a582f696bb1b9c5ae550f9d72368c10c8eeeaa1b05a4a84c2f7032e46c261ec50f18790e761ce8ca2a9f31a1c32a531f8dc64c7aa7ad5090b3e173aa61c093012a0beaa14c67329f137666ec80a4a1df02fc06494289deb530c641855d18c137669a290ef0ce61c942ce810f022a37642e785cd03e23a7c34f91829d3f025ca7a4dd9a1de43326eac583121e50426e4cdc91dea37641278ea69b93372412582531ba937266e4824d1d3d3c5e75b8ded04a63c5aa85d0af2996151a161c0bf01960b0aa84c5d5022a0e42a83c6090a0e3ee2a52c6250c322bfa0a6c14d294954162429298a88b141ca2251ef81b247baa7dc28f052a1952877d0ef02da102417b8197209501160228082a72b0b1479e52b581864e52878d2b5299d43be87884090ada15ac39080a50b3a43bc92694fb022a0b1c0418171021e149c17b82fb012a4864a8282c9062611cc06094e9181604b4a6d5505a91e11caa81c19b025953ee052859d0ce653ec16295018ada15ac2e994b102e253fe16882f6a9fb01442e654fb88120bc2926c6730c4e493256ccad90a021414a59cc230c362af29b6c2ab046143c6204856d21e140fe06a903ea1e303f487851ef818e0b0a204c1190e5619cc3928177081143be344845123053c5619482f69dcf03148774409a6da07d4204469d9dce367410e8f14881302942ce856d0ace4db439586730a4e102486b91830d0e1a24162817106760cfc5b3830b22820b0434e904d23d2462ca5944098ada159c39582c5021e0cec19f830906160b04204802501a6103a204c0971f2610248f7536d8e5619cc9b68724a9eb0d2c019537b88a2103a9b6cc930ce653cc2b685670ce64db416380a5022a0ba42ce937b0a4e05c42e98fc306960d2417b86e923064174a7a5467991a519c65f54f9803a00c49bd54f7809e0e42a7ad14109bd53ce15e8276a9e31a6c8c14c93992619cc0bd916aa9df07fc5635467999e30ec6379467196553b61ab840ea9d70b9417081a1025953a694c9147a982451aa20c2fd2881539e6bd8f03043a3b42a72c29d041d4bbe9778548a0ab0a84349445f88be0eca007ce8b1b463c6471c800f1ddd324e82a8c9301224d14a2f50558ce641542e985a1192602449a294d3822a534aa6ec6c92655210642082de9927324c33990550b3e1734a6e94e38ada4332a70c52709bd537600f91a49927537405480911926168408794dfa68a00ca873c3bf1b29324e339905521cd31e621e8c9318f1537682a86730b3e439a82ac11920a9464e3439182a0ab464c82a54db9c4e35ec7818ed1001e39ca8c9c04b015a0e4433994db0b3e464aa67d4cf0d65536e02580ad072217241638fc302de0bdc16882f0a8bf043c7c954338cd2097a751cc350c362b1a712ce251a8e3a8c74a542da86650b296cd2d928bd5366172810b82161b1aa6bcadd10b22ba2a6ac5cf0b3e1684a69c10f00654906364943d248141560259054a9a3133c26186c6a96b2d945af857316b1389671294b4a99f115c2394ec588aa11ca6b7cd6f1d8a08a46ae4d6f843e08846b74f1d9b4e38f47478f1d001e3bc2a66c29f041d532e22a858483a30a2c0e854c98ab2163aa63c61b160553167698d7d1e0a38a40078e74a987155c2ac8c46a8cf1984a334e258446085c6aa4bdf92223894484498797be261a783cd7f1e0e087476a54c18dce4c7aa5dd451297552fe8a085830afa068c02954bd83ea09daa5dcc3b191a13fc65f4f1f9e3e3c0c18c8e72a9732724a5bc573138552d675f8ea31acd000e02d8002a9671ba436354b1809e445aa57c129232152b608386c6a95706642c254a1a9423afc1108d66a24f15b489354a99246227c30d8918a94f513c1cc8567081d52962468544a9471b4c3688c9ea943087c1148d54a81f08fc8cd94550b3a19c411f8655281e1a8494154558b3a19c411f86550cb21174207834b21cf07d42e94bd78612439a4c3c98717ad2f7e5ef84ef17be14244bd4bdf979a13f44bc498797be13c44c35451a8aa5142a4fc511136d26aea4f94a10a0a14444d554a1a93e3054284898ea93f13bc27c8c1496932d24277850912c52d265a484fd12c110b62168724a93b0d9ca1a45078dc6181a276d49d0a0e266c27689c28a0f141c2788c1aa93b305463b84fb136d526e8a882f496af2d445ab84f112d15266271910109b9525e2ca9290a92308cca485495829e1522a49c6c3095d52461fb8646a91f03140618314a9130d241da46418b2a1902a43c6e50c0d510e3868c8a97b711e423b8bdaa7570d7443247d786d21f5a24bc49710b13f667ec8eaea10b078c5824ff18aa211dc36d81211fe11e763ce825e8faf0d9c603443d88f211ec63a4235939613f464b40a5846a10f465b8235087a331c08c80a4886713d4a4340a5887a08d4a4487d7210a10f411a8bb308661b5411a843d0fae4eac05293f5990e32b437889d4a75708d421e8433193a321c4ea9211a7563e023ebc7d7086610f411a93f50e1a2dac33186c924214fd60a7848527e91f5e21e82350fae153ca4794431959523e2ab843d046a321aa43c50f13791f5e219870d087a08d4a4386c90fae207c4178c9d1f022752a44c557190d521e3318b6aa8ef13d463952b18d924ac2219c43d086608d466454638e56) (ReplayFast.packedGroup 6 0x11547da8585256a067cac15609a5ce3ed20afc15f24fd581e17c8fecac0b0bf417f89f8ac07145c2c25601a3460e3aaffc1f1238d236e452866311b557f623e93d8abf70f542e649218e1a2482afcc47709de1252481c6791205058636481af108e1ddc0b049038ad20e1ca8f48e7870244b2472c90311ce153c47249038aa6156448155f78122025487455f5812202543d3532f87f21984997852cabe719c487155f18cfa3e3aaf7c09b084d48b673581351c413a4e1108229044e3a4a684c091012a48b2683c47b0a5d341668395ef1a0a092c68455ef849a093c6a255ed8dc255d26b0c097012a43526a1c4ab0729341e6838d4304a635828b8c67922e157ae33c85ccabd319dc1cc55e78e1a19842b0881eaa9737fcaa58dfaa7df29942ad8ca897c74fbc2ad855517c55796af095e384760bd2af0c03302ae0bdaaefc59d005e08fc8af90d705f611740ab840eabbb025404b90d6913708fc44d80ef84ea03bc05855db858e01349aa55d98602156c40f50879fa20cfa3aad0870ea91fae3de87eaa7834f041d1509da13a554aaebc23f2385575684e8076aba703c421c913aa86b197ca1a55d18daa45824d8cc7f0a1e26c2ae7c5010a122732a5cc68f0d650c16a5c89d2840b0a2416583050409573637282e6ab97168c32a5355847e09140fd46d98db24d52ae4d57f00121aca8dec2eb23794056138901505e9571e81582c6ab8b0b8417281a129b24a6c09655c383c20b1a8ccd1992601570611d82faa18f007486355bf8cf607d498955bd8cf6173aaddc569070e12baacdd4c1006548162319204a823101c95e52e1833e5042763c48529d93a7674e92e11aa13a7674e821d04323aa274ece9d04463b1a68ec05500ae016c68e4d29ab36088c69455b988fe560a7f1c6d30ae63f8aadbc04f095d48ee23d923aa9f3168ca7c55b58cf21752ad9c42f008e4692896c47d225956c63439132ab5f025414d95229ecf03dc84f472d889a1cb21b6c039068a10741b68f5981be01d27abc453076d3bae1b288689dd31b342af881e9dbf3b7c7748f570bbe3d9a76fcf591dbe17647754f598bba176c7ac559b806e566aad6c22900f156ae10e8e149117222c09d81351c4d56a6162833eab4f569c09d81351c39569ead48d169c1b569c09d8e0cab5304dc6b655a79a9a04dc68955a58426083c16a901eab4700d404e55a182020492acfc52902b15676126827b055d37ce1a783929a531d841574d0f9a1e34a409a8df2ab37088c0384d9387aa364a1d0c347088a0e82accc03500e5343e09d81371a1d565e36a86d31709263e25b898ea84b1144a125595805e006c337866d0725447e82682f494d303dc88f493f94d224fc0db8a2c9f33068c7cc5593a092098c0ef55918b3618a42e7558f83b20a5c10655038212540aac6c45906a20ee2ac5d58b036e06cc49b558b92f606c45125589ab122fbc4c481b114655626ac48a6f035e274aac4c1b7036625129e0d3c10d015536336954cab0f1c7c13845e38c26178aac2c67704e1560e203913eab03040c097557f853e084aabec1a1026142263449088aaf7039c1588074a33b15cc8ce55799c2e55de39b8916a4b7156c92d544d8dbe513224dc55f093555d617591baa43b1b2c90e86b70d6a4d4aab9c567073151263ee9448a71b4e3424d557188b6103a4b0d57112ca14044b0496996a22d8c2818968aae3143c2848b4a96af2d245ab556f8b46181aab6c48909c555ae17482c6aad30af4395833ca6571b242b082ff2655559e0288e9eaacb19dc8b5556380be0bdc0848032aac3177c2ed8f3298d733143328c6aaabf428422984dcaabb090c11c80a4aab705bc0ac5559a03e0842443c095012209bc443528587724a1401882d50421555e22592c0aaab025414b80daaaa711141a3839eaaa30f5486951058796107488241bb8b0e061c0dd554f82124baa197c32f0e4955362ce86549cc3158c7304e0d826a3832aa5c7011c0555262d1915eaa8f3cbc25c8e26aa8b156440f48bf9c5222fc6be55438dce23f241ec44d039a20f2aa0c64f082116262ac8588aa7f153c2ad8878aa7b0e043ca4fbd9f7a21a2a9dc50b20e6405aa9cc06100be54de36082e4aa6b35542ef8d76aa6719dc39582bd0d6554c637292cca2bf19c48af552f8ce6544e1c09268a5f70bfc97d54f98cd653e2893c0ad224d190632f8640a92b159ca4a46438cbe190a949c65f2525462633c918891df038c477528b8cde4a2a0a6c56702994b1e33d9512a35f158c8d751ff82064b1a42ec03123fd20f62ef883d10b9001e038800704054f1636593c4a4371b2c90d552d8aa61cbaa95c04f1fb60472a94c6d309fa1bb2a93ce831b2a04d47195525a19609daa91c0fb20cd45868b086eea40b0a549025521a3860c1c130833ca1df024c04890eeaa3f024404b8440aa3b024c04b8548a1cf23346c790e71b45546e093951989c6117c2705517824e0b92a8acf691eb60f1c6d0550185a21b1aa7acca1197a15cc65854e38b3e0dec2e654df8baa173c2cf8390a76715449d950ff8a1214144c745ff8bfe1b1a6ecc45108e5324e372860a881310246498dd903ea19cc13b856d21fe0e2c91494e3268a5352204cdd9192619cc0fa827704ea48a42048119058e08eca7a81150d5a043c39282f12a02167ca6f52b18ab24ac2a89c5a103de))))) (q (q (q (ReplayFast.packedGroup 6 0x1372b5fc5930db15af622b8ea8a423157c90856bb870e4f7ab5cc47f264b0134862522d8e564c927c2d22d1ae504ae420812a84bf0c0404d85611f0a097a607c6cb0d9a303ab5bc6692bb138262ce84091b5f0dfc3ca4d43809e350a4b4ce0912d236bab5ac59b27b15ace271810329315ac6109829d05e95abe12281dead5b18ccb5456ab85c60b9414e962aad5319cc2e756a79cb6384c09a8d54ad4b0a7410a56a3ab1e0bd417d829d033a0c52b50c2ef058d5a7e2518724ac5319b424084831f261294b14569d88fa12bc0278393005e0d3c1a484dd09c6068c94d812aad3719b4b1456998e520bbc9325697a8961b14ac1473180b61cc29d4c4f527515a5627a8916ad27068c2c2569189d658e2b47cc3b184e13d460d568da16e4352b45c219044e3b72b44c4c92a05215e24c836910ad5a1e39591aaad0b04d409b8d0cad075a0c0be814f22815a0e2b39140a93b197ca4e56818b3a512c33c9629251601241329206ab6b17bcabf519f86fe56d27a6c30105fe2c7270dc6cd233d2b5e7a68ad71599382604c89691c12094c70d567f866a0ec2b3ec01d005a047287ac0c521e959ee016803128ba45c41ca4ad795ae3d341b18abeacf304540878d9aacef013c86c4f4d9e9a2b5ab3ac635238d3c4631a85ce8fd7112c25c83a48a27112c2c384b3073e1fac289436f844e16cc03b8f1106dd106e20d88488efb0f2c0dd877d2c4d479e22391e6ace7011c0be567180aa087413e902eacdf1cbc35d85b4a6330da498c533f820e4cfab36c75320aa0bd2a23d1d1288d59ae3939020acd319943308cc6a50f19841b28615084e4a1c9495667a2ce07d4b215665820a0562b31cdc7083a39fab30c04726e1597e082819302b1597607680b1808e02c2b2dc335076959669298836acaf2b1c3108c2ea513198430f83650b2a4a2477552f5891a122c7c94e59ab12071473944318cb209d422e84308fd32e346138c1b0fd23082728c66f25e9393e28091569a63393c7288d3104323962728c223042e34ba727ce511a5a08747274731ac22113439849438cee250a041c02d003607ea021c04301051e763ce85b6acab394c2d98e7aaca7459c2e856518ce208fc13a564f86b21052b26c569273d3a6e319866b22b2014487d4d4f9d3608846a752c58cd656c4a7c84e5258955263439548a1bb1a2c86e564b86d221a2b24c6bb1f11573e026956aa6830b1c8c781f3024e00ca976c1af063e1ecc2b0871ca54b06bc95252a38de604f43b38836a41f18840f18667055616dc42788110f661e443c6813b0461376e1d692c89b973084638c46b18ad26d62cd94e928d1223644689b50a12143c63849b1ab9e26c2127c573241d092e1278ddb1b96092c6eb4c758e3e0ce24dac88d193222342818c749347268c4e889b509d627024d3c19f2681268e4d192a31359268e28092ec933b26744d18501134d591e36182e2ac5f03541075325857a0ce266bccd719b24c926f9c66b230637cc3294db180c258ba445c88b1b61591623e95baa6fb0c04334937ca6ff0c04334809b0ac24dfab21c67b0ba5590677782cb1c7158fe3179532ac7b188456f563b89de58e623b83690aba124ab1bc61f0b7958d617e93c4a807500c65b56338ce208fc32c563185a20cac18a544b880e43f2653c66f0cfa0292640cca728963202aadc7210e3e1104903c0f1015d3bde36082e09d530a849034ea1820a556a127cea11dee093c7544ea184a609347504401880219bc899562f83a64752b16c349076114d629a8158a5ab0a3c96a562ba03e083a3e6c7cd0f3d58a62ce85d2a51b0d24946520b830e482a301c3cd12950a5607e82948bff17ec30186c68bf317e42ff53ed87ba4342833d3ed27f10a5614a9066ac4f039409d807280f340e403c5621834a5882b12c461077104ce0d0813283a311240e85623830a09fc401562188ae16128eacfc323a9587e0d1812ca06f065c45945eb842e17ac2ef87c5206e4afaa12c429284917ae2ef8343089a0e922f2c5eb0bc94a361ec8d68928719d4946493b926a24ec2808942ac3b0b1cb0dc04d023958663338665168d4d96284850f18f9204e9b288130bc5585e11482231d71585626584c10d8d36c67398d33027237ea2f1c5930bc536b654a861b16d925a64b4824f049636c24b4cdad049a382a4b0c96112d1584e37384e0a5ff4bfc6ba56118686472ab04c44f1005581e0288396a44b037c9124f5188923d423b2c2ff0ab61d92b01c15505ed55d636e956f8d0e55baa50c011073d3ab66a38ead1daa08646bf4d47a942088410d8d46a9433a541138d54a5b70024ac794f89f6b0bec0ce82f49e0f52847834e939cd24b6c69e4d53858a1c126a2cd531d2525266a289489d3b3a7472782211a593a76113821b1a5d354e393866b1f6a1c0c6a9851f097e1c1422a93451d3a1acc19392e12c0d3a763358fb50e4e1c943518e9d0a6a1b1c32682fa9d3b3e6c8a0833c9d271154393866b0e4a3ed4aba92e10b0614d48d84d459a8a06dc0d889e29a8b2ab40d789ea9293254c4a481b3125135062c1923f01b5089674e82251d26350474e82251d263512adcc20f05cd354e33587272c12115438185172c0615f495a819f2b71089674e8225044e086c6a94d41843e3502b07c66904b958365e3809b1459582e33594fb0d161aca7dac6df0d86) (ReplayFast.packedGroup 6 0x21fc43d84e90ae2248c47b88c286570cac39248f78daa5b3447948f18cea45aa43dc05f00ba21ec436891111ee143c28188f091ef23dc46a88c29103017c02e887a90ff034402f805d05d24b3437392d110f7222c4364871910221c443d8875200e21fa6c3c56120f123de030805f00ba0b1469895a71f7a383246ac0d100be0174198832711aa0b1447b8d1f0596361a708c05f00ba384468f557782ee3b8a987c617259538762788e1691a31ecca2040d1a61e21b444f88d1019e0304030805d122207240db80d10d5e34c2708c06100be56ac70e4d05843238424b4cd051b9204e44b4530fa61e227c06788b32aee0344030805d2e5f3a7472b971f9a7a0864731557791a221b40db8910aa5b0b14112530f90da227c46880cf0182018402e8911039206dc74940d1858a0342968c1190a414666294840ea0735c7c43a4fbd80c201741118f3f842e356a6fdc70f2a59330681c95a091f719948cc48b789de55dc2af972e838319942c98fbc81a321b40e080d111e521de031806100be1a148c840d180ba3cfc468805f111624440db855709d203448b4858e81a3034449141c1819e030443b8119038121de9a280d111a2034c067805f00ba222c9688515023224440db8dfb10ee23ec25c8585117d21de02f8911036e37ec02e888b09d24b4403096a701a64c3c45b82df259a0c0c3679001223a20e445f87b309720c7c17f8876916f33048008837100222dc43a84b920314c3e09082cb10ee0bfc98740d19c02234406880cf0182018402f805d062a2444461886d039206dcb538f85059637eab99d35505e95cc672886c522fd5cbe2778e16ae5b088c6ad572bae265ca612282faa2af11fc7bf4cc18da61b5445b4c338ab6455a57ecafd2e5233043118c32ae53187430b8c2c95fb2b1457b861515f95c9e233846f1a8146d631b83810a361c0c38f872123695c96ae481ff1abd5c8e30b8f70ae431c0c36085d0a2e71b04361851b22e55c7e2af95f8a847508c990571d8b42074c2e7530d81264c32b8dc4591d8e3ee2b8cc395072219e49894db98112023c6dc453b8a76116ca765717a3fa268ab72c6cb0d9a3212acdc6d32dc92d76375888c93472d74acd488d911a268a216c42b08592f3e23d8bcea7531b4c9d457158d8e5c4e246848b00655c461ab91d0ae1f13bc2808ade8b1b16343df570d9d223a142ef8e62ae1712947d7443f887e44eab84d63308ba457a9e8c55927a108f633885ab047a195203cc13900f15c1e09c8e8c824b04e472f407980f20492b82c23f0f4d41e63649078aa831174aa04fad9f5a141a000c27d01ce0004abd42b181ce08a41589134ae0715cc60d4a7594ea27c430989ec94eb185c3108a74addf5bbc7d6556180ae016470c4f419e82558476a5701991a140c65f52e987824ba2b7fc08d04f64162aeac4b1285a309427b8998a5d3437c01c95d4a1374ba484d9552addb19ec31a96ed258e4a02b7ec23f2a9945ee97d855b22f51e7617e86670556078c3ce4f838aba0da49b7964a900f201c7c14b69adfa31943348b68adfb199c3328b4496df2dbc5b4866319895beeadd86c5231150d63659434a7ef14349fb56f98a02219ab7bc6d10c361bba9f4ca6f0a02296a9ddd3e914e53d2630f8f4927755bd651d861b13c95bce22e840eade3083c90c829104dd5bb6b7685ccaddf117c8fe56eda2ce07dc2ea55fb87ba57ea821c6e72086463a917c0df245d3f362ad8fcc90271b4440956eb94b6156c6414c3d8a1230f25f5cfa307e9273e32f8c6c850b0a241428ebc928325045f58a6b035e273ab74c9311eeb287c0db8a38842b3dd410a829f2a995b9e1f1858123f95b9636a8ba2adc715a487656e18da632529d7c665275d5af607d96bc8efb00e43be53bb8aae4eeaacec0e32b3948ee2a9923a8bc71b442f155ad81ce56b2b6fc1990391482610e9208a5d3111497456d987b65b62b6ec67d1ffd3c463398f10a01b099480655758c5a55d2accc0df2b315b6e15e95849eb300d47ac55578966555aaaac0612aa953ce33b94f2a2c7158c8b1565d82ea5972b2fc1692cbd43ee33690faab6319acad8485d805621727f8c4f11fe1375622d8dd4a94f4b7ca5354bf88c652fa621c65f1885456e364915aa70b1c9c9c253c38cbe4f0a8a5c2fd229510963328424a69715ac9a54237889a08da0e8c05903a143fe27790fea577167c95d53518c3e4d42b6cc453108558461ea90ceab4711648d48fb9098217fc41d9444934f14fc4d3500f809a403aad0c1892b41343612695a28f43356c6a68d0d0f4235b29d9c19d23b914d60cf810502e214d27dbc53f1f6d0a6e14d864f22a14cee1df96108d0b1b0c172419183221a1298dc6c12cb54a4614e8212a08b0d248224941928206c40db8a2e928325044c251998ab20da4280919899df143c98a90188fff142c2c487fd0ffe2024418933b2521106e42393b30fea106c2964cd1a6361bca1f9ccd119de0fcc676476583661d92b4ec5172d395b5e36f85170e055b5633b902cada704849515073a0e6245a775c56b22590f4e775836507a55b4636e932725924c4c14f9238845f186c0ff822ead9f1b4c28096cd8aae3f82938c63124e15b2e22a80c30b094ee600693b90f195b26204863aad8f06dc2819260ad8b08240ef56c3820604b29d7c55d275d5b061d686e308fa)) (q (ReplayFast.packedGroup 6 0xe2c34c90fa8d773054099870d187219ac3878c210e26309c35d84852316306c308863309d6018c61d46bb8e1e308435d8567147e30243868c39026616743ba853921ae464cb19824305e62cdc43c86c7013633743e99159278e1b7c44e8b8d23921f423e9d4bb0a4e338a3e8ccd30596336a3bacc150e1a30e4099859d0cd61c4c3e8870f18421aec2b38a3f18121c3461c81330b3a460cb19854b0d122cdc04d887905ee1b1c88e86df098e52ec67146bb982a04cc3868c390cd61c3c61087130d7612148c58c1b0c66461461d46bb82661c3461c866b181230542ce87130d761dd43e8d1a30c2218cc61d94bb00c51dd63878c21029e28fc0a181330e1a30e4335916b178630542ce87130a8658cc2b88b370732309ca5d81b3229646dc93046bb82661c3461c866b22d62f0c2ce870f18421ad42a491a30c2218cc5638c3b0dde20e43d99187166e4604a2041338e1a30e43878c2111c604cc23f83fd0fa21f4c17a800502661c3c61086bb0e1a30e420687d102ae238c122811b00651aee3878c210fa2053c3868c390fa604cc8b19155166e56c461a8571147e050c60485630cd645ac5e1847f185e1c4c35a86bb0732309c61d81b32296184c3ba8fdf101613a48bb88688fa71c3c61081330ac61c3461c866b22d62f0c617871506060bcc1cc94f9184e30ec61a8613254e266a3e8c2f70e1e30843868c3902660bec2bace61034a158c23f8549081619ac8b582430ca24474a828314826700143868c390e1e308447181330aea1b142428e510d121f440aa846f21b91f463878c210e1a30e420385650a8e1d5e88e82f68aeb238c3878c210e1a30e409983fd800a560c0aa917f080e1594335846f2e4e4374121865685070014ac1917f080e19ac179865708de3ec2099cc2f071e04cc60a8c0906d21c3461c886d0e1e50646104133982a1c3c6108133090a306c61384eb0a3e21c2099cc15185e30243868c390e261af435d813305063514308964b101e1f8c42b413390fe0e3c60a8c2f18120da43868c390e1e30844408c27026614e414183fd003a15d432882fa8aeb4f1c2ba86dd0d8d15d65c68c352d4a53bc67a43fd947e30243868c39230e2cdc05b809b19bd0a0e60a8c2f18120da43868c39187652ec438883d0a3a30d42d193d88267001467f870d187219ac3878c2111c2238c46e95b10a9633ec0ab815505e6111cb46865719ee007c84492b901ba33e41a383fd0fa21f4c82b9553096212e42ba8ce90eae04cc16c828319e922063868c390cd61c3c610854505e60e64a7c8c3b297620f461a487f8e1a30e4335870f184255cca5d852710e121ee12282f490f302dc93e80492d3521b68aa8a3f10da2cda43ac463216121c66178c1518120e3c1b48cfc90db026c05a8cde90d71c4c388871520061ecc8ad48638dc61492430c005029e45f408a972a90b7186c9a147d798261f5c616483d8e221aec9bb8613253d20b619686c68db306cc4c9432d800a42da067c115019d042eb2593372c71034e1b48bba81a3159485240cf800a466c8be823b2e250306166958e80c30ddc811405f865a40da02ec00529a500961049486802f042c096400581a2005c177800511be005c70086d9002e216c06880170e52499406980cf17be161406880170e524994938886101a6033c060806100be017401292e32d4e070c2b38169294e151a36cd345105a1b64436482d802e380446146d98242005c06892711232227c030805f25ad1a161a1836a8aff0d0c41e43e989fa5b4a031c6b50d7a488a00bc017113d0086390833e802f4d14436857f07d224440109695106e200441787dd09ea12c400b868500c6148436c88b9116a159c81c46d980be048471388d51c21018e2a689110ad6158c03188788d0b5a5441b8801105a1f9c27a857308f640647f396cf10ea15ac45a457f87d212c401080171222034c067805f10d6230427b81210d0a241c2bf85731c6e12a429046858ac6159c46543e99246008400b854d122221b447e88c30a1e1b547c8882f106e1f7440083e90ae247a428a88f32df224242b3806311050fa6287854d1fc1018e0d8858e8043034417492cd2a86248c02f80d105d20184a9c8685253254c400b891109ea033c060891929524a7441787dd237e23cc2b584a9095a070c431401780c6008448880cf0182005c30883e9225a21c21f4c063002e00841f480cf01823b04440401780c61b64030805d002e3ab236cc6d901a121c608c81c307da218e02f805d111646bc435886110c654fc27a8fe28d4f3adc6d082191dd9018e06882e9058a018c0108911019e0304030805d0e5618d48b5924723561a9c08c81c310e234c40d8886c90ef3d1c78e8ef1059638f236cc72b24ad018e030805d2a5a0344354910c804743cc112401781a21cac00b8023248e07ea010c021112621b447989230db221ec48885570a1e06a4461806322d2162a031c0d100c2017c2b8806310ee1b9c19482e680c70344031805f0a4223f4174954690f724442ab89230a1e1b640d496591ef1214e8d580a48db321fc43d852109d22444031806110da23dc7878923118623cc42986d90cfe4d3448c81ff07da018c030805f00ba357c70c81352e19214e308885329511b667bc8835102a20bc2ab87dd00c6017c7de86d912321b8c9c084e69f7b1afc24a48f79222) (q (ReplayFast.packedGroup 6 0x496e2b9925aa8bf143c8008837100206dca23c55b0b1d272e4e58501135d50ee3329544a4b70bfc92d4bf197e2186c55754238062007c0fd54038e56115c351847127cb001419e4c3f8ac230fa302c605278b4e649e24cb5996a2baa9ecc47d09cd4f1657c861b19854ece8ff82dea733184c9a8c62115fd32d630d8cb49853145423e912d0b02478255fd4030a1e4b5a1c5d35107164d446148abe98eb1cac63a86b2a6ef0ba4ab5946505c14d7e174922ca697434487353498e56530c30888c12972036a9a2c8c106794d0e5398b6b0136319a9a0c5570aba2b2a99fc30f26530c3497152d792b618844ea491788fe1b1a302d4c30c0a1a5c34f89170dca4ca4b4f86c68c0b530c95486e5122e4cdc1048611267e4b5c302533fa9861b9499b82090752481299bd4c30c22181c994c5a725ad4c8644f91cea63b0bfcaf352e388d24b8a976c3a9091e17fa930cadd0c42321a5f5cbeb1926188463ed47718f9324e56984f515a92fae9c184ef0a0258f248bd2a908d24aa45f5820b122e530c23892e101b52fae48b8beb223a1b94b4982e697d7184495494c3075a1824347926125c5245e9548469255211c437592ed0a42530c98e89170416036c37294c30c224c0436382f72c060434247801f07520d345f54917a63a4aa423586e50c22181c649869f0d2e0ea436386eb25da223448b87250ace3eba98ed4c325da4aa423585a50b4e1bac446805d122d4c061889300a61b055418982f6a6030c4c06d52eda5da4aa297ad43b16d54bb623483ad263a530ca4692ed041200cc97a8687253e0b3417a8d190cee07cc02386a304ed4bb61d694c30c221824649868f25d94bd610583ad298618449af92ed8d8a52bc971c47101b5217600f885ca4b3540c17b49179ff6496448b8621105e2b7456887dd2c753fee7fd8c9ca5af1694902c11b24094b462c28c01833e1522435cc0110d630aa441c88305ed4b3636284d10c094aa6b2b86250c3e2be294fc1152c393006435866118014a0639187210d6549862bd94bea4b32754643921114e548f691e8c9b0a1e270a91ec4f5273148ee229967e90e3153c4385223ac3a59f490fc1271fbd097e334825ea40b044c01951e9860e0cea8eec2f72a060b9a8eac209192547267d88e00998f1c3466351b782060b928d1d4d929d5464e17f8ee8a30b38b49ec5181820a0472030c89f00c14566202955a946f368ca87961720f63c6242bc85722b228da8bfca3b06022cc28bec40d2c6545de2b59110a2e3246417a5169822a461c0a5887ea2cf053ca0c80cf22bf06948d8515b83e600ca8acc8570ab630328a5c3012789451e056856d02f9447eac79506a21b1f74433486d90da44ca3f9c7f32475437699682e6a16f026c66b50a5866a20ea851c667183942860f1906a90a75b5442950898ab641e2429c56b10a541ceb328fd490e313d44384c298c3630a23f6c7ed0a65413e23e8e1ca09b1c8c13b50378942044c81b5039ab8648f281bcd9b0d8d28d651a85610ab62ffa51aca390ab228d280ccd71063234f2807ce0d201e394c09c8df4a01f38346965003827204d473382231ca53fb6ad38e669fcf4f948b14fe381361e727f0c1e3001a0aac40887912e450016002930c9fbf0014b8b4fbd800a5c527d8c0052e25268e00289a29f2b0014a114f93800a403a7bec0052dd93dde00296289e8f0014b5e4f1d800a4eca787c0052d193b060029652936b00144da4ea9800a4bd274fc0052ccd38f6002967a9c6f00149a04e2d800a4cfa6cdc0051b35387600294609c230014b3c4e01800a511a6a2c00521b93506002904e99ff00148ea4cfd800a559a14ac005052933ee0028ea899f30014af24cf7800a578267ac00522cd33a60028d4099cb00149904ce3800a447a670c0052b5d337e002952299bb0014aaf4cd5800a4812669c0052a2130b600294d497bf001474f4bd7800a451a5c6c00528bd248e00294e8923300145eb4911800a4d22232c00508c924260029462920f00148b848fd800a4d2a47bc0051c5923ce002928091bf0014826485d800a217246ec00523b91d46002875091ab001485048cb800a3ec2461c005214523060028fec917300147c948b5800a3e5206dc00501b500ce0028032913f00147bb489d800a3df2449c2ff035e0c92441d50305c5220617f92ec90ff0cb48af48718ae641ca407d605143e0c0458a47e3901e1f8c70e486d9f72183a435c6650cbe3012434c1e1111d215e2af8557147120f6167957c9043487c35c94388fa719d47ff47d18aba0da447d86b70d7249644344775a75e4c020c5c50903151db6333865f16651aee33e80ad04e915d636a9078871718843098ac083174ebc9944133800a1c3c38688e3184230e433581330b3a034435d92a90316055c1c5840d0066091417a80050e1a30e4099870f1842062c0ab88e301a21aec2b1859d0cd64aa41c5840d00660914aa6868b029e28fc0aa916b17860c0c18a83992a0a309cb47886b18750e2e00281570b3a19ac95490d72306091401992e70d32538a0c5c2fb000a1c3c610870d1872238c09980d10d76158c23f8549081610342ce866b25521b1c7e29187166e3024122864f0aea54440198a3f10f203fc04d8cd519ca3374670844d051a1a0c0c58821028f1db40a340d1800a167420390fd1ca209141fe971301a2) (ReplayFast.packedGroup 6 0x13841eb84e6948f291c5294c7da70631f245bc0a5116d4bd64798794a4d34d74a1283f4987f230419c4a53987e294a45bc8b70c3249a497a4bf1996e143c4ea4b1f8d26415406a933c9407280c58f8a2a95632fc43098621156149a6a6186110ce654f4a7194be916f4d0445b4dadac7a278c17e89de916f22dc30c952d299a156c2358dac940b49a450282fd145949a617f8301164149060ab93f29b5b54b492083011b594906a0f8605287a490493494c72a8941ce83982c693974d944e55341916e4eb299ec72b03864d1297ac8b7278945fe017801f023932d6a178cb49bb71b8c1d6851518ff11f4b594c31834a068426f48b7814a22da5d8c1bd06792e5e2358618942328442ad85611721284e9ce8b970ab6284a45bc619116e2ec4a97846b279e18844f3d3d11596156c4f34bb1916e18642358a40948f157c2ae8a4696230bfc58848b7916e18649ef83850ce651a40f8952318fd2c4617e8a0a8323113c0c84b0f97622c3c32f8b109763198c3338bb097132e241634abf8d1e18224f6c50914a122de9dd8c310c3211ac59f88b713da1b5455f943898630c0497a4c0581aa091c57d4b898106586a57dc30b05e927b630289ec942328442ac8a1694d750245354ad98e1a2eda55bc70d14f52a3e3718dda93db2a8c3108bb2916f1c3499e8cc68c3322dc37596290c3227b445b8a8f02661b24b7a8c05156e52cc56c861b15065adc4178f9129b12b6645b8619296630144f68ab72dea04cc54786c916625adc4178f91132d2b0e0d9878c93db181445b8a8f0c3251dc4f68afb0da2186c42b813315065bd45618ad90602551a57dc85702662e24a10917f1846304436a85012871186645b8a8f0c321bacb144a8f8c0a1baca6186110cee0e2c0fa92c7259e56f49e4859f009e4814a6f94d505e127b633a8611070e4f2408993408c33186431288b715f62a3c18089ec95f730c436a88b715f530c630c8625116e5962561c8b71586186c61852698d924004934882e95f71864312948715f62a3c4f6870d273559663028aa0ac5310241c554cfa99e09c2a3bc8b7071530163028a990c362e22076c0ed04e52cce6028b290cc22cca602c6630cd23012954c55b147d30ae0998c27147e576459b476d8eda2cbc3318c2aa1ff19f48754d858786361283bcf2f078e35ea751c105236122de45b92a90c2219cca719469298651da58fc301163d2b8633190769043595c41048b7a5521844adf88b715ba189460a48b7a55258a487f92a91d461bac20488b7101e1894a1448b78c0a4aa4b1493df06ba1bac2048ae10c4a22da570d59b200220bc3ee965315c2595e35e8492aca7157c2ab89ea95c3208470b8a890cc62b82b1ec30105fe2a02a5cc55f0aae29ba45bcc1b116e28fa7a3cd930c113a8e95486112b7e4aa4339916b27be1bac2048ea31e8d526e06a830b29353d1e21a856e9d47181495494690c22530c9ef805103e219cc39594b91ffe0e44751834905ea18243518f472b514e762af939ca97340a4a5c820cac5351a49ef86e300a2166ca6181f11f863392b02c5110a0a26ba346cd9b0c0d0ebe34683af0c1157960fa85d4abc3166ca61861129c61734a0a82092a610de61bc95eaaa734864a9c55c3a95a0472ad7c47d0b364a62ad5c4892a0d559e1c395ea9fbb167c2408fdcaabf3ec42a155478cc650e2aa2c70d199552f633d94bcaa87167ca5f4ef78d821b14b558103025a03540d08ef6aa7f1c345815539841e0a441384c93ae1e324aa98c59b071a4c82a96c9f30c3629daa8dd2c724092ade55b861b18055086618866316614d0630894e32986173436286c11f2549a6386881f2bce508262dd12d0a2a158ca8d84e093f31674a6046058c22181433989f918b654f42d094c31cb3538c9024c5b8c0a27e4a6186112682471c87d81f111e6043c30286112682471c37589f924d2316c2ce94c3124614849d682c51cb14d0630289f90ce64d040fc81f118fe07d4a91c1051fa950a64f982ff156931fea61861118fd4d0630289f908d6530ca14810505ee0bec14c933f86264b8a63ac1272dcd316e33994c30c22573c174956b03e231d462d8c7f91e633d42e64c5ba986040c99f82de98831a249594ac998b631042ab85590c362b2262dcc7f2682157430d8c5aa99b32e430d8af2a7fb083ca6693fca85319cca6186110baa50a447953ad9362186c9d68c7f0a1e253a9d6c5012759546e0d28c169def16841078ef698ff31fc30d8ad4a4d318144fc94c30ce649a4a3483751172166c37294acaa231b94347820b0c0d541e373951a939b24fc0d781b3139953be0d994c88daf4ad436b54cfa6f209caa3bc11311713a8e123828f018a533a4fcd4771d452796b748a1f13f21e344f254e9808601142ea54d9a9b2186c3128996a9b3252c30c8956a9ab1caca3154d39172167c49154bf8b424812a57c573197152a6a998f47245931d6a7294cd242a31d2a53c59f2ddd5296237846701b5521e312861915d93a8ea528ea2a8ef181433994c30c221b949ef94690b360144a5394870c0a19cca3b86112316514aa3bd4a728ee1812a53c60528d2166ca618922a90f538ca0a8209264151de9ef946900a2166c37294c30c220de4a0a8209295a00caa31c43524ad280e17e82ff1405518604d915da2ba059a834d06907e931062ab85591881)))) (q (q (ReplayFast.packedGroup 6 0x2a0636a870d0dd60bc45198c330daa1bb441789e3038a20dc40088350f1e1c345408663060253345de806f162a4f54a6e4b15963e0e1c0f093df045a07fc5f44a81963a2c540d8806f1cee39cca648d33162e3f3c58f49e38e1a1b244f18aad23122a02570c6eb05e22694a6f92cf00022c8437582f10c6a1b54376882f0e1a071473b952315c206bc0d98965135a198c8c94ae18e1a29bc0db89351256155c5705523929218d437582f1172e54bc8ef8fe513992c864d286350dd60bc4a6f92cf0002071473b894916423782619cf4d12ba198c6194de1858e3f540fc9180964318d45cb952f08d607e48ef80b71fca3784b068b20aa374a5c6bd54df8dd626947fd80a4a9b318d420454d59dce084a952c2ff2549269600094d5134a1bac17881c5127a4e3e73b8e731a420fb42935179a056563c17a49a5814a535400094d902322692648c21d1df9269637582f1134a15b423590cd0a4e3cf24d2c6eb05e21b54376883710021d9c41787dd134a4e3c64388671959269608786eb0a4204bc7139179134a57e464854d997ea535600086eb0daa1bb4417880928e6223aa66c55b29b92dde111889294e31b4465a45978b2e2dda525ca4b14e130ce619897ea98f4a5c1e08d7ea97f48a433d8c2c93fb0bfc17e89fc985b045461654a7a452043c7be52cd85fe0bf44fa51898cc6576258fd1891206550a521cb1f148524b64968a0c971b044c08d8b8c930348a433d94e32a3524f649e934f13022f9a66ec0d919b9441606f910482a3009c0a852638b36529a8b4d4c322d12bf637192cc90c3498c43040cfa4c6033a3e8c5010fa10e2e1c58afc8fff187c3ff4d0d81be3432388c6b50e2138f60148e3c920f0de448351958c5646525cbc635172d2a3e3158a8e804b169c01251738c6e45ca1a6c34d2e1552ce07d96de86f3167c1bc4db9811636e2a48c6c92dc9519e6409466a90f0d44ad1443188621952a3bc6cb2cdd40be02a902e82c30bfc0b043218ab60c821b7c6df2d3900de01b836ea633199498c543981ce59c29bec56126f9393e2ab8e4e99bb033466e5105807a44125ebc6c517ad4cbe31496d08e231c44b244e3d803a38f27bbc0e92c4533de2a9932e85f30be467b489b8ce2226a694c0e71a511cb6145872c840b06341024e9f85f2558a621c55d188533e6aee8f76971b48a474f4a6785f233e2515cb8d058d165e35d9491224d0d7e1af85970b6924f6515893d036e299a496ca17036e24b25ddc6d52291289651285090a0a25d2512c9790a222eea4ffc9ff144a13f47a6c92f0602257258dcf4d1451289658d830114493246a6189bd192e32445d0542183620fa24bdc51112f527fe17e82ff125613f44ff46798cf2173a58ccb190602288a510d42114420c0458b542185fa0bfc4fd4b11962228cc1808b26945f50845918301145d508617e82ff140d292e0008a4b0eea295aa04ca7305fe2fd28afc11d005e04149b4915f19f1316609a830498a3314462c53ef911a3cf29e8cfc32777013c1cb4b4382362d0a625c6c71f861294a7b49a5a2f215745c98c4b024226924bdc4f912f5489e91384851c394eb66438557196d23dea6188f6a7374fbc2a7855514dd31762aa9078979f15d45d44b0d93ea156c5864bcd979e2f32397c00106ba0df43978a11279e1b548fd8a6ba81229ac2b08c5ca7230dcc9025381ab3641e2397c6c90e5e41e440586b70da61b542da8ba0a6cb421c2575349875a1b8c63f50258ad20df4812951f210f1204902407d80fa0fd27d2cfa5210d261e17e8986a68b4e043634c91836e162c09e85710242033c6398867192110ce53382ff17cd08d62198234a66f2a3c0e79194a5af044c24088b8a4a7167c9024fa3826255f40ca833a9e071454b604cb5a002423c41782a50ee64e4413b47378e6e3e4258fc54f148922765d084fd12e1186636986d51741000600081190c3222dc44e847108d22c7c44e9365116d2e5e1c093c8909b0674426489d8002046445b8619000211a423894c30c222274a9989190d1e4e6a44ec11b08d211c423586770c0a1baca6186111c4607b4908889f299e563c11c92e3268a227434f911b248e3e8c2548ac9895a0fd244ec611250222743609336913b182497986071b26524a000cb9700010ea617a8fb50629000600088b70c321814308846915920ea4a998753287a41549d696db200255a40fa88370352494c65a43a9916e4b5c9e280018c3211a445b889d0cee1864a61847100024d240de89192ad1000630c8471116e227430886050dd6530c08a8e23242207b49ce8001283a46c41d48beb829600ca000c60520561844adf85d704920eec375934517d60b1483a85211da23c1c6bd80011e054e7617b82f50292557406d5345875a4d1244ec61908e222729b2d2d72789227630c846911394b5e30286eb1ff549860aa92e10a8d227645b86050dd618449b2889c9ff70bc4967489d913a3fea908c75104c23ed27fdd3bb24c23fec90892d6a737500c17b415185ea0bdc11c815101b5227645b86050dd6184444e9365ab7e4b3c58f82f0913b22749e24b1fa986184458f9532913b22dc30c86050dd6184437183ad26ca0bc4163967d03e6227408e81050206139c9c1d2e123614d9630883ad0cee4d249a2c6e325c23ed411d889d09ce06849a0d12305ed4cf630989bc94a7) (q (ReplayFast.packedGroup 6 0x15542a98a44928327ac2aa8ae6845f08bc4a049638a3a3b424afc6ef105e20c440494768b6b20243ee85b50d7e126249cc095012209d244ec55f113924de23e902291cf18ac99b40d386ca034a320c56311cd00568a78641228a0a1c00a48e5a466239231fcd791b0218fc6b1492f8aba2cf244ec551144d1db65ed8bcc8e5f1c348c44575847613e617d8fb52cc910ce1bc88b9120d0c764799642819f0c744ed80cf0a1e32f418ec31d12e60c740678509173613e4067850f0a220c74274800108662dec2ba96450e1a285c5c38a1117220bfc330872e8aeb143c27e8b9e886713e4067850f0a2213f418e84e900022e042ba870d1752285c5c384330cbe0bfc2a6872fa0f21b449a48baa8aeb144427e84e9142a2e142ba85610aaa2e3c8d98b9c8aeb0bfc44e865f0e1a4e0227cc0cf0a12046418e8b9a88672ea45cf8b870cbe376c89693ab17550c7638680010daa0c7421984f90aea1cbc499896b0cc641e44db855f12891cbe4c484f988660c7406780010aea13e436a86ef10721ecc284850f169629440d7878d15a915d618e80a489f3033c2848bd908670c7438680cf09d200043978433023224bc49984f92c8a1db49e685748edb198c330895e89f31b5400086ef105e24cc27486c90eda24dcaf384f912065bec96b95ba8edb1b5400086ef105e20c4499870d09d21b241c091af1272198c2ba854d095e041c240876d120622e4b7d493992c613d44b2492f823210cc397831d0daa1c34067800112ba24bc7a6866309d224e4b228d8712ed24e6274897b12ea0e048d78c5d12f924ce17f82fd125510ce39784328edb1db4af3855513411db649c8dfb12651cbe18e80cf09fa1444287872f13ca1b5400086ef105e1c3427486c90eda5914a2b89ef165a2ffc17e80a52bce28e24f7c38111ce3bac2a6857505fe0bf4500476d8e1a13a40008b55285a0bf43318381014a41e48d78a5d0aaa323a397c0cf02321b5400089e50dde20bc287851109fa0c74364872f13de1db461549ef8e1a00048708b3f13de280c9e78bce93df1b54377882f0e1a47ec1ae912d0a9a58d42ba82ff14011cbe38680cf09d22d54a16823514ba27fc33196350aaa1cbc8d78c8e93cb033c287851109fa0c7436a80010d921bbc4178bbd17ba438408c8bc51636579c514497f8c6a467a4a0c9790a0225fa18ec6eb1ff60c74219c9e513a90c76067831d0a12143c641431d819e143c28884fd13de1b5427480010d922504377882f063a07d458f899f17fe4c7451c431d984e1b54386831d086643849ba85750a9a4f3c9f5912c88671bbc41c87b3105e1b2452e8c972bce197c2ca8f891892078433e90250476405218ec6eb0e320c742194941819e143c28884fd0daa00045ee8bbd133e25045f3499f87022e324a0d0e1178a19844a044f9933e13e44c54937926e13e449849ef8daa000437580cf02323fec4e5865f0639279600086d50cbe25062ca8f89125b0784451c6eb1c450c762ca94731f1108be2848bd8819f033c5db80cf13b60c74451892d045e033c00086d50dda20e43d986eb05e225040e2878d1ce639dc50383ed13c90c76451892d045e033c00086d50dda20e43d98a2f063a0c0c417877313de0bdc0a192fb15dd27d617a89e1809a3c9218ec001254a0c744f782ab140d24b611788a30daa033c37582f10002530c16381f503e624b408e810505ee0c0c9528a5714961bc44f08a62925b1bac17880cf1146000449649e18aca457a496c941038a39cc6908e769147029437582f1259e033c11788a3023224b465e8001254e42341818479283232c2496c0cf1915228e37582f1019e000436a86ed105e202438c871b0232530c16381e11916459c45186f10b6e32aa451c82f0fba033c35f8495191508be5fd80cf845e25cc0008ae10de620e43d9822f019e2c544f088a305561e34449892c9147000411780cf162a2b8437582f1141a278437988370ece20bc96686c913ea06bcaf38b0b1bc2228c58f81f1240a167c0a0953d00de2c224f0c001259a1c3453f866313c1283600086f310721ecc5878a0d161a0aac540889314312c36966870d161a537258ac0cf01492b861178b809503198ca2c4a0da0722a7a067c001141a033c11786eb05e207149c781af1259278654e94cd13c1283611786eb05e200040678a0d16f607140d8938e819f1bac7fd80ce8b2f11ac20440cf8002165c11786eb05e20464067865f1765033e3798837100220bc3ee903917322ea4b638571019e5be45d24597845e1bac17880010b2e4b3c5be45978b2a197c379884f105e0784404881702324a4c5bc835d1f06165a4f1c1b1163926960908a8884a30464293422f845e2b8437582f1134a4b3c00082510daa1bb441786c9106e200438689e313ca2a0433195d913a52a064b281b3288d279636a86ed10721ecc41b8767035e1e345b293f7166d278e36a86ed105e278c545945f128d278e38686c90cc657645794251a9be07141178ae10dd60bc44d292cf00021b5437688390f6627944f98a6f04a224acac4878c84a301bc0db8e771ce634cc7e782c6845f000437582f1134a537c57092cf0daa1bb441a878f105e1c3437582f1038a278c54085271e7a39cc313822f186606c45de806f2a3508be36a870d145227dc50f892f144628b4331806f03fe08bc72782510459) (ReplayFast.packedGroup 6 0x1c40d58b0f05de073425190cc839b18ec2d3872b2dc646bc01886110d8e1b3c2f986af26f62224ad88b99160901c658782ef09f62c3c17781ab2986421c03894f30a4a432c2574071961e0bbc0d594c3179e18ec2eb908705d2044c09783170a4a46bc25790230236481405b8a190bca366c1a0835b0d8e15f435792b515de17cc81d80dd11120ad403888d7039a080c3c2878b20c61e043e387a303ce1faca9341e783ce0adc6b647eb9fb23c5c1e087eb1a3d2f3e33992530ba5003e7a29641001d26966f78f191d72368c71c82532c2e2692101d2bf040609f478d4a1194220f048974b998dda20bc4048b98979b04845724bc582363b025d2d68b1d612e7e2b0914a973b348c1658d5e97332be4581949715a12c3e94b8b0e96f72d9c1838b21aa060b7a587cb0f058d21b6335868710d92c3e58781ab0e5646ac2568b2096132c247714b2183562c3c39591ab16f643ec5cc8b210d0e53e408d95331e492e662548fa896f72dec0d54b919f72480c8c14b8f95f659925c5c4fb1e792e1eac795b52a992c862928b20965f409c90a8338961f0b1c0d5872b2dc62c3c59793d3170b12b492b4b2f83561cac59785252dc62c3c8d792b520e52dee39596e316f31cac3578b55a56a40ec19f4b2f83562d547d4964d0d5e2cba5aac72b0356593425487250d522cbe31f8b299f8e210a590cb1703e23f74a61920489f713ecb474b1d86f6481258bca63071646bc58a84fb14a12c56b478a170afa3da2587cee3162a48b227dd42d09f52a0e2b4844094ff3b4409c8e1293cb379c4f24a4b9496176c2ee8f3494973b342ec8ed694230f345084a15ad362f7c86b4a1187823a14724908b1bd106ae94b81ab0e5646ac5258a112ad65a848e385231816285494086872afe480c112869d21ce2b1a50aca4b14225a840d591c72ad659f483d8c0b0a462854587838b146e2b1a508ca110e5656a416286a3057a292c39581ab290229fcaed91e922f22c3c374859d0f4243ea53fd54d1711292e0d58a7f2ad62a0c3578b1705de2c745254b178e562c5a541ca7f2ad606ac16382ef15062c7634386e90c762a1e2ce87a12d352a0e0d58a7f2cfa0b1c39586af067a0bbc2918c0b2ad6242444494c323562a1c14c8c0b0a46432ca79830b152a5294a95969b15ae3f6253fc1ab150629fc177869b14971cac8d580fb14962bbc8c1863a94ff2a0c3958b17057a29fa541c2c515052a1ea7c954d0c752a0e7718a7facfa01340fd811d0c66189c2e08105295a2d9c3744a4b95de56c2522cf25116d2846026811d020a0bdc185903a907b20f492c48b78caa195c04b832c8c7f0bbc394833e83574a5c31f967d03565a842918c0b116e0b1c9558331163634641128a3d14962b1a4d2ca7f134a251a45bc63f03565a842918c0b2cfa55ac3958909058e2c6c9f98999148a041419e8225023a0bcc0238dc915062a4c45b8a10948b18fc39586730baa5aa492b859f086a53da51cce8b1b4604d471c4a15a1e6285452541abacfa2c740d58c052075266615d8327048e0bd2484d07b23b20cf2444c9091112353410e8ea692133b0cb968e988f43013cae1469d809e45fc1ca41ab92120bbc2918c0b163a18fcb3e956b0e561a9435790cd067a47640d58a3d0612432c9888dc9152a3d2c6b68f3f1a9908de21a952a835718fcab5967d0e561abc19e91d9121220f4177852318164334a618b1d0c220c5c31d85d7147a4fcc6028309148a45fc86582f3294a37240d5899916522cbc34e8b2a83a3013c1ca41ab8d5e372451c869b0c22074415a8a1100de34c411b81ab0f4128465468a9113be28445434b1d8c7e2c6ea7990cb2ac918fe021863f1636526c81d4b1b8c7e1cac15e8b1b248d1a76acb8774846f01bc34e8d6d1aca369411b8d9480e30c140388da0963703ec81d8fc708e6064c78a8828962f0ce458ac19720752c3e3518a450c11074634d90cd21a21d8415a80711a7235b468f8d651b4a36740c181d0961b1e249b849098e56499a31fc72b058a0134ad48ee3023a00bc3578107004e0cec7e9851f290224248158b0d076a0b04374863e961b1cac162833b2b52013408e8027020e3b8c5c486af121240ac9ef86a31e8d24267718b890e560cec187945312123bdc7af84672a552c2e73f8e471bca422c6c84b09a49252a231fc84b181643cc58490e7158e18fc61c4b09886a445a31fd0f30d462bbc77c9275044218fa577c42b1bb1285621a838e80e33c2413e8071006a2852573c04d1f761b1c7c9859f03f529862e48a60947343343b0c42b26cd0ad651c8d5a80e3039c10e82b50ec201c2570cf011dfe0f046b345378a6e1b1a531c2ef1f5129869d8839494bb40a4815833894a33d5c8734a4ba1ce29168bf90d0947b4fcc027918094733b6c1e08ee09453031406a81c2800f039c13e82af0f461cf48318006944f0984a374a198be20cd47e0967e942f3084b818c26942b00e46f14899919a22624e8c225160913ee27d850d09e6270227dc9d109f632624f2c9e51e4d28462af836726de4a524ccc4ed183228f46098c2513322e2c0d8938b24d528364ee8cbf036229f2503c6cb293927fe16389ef809a072a4f5c5fb05c91fee3fd947e93cb35ec1e08f2e9343046c81b497d99ea4a6a4bdc5590aa61584530490594b6155463d487da46621f42aa890492ef))) (q (ReplayFast.packedGroup 6 0x1c439586751ffe0b0419f8f9b16510cee2e4863a8583001c50894c3058e2de4360807105821cac2938b151f3e0cec61888c108b62c325bcc0071422530c15e807116ab0b1c5c488b515ce1b1c081852724c528469f882b493d7570c4ff89ea856b001c15a80710dbe2de493742b5800e01c415a82bd05822844ab595cf0dce2d545c7c52713fe2e2493195c2970b149c9114b558dce11f40898ae7019a11ca594d03d29c12c6e3718d9b0c1d2c5629389ff09bd2c3606b84630af259949008f5294230ad416090f300e24ad482f8ed9219e256676284de86670c04a6642b58e562d54003c0072916001c15a832706660af4484c0a505ee10ae0b891aa856b001c15a82ef08110ad6177800704a2001c17480710e560ad462990cf1d8a4d0426f42b5a56a0ca415a890912b2433c07882c529e61cac003811905de52eca6182e9062e417c0528115021e46ac78795b102e2563c1c5842a92b30ca415a8071000e4ad417482c5022a417c58d84df23fa469405296832401242615a82ef219a18ec35295b1058a001c86588c384ee029215ac00705de0ba40388451056a230c1a883b326ba53e432885f2918701c41748007256a0b143958b1b20be029426f91ab0ace375215ac4511d8e433431d85670dc6103c272802f2931001e00382bd056a2844003833305de5b8c29342b5800e0c9c1749341000e230c15a90f28857543c58642b588a6001c508895906660cc417480710e4610ac2b485652cfa45fc3518909222a3f148998fad15fa0ad2461c32705d2230c0384b0b895654aa508c00714220bbc76c90f2952303f4b084a8b895a43ca508c007064e0ba403880fd219e230e17a82f7051e448c46184de93bf0c0404d943292b31abc003c2c5000d23362958d9e9133439c4668eb31131255e10e895a928f3f54a4d96648bcb168c8c245d1ac2a182a15bd1a92572460a125c5a32bf9001e3958006816f00bc1ca4007816e0ca400386751ffe179205bc33d000e530c184830b2949001e3958b292cc20bbc00385270236044c254807108fa426419e905d29860cac70e82b7162a2f141c582250a4e11f419e91ab158e53cc18b82250d2e02dc494895512b2255c4a689470ac2026c94340b7844a12c405b824b05e645d426585d10bd739fc6c881351c6117461128a111b3236a46a88d710bd6357a05bc9df15162a345428a91152615840d896632511001e19e905d05de0ba40388317161652ecb3e952b041a22240038047016e09242e88ad724c6590a2e8ce2f1b1e3b6c7858b851cf5001e17794bb111254ac82e8071062e001c5c78ad724c617425c7ce2f1b1e3b6c7858e7b1fb22e16757827d026a34a2003c2ef297654ac82e8071062e001c9318b178ce6174a003c8890c762b5c2eb8e2f1b1e3b6c7858e7b1fb204d40034b0bacc22c2a587cb0f12b52c2e08d811300e211f419e905d29860bbc1748e1d056e2c2c93196a8962b0a74ad24b0b87160cf423e905d062e53cc58584af2356431c1c98349041a137c11285711d8a0314123824b13be251c5498cef15152c2e1c587230ac612b4ae48225256a05645868ac7161e25544a6836516152c3e288850d15e12c366d18e391d1637bc726813521150ade31d9257095a0ada038d29700e1298e6d996851b89080e43d80a4839b166c77b41ab8b42167c02e407180e21cac10181cd05de06ac3198119290106ae0d58071040626940e64a19a89e0e3a101c1ab00e228641014a518ad615b41c74a1985de3ea431989a5a89e1fae08c838e840701c4101811900e210240d5872b21da0e3a101c1ab00e215ac2b68409071d073603881190a4506ae038872b035646ac92380a4835701c42b5851f00e206ac0e68a63081107360d580710c6610220d5c1cd04062c2453181ab00e215ac276856d0ace1fac0419423091e434487389a52986573c70049a58afa13b458a8a171e9e36848bc8ad704423bb20e6c20300e21cac0e64203858a06ae03896a1035615ac276856704061fae1c58a511629080e0d58b1b298655ac0388e110be602920e6c17724cd06aeb50956b00e205eca79863b0ad613b42b686af014a53e4ac7888915ae3f6454a4071a52e2c3c16281ab161e0ba4089812f040601c439594c305de149427d96e3039a1fac92b8725248e481493e8349041a1a5c879860907162692106c909145208323f5c1ab095a080e58782c5161e0bbc27d82028f47008c56342b5856a484c5c791748f0b5984a794203961e0bbc2928b0f03561e1439591ab29860adc03882ef095e491c36186c509024d2c1018d19282a0e2ca878ac68f0b06ac58794c3056e01c417785690ac6149458b878521ce43443d1848122351e8e94082bb0f174ad441247858afa149450b8b151e9e3adc90b8da08be71a1cad8911f29f101c658782c500e117c6b71839280e32c3c17784fb0be206ac08994c300e20e341bd81cd006517c658782ef09f606aca6182b700e301c486645e5867a597c17b42b5a7e63014b32420385f62bec8ab4071835601c458782ef0236044ca6184a904060ad215bc1e7179d0ad62b185690c7615f450b8eb71b42046c25180b71b3617946f686c71ed6037c2f985f11dda3d6c10c872c839b1cacb718b85218d01c686681ab095a2c3c17784fb0356348403881e70399080e58694f283cf19cc2d085d2839b) (q (ReplayFast.packedGroup 6 0x33e44518b8d2a56460499f82f6971b19ec914811b171a2c7411d80ee9b433adc7768e891b4208644a44cf9800e53cc238897f016114462888ad10cc22c0a58bce531cbe086469c4a87a1ba0bda2afc55f0dd6530c51ec1ab0b89216612091708b8b3c44204455fa8d217147a688591eb6171437594bb0b8a1bac7a682c710b25a6c94b855f0d5a19cc293967d0baa2c5c51e926311120b3ca1382f4947b1bac2918fa890b30b1cb3e885914791ab690c94788abf17142af86ad2cfa28f47ad46adacea157e7a6956b0b8a3f1c356969b1622157a356c5c50d5a59f451e455faa7e2b7454a89f3158e2c0c57f86630abe1414a0246ad86ba3d342e28fc70b3a1ab242cc04f150e4604a7f46ad95ba27cc5638aff0abe141494e882f0fba216470b8ae92a0a2b922e2d4c30226046c67a8b170236530c0898cf5163e3d3467c941f2ad63f1c1c085112d520e0458f85c50d591446a9f8ab513e62b1c4ad8ad10a224caa67cd69b0b3a57741638cf92a0221ec58e4c4b979606bc4d446ad808a55ac16384ad18960714ac4872505aa1ab46984f87949e19a45054f4d9146001c7a68f5b2cfa001cb3a8a3c9e9b1bac7a68e229ed71dd43768f871ed52a16332866715093f1e30891c700012b3630885f2951b2a343348acc9abb00345a34d4f9a9e089c10d8d5c9ed732246438f6b15b93eb634394f92b62563c27286089f531abc4444f7fa356128c4164f6b801a2d4a7adc63527913d365cb80069e97043c0f6805d19fe5c448934ec384423b0a7a3cfc31db53cfe34d8898910f02444448dc9110d1cb64a4872c9e6b4a6c2d592049e5f04744ff81072d553ca62b08b989e4f19c4196809501dd3c6eaee88b92d353c5e82d8fd104e53c567bf932d09c12e765ce8d8a9e1727c4567809b152535ae0da8d59042e35aa784c7d71e4d3c0617f8fcc9def5634b1286569dc7090c06d4edb9f764462635c5590aae2ce256ac9b121422582565c50f29b9254e4a98ad50a122b2a556c7dd2df12a9e5578aa7155a1f4455449eda6e631aa212c3f9084924ee49d850f13d910ee33b80c505720a64a67843b04e53b6631595be9d8f48cc9c891ae9d83078c5cc443f857a19dc00381f508e218d4a5e843f0ba93ace23b84eb18853abe30b8c429d4f477c1634e998776001a733c6c50ca507061b481c09c9f0b1c0f692049c6307c47184e4d8cda08445c3971c9c933bbc75c950f042e41b478c4d518012084c14e8e1c9927395c70781351aa12b8e6498af115c613ac56d4acb95d62b2c56a942f0ee9391e07e84729c6333d497a4e2b8366496a6e7c1ff1b9d29160418a4491e315944784e1d94520cf26f7c61121f6000265dc11b209d29e653c855b197537b611f84f8941328242ad8b62873b0e7461d4de99e66531c79447d796321f5a6f3c6cb212d37968e394bf0149378e32a86570b52103a6f0d18702de59426ecc89b008e5942030c11b00c248126e2c52107e92c8659082f69b6714849f74d9f9a8a19525edd61917b5358e6b18d609b3b00cc2068f0e9ae3044c08d80331f864d92694c1b71a5130de9198c369acb1adc5cc4c4fa9725baa482c9050abe313a6b1c6c52a3931ce23c8c72971f530c08d92050cde2e3a694c1af1401348634385a328d530ce5fc8a79186645ec65d4bdb98ce19a45b54b258e1e32ca518ca3117b62c9268fc4f903ba340e9f98c1f2cc930de19689168e5b34e47338e8d1cbe3a0c73d8d0307821cb25edca3117b5307e06a82471f69285661b8c0707f2307a0efc59d03be2852655c3692672592a64bc14f27062182647c9a9136e1f444e94c85a24646c4632c1a105ed14d69708535236131762ae93bc98a745441d44c4f8aa22992624c4ab0d3931168d490c30ca530ce5fc82ff14f1298e65189dd02422ee246bca6311ae094c7f64c2b89d2444427d415382a61512612c52729763d125e7cd33179e39b2378c6f1191130660a78567091610342a44c1381b24d1a5ffc48727410d6e36186c106b52f7613a817b0e492f6e17f8a0881df03bc1384b19963232141b1836718c92c661b28367188927f64fe8b188ec315143b0854a94630c0417e8a30979f0f047374bc58ab6313a4d9cf551365218e36e88628db31b644ba4b998d964d4a499c9331e992e3e1bb915921d52e1689190bb05ed260e4e689828cb7258418093e888c3420c656445988c2116432d4337a7660cda5bccd6113452d5620290fc88b7116c32b4b4da5de1512594d70113b9295652a8301169916262c48c66941b29f45068c6f060242da58ac14915cd2c366bf8e77026a38aa573c30b05ed284665f8cb30ae6328a4f5c573189910ae27083e109cd0cfea1e86ee800f4a5c00342b5866a138a038c4c305c9001e15a800700e21cacabb924685830b1c0f6805c80e30ad40038071067e102431982c0867f530c15a8a110e56508c02e8fd708560292160c6df24dd0ad616082b5000e23c419f863f08de20a219fc0710dbe1abc93742c1856a001c03882c12ad6573c19f81f50e56492458496e30c761b9c4f58b849207438c2f2433f80e20b04ae7956b056a001c3738b8f08fa044c7dd8ae7120607ea160c2b50e560b04a61800708de0ce4233891885830cfc15e82b505822844357911506f2508a508c007058d0cfe00382bd298601c43718a1116a90b0650882b5000e) (ReplayFast.packedGroup 6 0x219453b47ad8a2a1b9c4c245b1841a228c30281610dd6034c24c94c30226046c23e8e010dce1c64288863b038a2d0c2d8836510ca273473f45b182c2034c17f8a3e8933058406982ff1146181410685b11bb229ec3d68a5a81a7228c3738161058e1c6410680d31102145408994c319761ab424c835d130b46bc543905d18b524ce08d811308fa1b9ca61882c9103228c302820d045e1bcc41793af17b11ad60b088a30c0a08342d88dd90d6a2f643d6c36915021ae48fd46b597aa062c4c245b19266062c4fe40d39146058416386eb0e3218141068511252e0714069847d0226046ca618e010d5a18ec24c8365143e2efc5528bbd12ea06c4b8f906a893321945fb40d3841a228c0b081c50e361c6430285110dd6034c1c78a250a4e334473d897917a206c4511416786d212620b0c8a30c0a05840b385b1149e31b463089a90e1a143ca6645b191460584302820d1bb22f2c5278ad11352312c5a3920f0f1a1adc83e416782c2197c0b38c6c87e71b243d587ad147a207a0b3c5111bb22f6a0b0d3cd041a228c0b081c50cca181436483330d6a56241ae83650b620b1ca618113023622041f9940d09f241e438e94dd04661b443bc923d02ce32ec20e92fd19950fce302847f235e380427486ad29ba2c5c675953f04320fca440ca6f14f625143868aca8b63199445186050d6a0d9410681612b120ccc0e294c31bb2044c08d85b1016a0cb466b929b01364f7491e8a95166e2d943b2932b04460fca2d8c9f303c6282a0b0c5b1114618141068a410cca1b2435a836914b62f64a2189b711024f2c0b045b1914618141068dd91482199419986b50b620da452d8bd915ba3f8c5a950158ac20cca4afcab515461b544f98af328be256a451c20d11451ad6364895f0d6e1ad49154fff8cd6035414c8d9e81a357740684fed83ea5cca7eec6172d7d3dae2d596ae948725ec5214713805e56aa031c71300c53d262d396c49a4318bc69049778a9e25da79cc1f5297d2d562d48b549c1f45cc8da4ddb875a4bb26e7d5132bc1316e23e8c5a9acb0bfc8bd4d5d8c5641a26a8d4c322cd1fb62aa87ec83230a340c84c298cbe4ea2398c3bf0e612b56a619210951b3c0c61449cd862e2732542c5011e9100de1e680369503157498c4a5788fa47824f3ccbd0fa2322a47dcadd0fa22bca3c2d6332e12103a106c78511f608323c2c785041924ee970858491f753cc0bd9564902706c40b343338e22359483c420daad60ccc1068611298600042d18acd0a73168c39595b11f5a582c8d592e30a722b9a106c3330a22083400381130232376c097959b10262f6c91e86ed105e24ec4f38a5711f62e544d49421149d23ee9e68a81143a27cc47d894495031dcc180809b2436059c0f181b112b5295e3648ae514be078c38895d893cf2eb457989d3193623ee09088fa92772d945898a0b12d650845ac48fb83c618bc70748138a222a322bcc72b0c5e19ac9738fac841b08342bc8add15e61f44568420d800e0ccc2888bdb1dea15e44578c8f03c61c4447d8c8317363e442878a81105e322c106872b0c5e19ac40948fb8a121dd46308b951f22213c41786bf1e711dd63e887750daa2eb22bccef50a222f6c5d989cb0daa15e2106c1e3000e1bac520967d229624ec52b872b0c5e1a1c10692f31d7122be5b28b470fa22d4a409d2d31f59128e1b4836518290fa61b485bc8667144437588fb0666530c000838b0e5619ac81681130e4a4b9c27c8b85023612b425184a9048a0cb4457882c866723ec2888333150a04644f38af3152a2b444ad89f30a1e06c41809460866723ec2888bdb000e04644098a8d07d2078c38890a11972275c53b850f06650fa64b58a0b16ca2c4c5a38b6d03624d8c1f4835d225a2d62546d3cd17b632dc5b589d514e64d0c28781b106024572409c0b517b62e1436487210ac612a46a884f904662a3440981e30e224284634937f14ed204e4b58a0b16ca2c4c5b68cef03fe15c4a5a88130736137a546ccb71766330c4ea93430a1e373a457d2050dd20e9c45789539baa137a47dc511278a50f42888a8d12a62be456e88fb15a12a362888bdb0dd62a3456a89ca951b3bd42888bdb287a2a342bcc72b0dda20bc3ee8c8716d632dc36493f500c646fc24a95d9193a11d453991f5292a02949698579081a4b7a546c6ed105e20247b58d5d18d12a165428a8c9fa7024c04b85469f8f48cc23f91af27f254c27d4c47f239d3d365ef955e9ddb1b9c0938489182d394e67a89169c2f049cb55438dabba5a6c4fc838c98831674336865918825532650c70d194125fe3ee897e99f30824173497d88fa0deca83838d871a25f2590c307238634645904ce5834639825c6c24512212c7e0ff8c88913718aca3640f581ea09da218c23f08611d563aa922e8097226c0259650962f04cc51aca3529b929c63718ce4947b1ad4921497facae207a2afc501280d144637585110abe48a451e4511a8d2157c33d86eb058e33e445186ad0a222c7c4bf92970a4e51440e295891ca6397c69c821913e62b7455a8aff2852594c5384511a8d2157c163922919f2228c356867b0dd6144458b8f7d1e22006c08186c101de0b9c11c933e962f2e34a5d45118abe0b1c67c88a31c2e3d6c94b8b8d1bb251a435686eb1f8e144429381c52b122c5a70bc55f0cf6013c07782392452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b12516c2091459292653d8a4903da0b1a541caa906ce2a9253dca8314f52b0ea759027241a0b8c06a812c95070b1c08a810f215253aa540c72724b929eeb3e8a499492539452ad1b729d5292617182e12c5e5b0a4a7c30f02520b7a4a6c94d06d2253a16dc4c305b5291e016801b29824c8428f4a43a7261b9c5904a4182520664b239190947b41bc20a4a2d8dc2289636291a29407540c6728a0294471b2c2ae81c09223045c4884a218092481a50fcc6f06d23232497cc6b125e2d2a501c5631405286e90980ee92f7481c541497792f625da501c47f169927f665f855918dd25de5218977178927a65b2855716a5279e9cb810329d526763358d9e930b0254048827292bf121c01949478ce25c448994941ae2256c247dc6e7058e07b48bf89ff1c6e233e81382e490eb035406b86928cdf0c1c17042c183ca19bc2b68161019e1bacaf890f30d3e57d447c82c08cdf07940b080cf0b5e1bac33790e50d3e388c08a8a448be7168c2f9485f8b56476a160c2f10581205608c81e48f0b10140194775919e1b1443a4161800e07942d7877500021cac8d585670ada05849e2477583ca04642af81e502321cac00381e50cba08340f087752356159c0b0943d0dda20d440a882f1012079434191c10cca58643c2867f22d11dd632e820d03c2323c42f8bbb0ee91e1e162888a8abf157c3c348ed913e20b2467c407292921d62b684071ca250440a7926110e922063758c3d133921ee43d8cd290bf279c6364775972a062c5cd46838eea31a22f1c6671d81079634181e50bc6033c9cc85a308d62b3240bc30322a91a0e34186eb0bc6033c2d784f90f9b0bc4aed468383ca11ac2f180cf03ca15946b182830bc6033c0f284072b6250f4377882f10121a0c40b8dad001a2812341c7cd0bc6033c0f284072b6250f43778835102a220459b8a9516ca2db42f180cf03ca217c38b8a0b1fba06cc33f86832a7522062f18b26902f101cad886ef10721ecc41788090cce205c42f8a7715fe21f65618cb890bf21941ae928b08de43da40bc667156a078c0068711177e28b49368be88f9b178c06781e5080e56c4a1e86ef105e20243e68b13287a1bbc41c87b3105e2024551800d0f1a286c0d98baa8f9b2dfc583800d152d1eb611f83a88d0715c4b98465d88d6001a2f1c00708d607922f0c0ab04ed14e62b2923f0507101cb1991550d8a0a0a1f9c9410ab627a20f2c5af03ca4f9c2d7801507e607cc0f28539019e31845ca8a4f179606cc17f95d106063fb229cc5af002a07840f285390e3217845ca924b18d9178600a81e10a721c6483585af07e607cc0f681e511da31a42d1823f2c66186417d840d02ae00ca29cc01503c219742d781e50cbe31b432f85af000e0c5c1f98249002a07840f28ad1172a1b5432d86ef18d220d40ff85930f1e20542f0822b045a178c14080e7089a1a0c3e682b287e716bc0f293e70b5e00540f081e50f5a0fcc51085388f5b00540f085af167e4f343d6833287e716bc1f986b5a98621f400343f383ca00540f083f30a73586432e43f3802a078438c906b102d07960f2862112be001c0f280012986184429c93c483cb1bac0f2801503c2199483583f310be22bc06786b50dde20bc40485bd110218bc0e2958905e239da457cbf705fe29da440d5491e6d217e00a81e10cca19769e6833287e70794332801503c24f34588833283cb00540f083f30cba079492480070c5e54cc34792e30616500c57341e58cca41aca1e81e519951976003801503c25a1c32d943d10be158c00a81e10cb9217e332906b0eeb32e43e88c888cb71a1cb1f43f3802a196c1f98947002a078438896b90d9e217c3778595105e29ec5cf8b7087e74f3400a81e1115e279c47d8f55200e0fca32dc0150e56001c33281e10cd65a1c2a6865b25ce0584835833316da0c0453b465bad0e153400a86650dd6078483583331102196c3ba4881a986001c52a887d8c5e14e240bcb41060229223d6ca4f06022d1a3c2cb9518d23f74568465d8cba217a35ac0cf2a9250f232ec5910c3308fc8c387851f6a00bc0ac45b18e1e2ba227ed5db09f10fce50e830116250d863178b0883cb165442f41618c5e3eb200ac511002a319c069c511041a0054069816103ca4f3c1f98bf50c0a29cc64e8cb706c24ac46ec8cc687e7005428881e5041a034c067861917ea29cc57c8c9d196e06cc27a908f1bb20aac5b541e5841a144400a940882c3034c00a820d0a221c6432e871717ea29cc5ed8c9d196e1b4c0d984f51969047e1fb82330cb1034e069811f0a22005410693cf198e0004a048bf129b9047e06985112cd1034e0698015041a144408f88a307e64a6c27e816103c913f694d85a910fa3cd21f9c0150a22291c451820d1bb207963028a0307e6079453944998556224c4ea436187e6079665b8af915862daa0b0c11b02263c9a08fc669002a14446ec8b6a81a708342888bf5002b0584106801517960bfc527401582c21c6c10680d3002a0bfc52f894509fa3e0441b880114de56242c7401581a605844518605041a1ad424c8b1104922feca14898917de2f8451988cf247a5624a948c290da633bc43892a3105e07948fd857117ca047c40b836122c60fdc00a449982c208346ec8b1081a7058445182c70e32034c17f849908fa044c08d94c31c021ab42d887ad06ba) (ReplayFast.packedGroup 6 0x220a66bc5252a7a14825bdc59d05d255ac4918b7a9977001c0674c6b834a2372218c6dd2835012e33d859d281e08fcb4d84312896012a62dc59b0c521b74a0a923901b20a7c1d89326989707d42884c3d85d6008a614c6ad23b91c1636e92550c5a1c9c0118704981f12cc25c8e3897ff1b0c67c4b298dde1b4461a4ab989f654f44464a999ae63b241108f22842b157c59441538ce62ae487d91c708a24acc54c8153042a1b945ff8cfd02064da439082c527fa0b7a5ffc6732bfe2ae210ad1c7012e167410a4153812e11443398ab90b3a471c87d92b302a6085675486c682a72ffc2388673157243ec8e3845125662a64361815303e20f5442883e319fa040c26f86e9058a212a0a9d02903a6085467e924d29f21c840a9955497ff19cc55c91c703e219cc55c859d21f6471c22892b32c022a64730810519f92aee00382f095734d9ca12940a9533114487d92b30a7e0bda2cfc7950b3e16749b34a51853e17e4ad24a3781d2094c85681af055d27367e18f92927f24fc4e681b117d126ee266812e8d2b1a6434a49a5a98638024d0c161019d265e84386c6932b181419949938c5e4b143728fac931b450c643446188c232724bac97513c1262e09b81391a7925d61c8809503aa18d405290fb021e23ca4b4d11511310e461c8840913c10e4639389e10ce618cc87280a5205a167487d8e9b23164f1c1c88bff189652023d1c7a3077e0f3469b44db8b3a36ba26bd6fd047e0bd415087ac89a7134c26d8fba89a3135c2688fba91af168caed86548bdb17b490140e381c65bfa225d4ad17fe22e210bc88b1295063e3ac87bd0972112ca50818e836b235c0da8969042e35ac25b8d1492d3352c25b8d12836b06d4111821d1b2d242627b84f11905235e61484b71c16341468b486bab1626ea3f4c58713751e26a0e8fe90c11008ea61800705e2008c36e87891342147a3d1ce79078e34d23c4c00705e23fdc011d4c3058a008a396ce7b1d060f0469c40238046046400382f10e5a1be401187270236044c25484a11efe1b1cb269247256a347c3c494cb22c51e2683793668e5b001c01182f10e4e312cb2692b50e5a12b486392472356532c7f38d028e5b008c00382f12c9a4ad48d788d684df433444c40238046001c1788c4b04de513c94b838f0a3e3d5c95a88990a6e4332353d2b7108514de0b891b0838319dc0e0426f8046312c00392970d3a45fcb3e83b504220714276851f11323cfc35790cd2196222439641c18f121abc13b40ef8cee323a011c0ef000e0bc43938023248e312cac092970382513c528856702f613b428f857d142e09bc353896883834a5c0778c4b2cfa0704563851f185e13b461a8617146d070607780232cfa084494b9581000e0bc4393924718961bdc38081c509da0704b6e857d142e36820e0d67d042245fc34e9297000e15bc4b481c10606455417b85ad0a6d0706276888905721eb443581c081df001c17887270046491c2568c4b000e0bc43938023248e158c50b857d0ad6071487f8677252e046c077958f0f46316c4a48d4f1d76369c10c8ef08f47008c00382f10e4e491c2b590ff0236312c2b1811302661bdc7bf886b03820c0c17b81430fd22654498899312ea1b2c6b241c1978604cc6178c27147e1b2c78040238382312c00382f1134a0704625800705e2312434e84ad2c9a431c1088d710dee2b1c02280228383001c17881c10df21c043d144a3985e128c60447a3a52e147c25084a92ab21e8a0e0c1c102324a5c00382f1289e312c393958112d213b442b8889207e478c48449699572252c54c8abb15ae04842788e2e90af563cb5841c19896001cac09297166e070442b967d042213b456381c52a1e562474e48d7acca46c242bd1af0afa285c0e28c6a8383001c1788b372b02312c4b4967d0422071427681c1273e15942be8a171d123adc4a481e31279070642b81c50c224a5c40780b5158e1abc607813311ae26544c689970382262a4b4cb37252e001cb2680b5038a2b1c4cd8c3d2b1e00244b44c3da52e266c35788d79a6230f446b4cb5843e35b2137d58f001209ba05bc01b016d2abe17a829307512a0e5418aae95bf2a740908ade991f416c07a808498d7316c4a4893d1336078c7064c5b9cfa395469d92171d1d312e6258c5b000e0bc431987270ce60b148d04c5b8956147a625c2c5000e0bc462587012791312e00382f1058a312c38f86fd0ba9312e3199720987b04ec09b8e0d2b4e094c6804c299ad63a92555ca9702422aaa5decf75036206bc5de4bf19bbe342c1e08ddc80b7015402d8d7697ab113c2268f30904f006c86c4021904e0082512c6c314492f46766844b1da52d36317860a88cb01340f88b4d124501f626a84c308ca4f4403e4bc5836649425ddc6e11492044c56182c6975708ec7a44b9f8a3640425bfd21929ca0bd25a6c6c50b3e2d32176c63705d92d363738e17006503b607694ce96971b9ca8b4b438ae633da5a0c70f1c5525f68d78fc712f92cfe0288032965f4c6ca4485cc962f51c458b8b0115b62b1432f859506ce379a590c35d1bcd2a965528b171eaa2c02583c5a9160d2c5e55982ff13e12c260898cba960f45f46f649e78dca279a1b0c72b28ca0d84597494f929e001c373932905c12b361fb8f0e95972c1430b8ccc95531b2ca1d4aa595e2156c4f84a7b88d6)) (q (ReplayFast.packedGroup 6 0x134418c827b1d9e06e4227427b81f6396c0d68ed709a20c641ed8fb92352130488d41b981f6396c0d68ed709a2037407e8ebf01e2373407b8d5500ea0c641ed873f0efe1cec3a3873900aa482c13f827b1d923af415381b9055305741798e40854f03f475f827f09d201d407b8d5501f6396c0788dcd19e233cc18d82a9054e1d5444a9131083e10847e68ecb1c3612ac60644d1830e06140c18ed31d92384c264962086333b3439f877f0e721d6403a81ad1dae03dc6aa805501f6396c0788dcd01fa3afc06e80c309a211145e88ecf063212c42648e132b421d364878e40863358844d38ec91c820c6488444d18e721ef439e80891eee038c7648ebd09a212c4b108ed3031e5b0c70944d1873e437caa983411d963b3c214954080eb06b476b80f71aaa01540788dcd006a022407d8e5b01fa3afc06180bf02765a9c5618ed12d86040c25884cd09923b345e88ed3030e134403a87390e7a1ef47bb80e321be0e7c7648ebd1d960d0416d81dd0c97013c01944d181ee355407d8e5b02763b44b5380c32d86133476681ad1dae133e1e384498d363b5203ac0dd00ea0e8e34d9208835b03dc6aa80f11b9a00d407d80dd099e06b476883a31da6134493c844900e6181e84a96a688931344766844d07463b4c07e8ebf050203dc6aa805501e2373404480fb1cb6037439c84491006060472044d1835a3b441d1844f9da61314b6543a381f6396c0c380f11b9a022407b8d55089e037407e8ebf050206b476884cf1d960154939873d226a3b541f680c30cfe415c1d192790c0e1e7c05f804d09a2384c32584b10982132c3a68fbb01fe0cd4019464ba7da3d5c1a985e689a3031c06184d08c0f03dc07d80c701865a9c268c4cd21b50e8e6aa95992d4e5b0c25884cd07463b320d6c4cf1d9603f475f828101ee355402a80f11b9a00d404480fb1cb603741e596270e7206b4769844f030e200a0d6c0dd01fa03dc0788dcd01f6396c2678ecb1aaa00d41e59627035a1cec3a3873d0276015475f80c7018a1124720815d03024414686809f013a49cc7678ebd08320924226853b22a2013476686510c963c941a895fb10761732224c73b0e8e1ce42678ecb01fa3afc14080f71aaa01540788dcd006a022407d8e5b01ba11247bb88031d92060c70984d3083a3b3caa7815b1a1a1342269c0a1049a13461798ebc88931124767853f1f950abea568f92835b1d043d2873b0e8e1cf475f82811aaa01547128e9511de42b4129841d02b605741578ecf1c8206b4082927325d6113c76944cf81fa3afc14080f71aaa01540788dcd006a022407d8e5b01ba1344766844d099e3b441e296270e721cec3a088030e8e1e940c3818103063b4c7208e1302123a548568253035a38941574109821202fc88095030dce134c67f44cf89a23b3422680fd1d7e0a0407b8d5500aa03c46e68035011203ec72d80dd01860f8c267860721221d1c3cf89cd205e5b0cb5349cd806a48242e48d43284609240508419095622223cfc0891aaa0154401879f21221d1c01a8ebf1c4a3a5451b902e8c0f03ec72d81872d963b4a267c0fb1cb6133c0c381831da6132470944cf89a23b3422680fd1d7e0a0433f80f71aaa01540788dcd006a022407d8e5b01ba030c05f909110061d1c3cf8607205e5a9c5618a370986133c09389cd1d29181e1f180f71aaa03c46e6803501fa3afc06e80bf241238942e480511a8600bca118b1b049218ec04e846f0a2e056ca9544d181fa3afc14080f71aaa03c46e68035011203ec72d80dd018e02fc1ea83491b263f1425884d1227a13342608ed31c265a9c2278187205e1d3471280ff1f762cfa268cd9307aa031c1a48fc50b0203f475f82810cfe03dc6aa80f11b9a00d404480fb1cb63b4409d8c4f21a6384c26884491d9e10a4a1285a30c0e189c9f044d1830612c41a480dd017e40bc3a68e2501fe134459f4c4f81ee355407d8e5b1da204ec25880fd1d7e0a0402a80f11b9a022406e80c31da6161c2278187208202f40ad815d0a523c547204ac3a0be5a9a0e7d71d039d26b60d596ac926b26b40d98934925f3bd44978249189e1dd496c4a2d8dc20bac163804d145a20b42428ac293d349dc006492fa5b2313c49789e91dea19f439592d296b70bbc5ad492f925e3bd2640c23f233524be6cf892f1b5a32046278d5113d1367e4f48d9f058236b66278da1a986119c23793012739367e6278597275928b61758e012392489c51647758eea02924c1c1a3299524be393892f0a9a57a2497cc4f21ca24ba49fc93f130536760fa95bc8b2f15b4af485969b2f18d47048c4121f535b68a08dd50cad35ae366871c84e708e41394d3b82ae367269bd05b044910fe00394a7087d345e0ab8432866f22d418391c31a2e1b9c174956b2432289c19b4d17a3860c1c174921905c1344e3d69155054245a25cfc97529f1292617586e1000e342c9388b9f1491342eb4c8006911317241c745ef9b922dca14fc5ef053e48320dac1b51111341629f95709a030d1420e91e72906027a14ec29d059a0c9c1d44cfd9c6a1c047194b4388f62d0a67cc1b1288d33be46580912d0533ae67a95ea99cb14a42be4b7b916a02921d1d0df07463cac2ef8eca837f06fc06d45c592ea171245ad1c3048a530c45a8b7f05d22decaed48b58b461b94aeb94c3060e0ba49bb86c7116a) (q (ReplayFast.packedGroup 6 0x1b1423e8107144a04bc70981c30022355402083f107be33ac76a87091d9a182c25b824d937e4cf44e0401187763b4420c84910072589c39c873b0eb21ee41b58011104612d42be8ed283873b4402f929724763b344f2898e830b124453484ab1aaa3b2c0c283cd0d563b520c2c0e5030a00e402f80730e721cec3ac87b90d0a0dac76683410022114c1d884b1099a208c70941858072017c1dd83db00e63b3439d87b90d0902f638f85690832124402f80bd07760df48708ecb2a3e47fc709818507de0fb41ed8d551daa3b3401c86850f6e1eec3de818f0e864cec76995ad1dae335475f4185a1c2017c8d98fab02570c1476940bd8ad2017c05e84ab08523b4476780e3094a150c769965f1c8214ac4e289910a1613cc4e3966b1371038e39594b2817b4a5c6aa805f1d9643348798ed51e0e180a02fc075017a396c0c28d5500be3b4453f819523fe40f437380e303924044a5d847d19ba4fc442140e3817a396c0c28d5500be29fc0ca903d0206210405e8e5b030a355402f807514fe06540e181691c8205dc0ad81c923fe40f4373812b1b9a00d406f830d065e3504a858ecf1f363b4c5468d011d9610dc9e885cb058d017e0958dcd030a355406f8055011202f472d807500be070c7cf817f032e06547698ec91c26038c1dd83db07c63b345e88ecb09720d0c1cf905720b20a3413f8ed7035b1a8c75f40e3817a396c071805f835a056c0958dcd030a355401a80df00aa022405e8e5b00be1a6c3578ed71d7e0a04126809d0e8a1d2c3d282b3062e412ca59817f2c123b4a126c249049a094c75e83911d29017e0d680bd1cb606146aa8ed500be0f341e38ecb1d9a5b642b68675095602861cc852680bf06b40ad80bd1cb604ac6e681851aaa00d406f827b00be5b6420c856d013e1d2439e80a1050b43cc75f405f9dae3b54a61812b1b9a06146aa80df00aa022405e8e5b0c12292c5608f0700be3b240c88ed329660aec46a427b825637340c28d55006a037c05e8e5b0d46115c75f88430142106488141ad825637340c28d55006a02f472d807507760fb41ed83e3298611a40d686a319f63afc7838ec904fe55ec10bc249037309341298ebd12ea3a520d6c46b1d963b3476a83bb02b604ac6e681851aaa00d406f80bd1cb63b5c525844d26761efc3e287c70e8e1fe43a1809f013a02847ac841d04923afc6a38ecf221625d42cf8ec9050a508c340863d26cd061605e80f31cb504ae05e8e5b02ea02f472d80750386416c6aa80552ba63b2c05e8e5b02fe064c0cc81971c823b4c764808b04d6597475f8419085e039c13f8ecf068a111c3a791e681c7001c0e240bd80ea02f406ed0511aa902f60d4806502765a9c7688103017a13344dd812d13ce035c88740bd80ca06a4b5380bd18ca02f403281a902763b443038bd11da6061cb53810301ca0154561812d0dce12c426194d101c63734048804719ea024476682c71f764034862826919fe3af475f8ecb24f20374b7f40e3820604b4a6884c30dce390476980e5006a057472082c729863eec7c98cff06b23b2c6808ece817b01940d4813b1da2181c5e88ed3030e5a9c08180e500aa01d4049819b2246540c09584b10212373404480e302b606c499682f30a523af405e828721723b5a084c09302de3a8498087970161038ea8184c32246040c032803509621b9c0498ecd058e3eec02694d319fe431476592790492163486f40dda0ae437a05dc3e10996130485240a1a4123d6203ac0fd01e203dc75f8dcd1aaa06b476b807501420e8c91740a1835a3b5c07b8d5501f6396c0788dcd01fa3afc06e80bf0e721cec39e874701760eec08481851da206e405080e31d960f3422440e3895616041a48d93251a013c2fe85f72e32130415740a18776355402a803501123b3493c8bd1078e12ac0278f7701c63b547648ebd01423a5415490ac814322242e484191e4a092405041b99aaa06e42678ecc8373061476883bb227a131476585ed079a3b520c2c3cb079e0f147658ed5251a3b32084c187030613447698e131da20f2c1e282171d9502ee39d87470e721e4c0d68ed701ee35540788dcd006a03ec72d80fd1d7e03740dc80bb030e06140c081831da63b247208e132d060bccaa78ebd09a63b3c8e9841d1d2a04247654217aaa23b320dcc1b91da21cec3a387390f7a01d40d68ed701ee35540788dcd006a03ec72d80fd1d7e0374061827b042e3b3418c8419083e10841f28ecb2aae3b4c227809d215a3434124829a889f056c0ae8e41020a20ca210c73b0e8e1cf46aa805507ea49a47cb864f1d7a5bfc6868bd102ba14fc720441f81fa03dc0d68ed70d363c1c03a894a863348944778249049a0a6e74a829b1d79085e0dc81ad1dae03dc07d80fd06a20c647dc8d691e0e085a18cc3510e821e9439d8747035a3b5c07b8d5501f6396c0788dcd01fa3afc1ee846d1e0e550475e8d0d2b3a056c18b894884f71cec3a380f71aaa03c46e680fd1d7e3b3c18c8ecd04f60f741ea8f071d961074898836d11de092412685af1d2a278475e427b9d9e0c6413d8ecc863306e476887390f7a030caa982a7896212cca658ed284f706e40d68ed701ee355407e8ebf07463b440d68ed701ee03ec13d82179da2396c10b8abd09b2161c769427ba40617b460d85fd0e122af427a8ac4837306b476b80fb1cb6) (ReplayFast.packedGroup 6 0x12d425b8ed31d9a11541ef80bb09d245fc4468fa7077102ee6aa84e91d9e000c765801100be056c8828dcd219605bc4468fc928ea1c22005ce131d9e000c76580730776017c05d83df1d9a554c3df87c30e8e1d7cad08e4101c6056c0b4816f1cb6373401e80e10015038e02f807307760f7c76695530f861d7cad08e410022460205dce131d9e000c76580730776004402f8d55007201f403b87390eb256848c08e4080ef355402f80772b323c1c75690491b9901f60018ecb007201cc1dd805f02b644146e6817502de396c7208cc12c4d000e03983bb0022017c02783e307ce0f541f28ed11aaa3b340018e13096e01f476780e72aa637343e195d30ebe02160b7812e80fb35547668ed11c2612dc0c28ed5284a0d2c228839702a6212c1428c311119000e03983e52986013c00880750206000ca12842906961144196839702a63ffc883400380ea004403983e5298601f472d83d51d9a0f9c6aa83e31da20eec02f8ecf0006066c05d815b02de02146e68ed301ce02f622a92f08177066c02f95d31b9a0a9c07340038022040c027811d00ea004403983e5298601f472d8e4103020f547668ecf088a0f9c6aa80e507c63b441dd805f02b6021476984550346036c13c92f1000502162598101037501f6081804f032a40f48ff81c90dce0b1c42094d31f863e4c186807c80f313642c240738312004407f80bd1cb6147c25880791d9601d40428d550072051c05d8ecd00e61ce43de90df2aa6110c5e88ecf08e6038c216407380be01ca05dc51f08a61c9c05d9480831302f472d8075010a35540a380791d960f3493c8ed50e4e1a9435790cf10521c9205ec075010a35540a380791d96004405e8189079a49e476a862d22fe44520c4c05f017a001c36c8930817b06a40a380ff00ea29a46aa80e5017a06240bd89430731062605e80791d9603fc5348d550072056c0a3805f00ea37349188189013e1d2439e81232b323b5493c862d219e46a42b68440817b01e476580ff14d2355401c815b00be05c40b78dcd0312027c3a4873d024602f20c4c0750832107495a8ee71a823b3a0a3c0ff0022149a07fced1002252ec07f812b8e4e488207fced1002213b203cc0ff002201e42768ed081ff004428f8079802204ac1f5807929ee0d3c015838f1616149c36f844b135901e609584b101fe01e4766801100be355421c8429086e373476780e7078e3b54293804f0df64c0a095c4b100f23b34768812b1aaa051c0c2c05f087210a46e681851d9d051e03c8ecd078a004402f807529ee0d2c76781852aa637343e1965d22761dfc72d815b03763b14769412b809e01d404041018ef6554a07fc0790022041c08180ff02023b4427186df2975040607f8011016e01e4766852700be01d436f8085295a35542df85c31daa3ab41e3894a81ff00440818e1300f23b3402780ff0a3e3b4207fc075096e306c1e2826a80f3013c008905300f23904095810101fe040c70981470b364c7ca5686dd1816258a0a3c1890692017c8d483b508be3b3c2588ed32b4214ac0a3875a82030064027810120a504aea618011009e414c1a48a2a80f3004403c4101869222e41634079809e414c0498105069228ac027811c806f5684709401180be01d400880791d9600dc76783450202433c762812b14d249e44cd412b9da63b34248805f1da20ef425985131836295c72d410180f200dc76781c3020246bc09541c387763b2c1a2849100be12c489690cb1b9a00f420e836b0f6e1eec3de87432aa656640aececd07be3552080c037094212a428a812b050e458a01bc0791d960044248805f00ea025c228847302023b44534851507da0f6c28d8d550b3e3b547668343006e3a540ae937b26ce2144126804d094201d45018e1309723b4c88e82df0dd23e4c0a890c482bb0404768805f002201d4228847307da3b5428d851502ba00044ee415d881a04ae02f857d02550406008807508a211cc03c849109d246bc20794ed277e1394018802f003e0d042578ecd11fa040425884b70966384cb0f8ed28203432c6e68ecd07763b2c02f810107e21a6c6aa8ed72b32113439c87bd258104068658dcd1d9a13a41dd845100be3b541fa828501e6396c2898ed325d6068c7208e1302ba1dba03cc01100be01d425584a52c223b44766825307760f9c1f2838106e63b5413d8f97284a114442581c3050a035403c8ed31cc200140cd8e5b1f3a1fa203cc17f1aaa3b4402f8d051c8206640d1857b1cb6384c0728101137a27043108078850b18f4a618ecd00ea036c6a282791dae292c22693c0838712c425b84b30386384a13dc25307ca3b541f38d550776004403a96111d9a12ac76884ad094a1244767827b1da60a14258857d050f3004a65428580be554c3e387432b5a0a1213dc34700be12cc28981851cb659746e64253802201d4b0884ab095a013c95a8ee708e6350422b8df3219a094a135c0811aa9094e76a884b0c12292c0008ccc8387260c7694185878a039a097d5a11c81039e84e959880230044b714073ab3201cc6e680e704d63afa05ed0cd1da9004638f8569083202f472d81851da2004403f843906fa10a46aa8dcd1d9e00d40978ecd0b023fdcad890cd21e63b5478383cf00022b12097c3c5068e1114b1387390f7a0e7c39395d480233b442b4805f1d96547c81191af0d86)))) (q (q (ReplayFast.packedGroup 6 0x4b8417d846f11b905162b28fd3028a15949b48fd3257a151c2a186c50916054c0558a6700660bcc0ae82692b260a74163415d8aca151c2a1848b1fa6054c055867526d2051c39241538aca498433a90f304e652920a2c56526d219d41ff84032dba05140aa8751028e07cc2f0414794ce00cc17981ed2b0d05162b2840326d219d417d823b006607cc05590f304ed04be2ce963303de07dcaef840d006504960ff8002824747bc81f88de82031b8459d40ff866a1372079d2d5155d039e2f893b681cb16a402e40e3858e07cc37081ed03c24b3c641892f0e4e57b492a8a812bd2404c3088fcf177659dc3578d0911f6268c02e81770b520cd45ec8c15179e2b840db831b136626ba06fd5351b0103767538002817b010c64740bb919256449978051219102e61eb932e815f0ba431a807d1b65027e0928d2e810b2c043868af1014a3f344f8407d80fa2a3c03c94c308c901f6a61807d0b3601e40e9892311cd01f603c91df241a032c2324079a0c2471c8cf8f5b28d20e141ba851128fa01e478885a1124e31bc67a807d04223ab411284690822027c04282f111820cc419381050206069a04fc28f05260bd2042c211199e333434983d5124e3b7c1fc8cb30af62304178407d9eb651a478883850a2251f44938c7519e901e6288947d160901de06580cd2bba1a4a03ac027005a487a039cadd163e2e6a032cd5b196a368a02fceed22560354adc405788c64152020c7250e4e147201cd2d10af900de31692e48027006c8c380ae802314a47cb400b88a60f7441d400380be01d403983bb00063b2c005801302b6004420c842f1b9a00f401b8d5514d20f7c84f8ed11d9a384c25b8039013e1d243a2875d031e56843a68ed2807301cc02f83bb0026056c0088419001610bc6e680031d9600f401b8d5507be3b345348ed100ea427c70984b7017203849608e5b0f8605a43af812e806f566406f91028023004c0ad80730776017c01c8dcd00220fc43578d551d7e085c4154011801600e46e6801300063b2c039801100be015c72d816902ee0104079884b1da243cc72083bb00be35541fa8f072b3213945718739096246e426c8759006d01068798a690b3e3c1c02040579daa002c01c8dcd0026056c0018ecb00e60eec02f80571d9a0d0c0328ed114d23554acc882b0e7209243de91cb1dae1a8c0dc8ebe80cb000c76580730016004c03a803900ae3b340ad805f09d20fd4425909f1c2612dc03284df121e1dbc72040658022223202bc1a902b60f6c1ef84e51da235542b3877d1da61ea40be40398026002c0018ecb00e6011c86595b302ea05bc8eb82491cb6433439290f31c82060476a869f1d7e022c76b80e905020ac4398815c8027002c03a8013085e02c2009c07501ba373404480031d9601cc1dd805f00aa566406f87390e7a1ef400983ed07ba3b4476695571da61abc34d8ebf1dae0a042269059258205fc05e40139b9a004c01c807300be000c765800b002211ac2cf8041929a255201cc1051c8201cc1dd805f2b321ce43ac81031c265684258802f1daa1ef4032800b08a2000c7658f0708d6167c35186a908223b5c46b933b2b1a3b32009c0650022004cb0d8eac80273b546e680730776017cacc873b0f02037c0018ecb007a004408e804d1d2a24a42d981eb03d2026c0098f3a8017000c76580730776004403a8ecf0016040c84f8d5500823b441f68ed500720474023804d010a373201cc0031d9601d4005909f1aaa00e476780730776017c0ad80571b9a566406f841d2205015e00580411da2040c8498ed31d9e01cc1ed8ecd088a0fb476a8075213e35540018ecb00be432c0ba816f1cb639042a380e50a5636244a88a4b0d463c1a020c0031d9601d4005909f1aaa00e403983bb0082015c6e680792c4e01dc0ba8e5a80f3015c6e680750016427c6aa80031d963b3c1a287390e7e1ed43bf8079034606540cd8ed31cb639040dd91e702b61064058407980ae3734008800b00fa010403a800b213e000c274807307ea114c02b8dcd1aaa3b2c0ad81751cb61df403c8ed280fb011c0e5405780823b5403a80110016427c00180731aaa3b2c76783450776017c88280df083a056c79d85b313de3a52020c0750016427c6aa80031d963b3c1a280730776017c1ee8ecd088a01046e69599083a039c39c84b109661ed476983fb08aa068c42a40419d9e01cc1ee8ecd088a000c76580750016427c6aa803900aa023c1dd80910082056c0ba816f1cb6390407296270efa060439c8ed3100611540d1827901b5010602380110396002e76780031d9601cc1dd805f00ea384c00583ed07ba0fc47688ecd1aaa12dc01c807d01ce554c6e687c30f8e02c43af874308325684b13909b1c82396c29481931d41002e7098ecf00063b2c03983bb1daa015c768800b008e01040268dcd1aaa021674a8ead0b660db202bc0031d9601cc1dd805f14d20f6c6aa8ecd088a015c073955325d237343e18f071d5a1d7c042904880af01cc1ed8ecd088a29a46aa8ed500ae023c0018ecb096212e476984550176056c07194ab1cb5038e22a94c300ae017c03a80e50306048c39c876b100609e406d819f028a390205dc07307b63b3422280031d9629a46aa80391daa023c1dd807500ee1ce43de83a1149658847648f9f1cb63ddc0d6400b9c2601cc008800b0962) (q (ReplayFast.packedGroup 6 0x36494244bfab1e002413844b79a4604ec7014167ac961afc0b3446d85de11b225ac5c923e112ce242971b2ae2137a237c5a32e36193c307446d8e521c2c31c800686734a44004833888cb042c4d4444fa736503400094b529ea198ca6e8301089b29bc52f857314c9112eaed8a26889304140b4961c888752f40fa8d368877145c28d8c3c88731cd47b8409f813e37da09cce7b1a6a04e46fe442d9a7e5c1c70241b59a6206d44354429885210b2217c2eb22a6145c011442d925625740d98964885334a44f189f6884324d44bc441f83de12fc26496aa88072b84001821d1ae9039e163804f1f86039a0afc2fd0cce1e640af921a88031cac13d80a483ef49540fb43ff8dba406a1fec3690b690fee30286ee87df185c15581e313d10fae0f68276835306a479c40e385d6038a1f2c5271ed10f86361847d187a1c1a1efc00705de497a1c2c2e907090f5e2828cd083df0bac5dd40b98ce64f7c05c81ee879f07144a483b98f4607aa176c00705da29221d1c4650b36248a1d0c47d1f7635c21cfc2f505ee0b1c0ea921902ae01348e44341ab5e0d02126c687049904beaee812e8723530c8b84075803601d20e7d5b5039d0e260cb8a40870b22d452141678aba059a1becd6113390cc62b08330865f154c197437b8b4e47521bcc69108010dde472892e86e327f4506436d812a2e321b5c3bb1bd10d1e366897e868b025444343438196216215ac48705690d063728dce867b3f4c7a643318cd257ba197c66125850c9e0fc8e30863715746554319985652ea185ca7f1aa90b760288a6085b3357444d42bb8a06592c1b4948484d70b8417181d304d63a7a146cc4b185d07be3148673051a4f7c0f7837b01750ae6a618beb27e50ace39082afa1e24a02154d5e91a26455421d87ac80e342a403890c481df010c07742a7ab92357a14ed30122a90a6ead886870b463fdc9b0846b290d0a5e31385f2851b18b4a34837918b50a1e3309234850b1c349ad424d8b461c9c335862d049a1aca08fd37f023e4df2139c2b904e509ee33584090b3a17149698d96825f04bc025427982322e3a135cb7f05b20b74a46888284a74c04671424da9f6318a120cea7024908e631495be842f1b84b3b41f78e4e18b433586872aea4b6c35941ef98b64c4a0f5ce851cfe0f0469e41e98ff646720f3c113023638c45cb40d38832034a0e5c59d2a79070e1c08dee83770e0431590fa8373563c8158270835b07c468141a98c6653620d3c1af2719067ea7e85ce831f21d4359415d832e0bda0a9c5111875051e0a383cf078a3d0a0a3cd851b150346185833c808f32446b94039828e034401c87d30eea159491f804702a6556c2038403033600cc0ae88b903cd05763558727125e1cac06796a308d611bc358808102ba033c4e8415d83c20b147838b1715ed054e02387d30e561c9c0268e22808f051c06880390fa61dd42b2923f261a054c0cf83fd031e011c1fb83ff02b9063e00d818e82bb00749f981430e56007c0e28727294a11ac355869f27ae0a5c29394bb046605740d1d5891d150576a48892f00020e2c518947116de51142c8918d02b9067e00e80d10072159402384070a824fca023c675008e11020a9c0390fa6159491f877501a2556c203819b080600ccb3e814781a200e43ba8565247e19d40cf815302364c344bd8403240a051ca52419f80721f4c2b2923f08fe0ff40cd818f8d5610ca0a9c7d30aca48fc068847f07fa1c9c39580cf28e2408c01c877516de046c7118fd503f63eec0a1815d08d6054c431838a82bb33143658c3282a7388c0f080cf0eea28c4664815317da3d520a9c0cf1462046c71181e11e4a2a947aa888f05ea2824408830311a1034601c87d30eea159491f872b0e4e0d74068847f070e0ddc1c4837d07fa066c0ae8d9b1c02388c06796a303c23c946298a3128e22dbc17a80d905420c0ca22861102a6063c6648a31286a4a4c5528a0911a220420c7ca791f7e33120aec565247e034423f83fd02ba50948b1415d81a20df41c387d30e4e0e2c31d8565247e0e241bb803908fe0ff40cd80330e56063c970869f0d6201fca52824127ae0bc406796a31e0e3be4580414784824f5a068c04f0aca48fc068840702ba498412194a481a303440a3803108d60e520a3c039033603442b2923f00662f7c7a68371069e15943e9926100721dd439587270ae25244a659505019e28c45b78146833700b492040d19ede00e42b2923f01a20dfc0cd8e3d2482241a0cdc565247e00e40688d171fa906565258f40831f101c1ff84031f6e063c3ab419388660e520c7c4850af6101c2018fb722ea1b9c8d84085810a2aca0c2cf131dca38d47428f431e1a36620c1d5032d1244920aec6750aca101c6b196970cae055434594a482a72fe45f98bed2869051ea38892f197e52ec42441458dc61b7c31d40a7848e509c97b4039adba14e4395818502ba159491f8153014e49840a2846719d24f5c06780ad0156060c29e80390ea242d40ab81c7273e051c0fa82f52d46489c8fb88cb219a3334056846b07165c340c4cbfd197e06cc53e418582ba159491f9261047252920c1d13f2b823ec20aec6750aca1c941ff8145012e05743a881a52c0505760ae8403028a14fc04b867503063f5c8ad418384ee561c055823b006505760a2840307fe14fc016801b05f2) (ReplayFast.packedGroup 6 0x1b4cb1d84ef22dd0fce4978063169255e454443eb80c60e845a943d9870a057a1d0c9a103ca058468943939a262ce20afc92f058226840f2816100c6566c377882f02be0e841c943a78286461a1c2c9a1065620541cd8d2107090e8633283fc873705844d081e500c64d8c1b483939a262d4a1c2c815058216bc9e28682865705844d082c103ca018c0afcd13168d018e19583850582018c0af8667049216bc4f981e320d629dc372839314662c444ca939b122e16449078944872755ac003811305d2519487094ea870b199c124832b03ca00549e6860503c20ccc1c28b1086a30db417d432b8232018a158c0391a3d08be150913680c70cac117824900c60bf45888be117b22fbc05296cf0ae215cc4308be480c71bac195824900c60ac2195c161049216bcab595cf1e4a470a117c2490b5e0cac373822f2ad60ba4a32866e845f0cac03182fd045e0cac03183510c0a1bcc417880905fa09245888ab5014a00346908bf680c7181449786670666078c56e8af30a02018ca6e43518dd652ec19586050de60d4417e8bc3105e24bc333928f17b10d46302892f0cce0ccca6e81e30d7a04cc56e8a8515e50cae12486eb02c20ac60f289a105622e7c71142b182c224bc33382c105620cac835935106650cae0b0892c8563199c2d782fd0562184c83581e3154d0ac62d78be917a62f1c55887d082bf056c0f2866702be078c180860503c20ac40ad801515e6256c28794dd007216c2158c55b15e5057e0ad81e50c0a0c0433382490b5e0ccc0af892f0aaa156c158800705d251941a8832b1f110d46497854d03ca41ac30286b70dde20bc40485bd06ba44b44f38cb882bf079430283010cce0ccc2ad956b06a220bc41c87b315e6057c5f743518dde1adc5f78af3241e274a158c3010cce079430283330ab61554497906b05621bbc195c6cf2d7232a2158c55b125e199c417883910121ecc2db85910562057c5f18fa917d1057e0af878c856324bc1f98fa915d9034e06981e105620794332860506a20cac180901486570ac453780d303c219940f2855906550d461588a0b03ca199406981e10ac20cae588899485632dac06981e115f232dc5fa8a7303660aac3c692a113bd09fe07d903b000a2b9c0e2406986123872033c06900ce2b1a01ec03d01ef04640e2403d807e0bc401e8119007e0caa01ec3930232008401f803d01ee30bc0f28c3a81ef00849f1809708a211cc07b83d90cee2f3c1f58351240900f673883931b7e0464010803f049200f473790cf01fa523c07b86771cca09dc7358d3304fe01348228e6d083a0ac46338e7703ca43346038bc909520f2c78f403d9ce20e4c6df8119004200fc124839b074200f401a8e6d1a663d9c25583a687434ad477383151cd64a5c1d043a781ee25621d0c39b1a660e842568e6d179e107461781e5180d0e8687990cd1cca39dc13f83c7045255ea1c9c1192cc10d6e17881c51cee0cae0c481e51279008608c80210a2a00fc23e83d52ba60cac163811329321b7ca7982f0865714540f68ec7023200841c183730226015a010c51521c200fc23e912d235e1c8c390832b07422614010839305e2393c1d396b306b6432cb8293be804344b41d0832b0e420b14ad480fb00410e861958eeb0a2a46bc13084f887270b14932432b86561b7c8a9432b807e388c15e912d0e4654920f5d5c1006503fea4794ce80af530c2678032807f00fc49984d101fe015c373847d1f7614547a390a7024e530c67f40578a2a1b9c23e91af009a3eec0f580571db507ae28a847d214e3c0c8e8812702523f042c141838e565b5207fc11900be13441d0800701fe07141c5863b2b1239da07fc2c5007d017ea618b08807f046401f85150dce11f407f84af2b6e0dcc02f88f71266438426886e708fa4a6c33b851281ff00fc28a84d112661b9c23e87230ac624e494d8575161216b402bc2b51f3203fa01fc677023624e4373847d08be00fc80f9204807f117c49c9205007e4a6c22f85a7222900fe0c186e705ce4a6ca9b845f007e0e4c49c84d1074224cc23e84e327b212a419592050b4e484c13a805727f607aa22fd29b030600fc1c984d1074224cc37385a506aa0ad49ec84a908be54dc173832b00ae04640f5d589038a0e2c31d8e911cae39fc73181eb1d0a5cbc2bf445fa53616940189538872724e4373847d0956138cb09834908be11f402f8e00830724e426886e708fa049c0c1804f1f860e4c01992130d76574c13a4183823224e416381270dce11f41699035150e0bdc17a8563235e060c909906f2409134694d867b03ea24e4aa143a189a2145c373943129860e82268c4ad09a1144e2d68edb003a286a268c517282e1c8480943d9979e3b9c3c540f5812e1e12040c6552de6196201fc03f01ea020202fc4ed024e1b9c2898489214e017c16296aa80bf13b409386e70a2655b41ec8027003600b42688489214e294c082802f240a01e48558fef2b06017a289c3e309db00bc276811303a112de51c898b096d13ce24485ff169513b624481270dce13b48218b4b2d6a58aa276c48909da514c38944ed85d64262272c5c313451366a68918e85b3578c0524075875a0b643158a8f0b36465403a837b00fa23cc16980c92a0a419426f44d38b26185c2f144d1875655b44af84e2899f07549ab8fd68997246417b44c98426))) (q (ReplayFast.packedGroup 6 0x22c3f79143121603d4043828282bf1fbc045808f03d6057c0f082db2286095c45380391155095e0f0879904b6022404681ef85fa07bc12b42db8f32096c044808d11520bf412b82ab112107ae48a879904b60224458927f1141061e07482db03d6061c3cc81e105da22c20f5c1eb01d10bb612d8089011a0bf4b0742db8faa0b6c47a40f5923e0ccc17680e90002453c07a881903c220c440580150de64a4c274923d06ba45dc18f433385da03a4000891f229e2064418880b0de64a4c274923d06ba24dc17c431f81d20be647a850112250bb648f80e904b60c5c067800105da206441883fb0de62454368923d12360c7c27480e926625914470850511e90bb6074825b062e033c176891b05f2245418fc0e904b60c5c06786e50002023c044808d0b3651a43139511063e28f477d8deb04ca454218fd46901d2096c18b80cf010e3aa4a2942f981d2096c18b80cf05da246c043808b011e023418f85910d6e1afc1fd882f0fde2454b5d946905f224bc33f8533239e19143318ea901d2312c455431f81d2096c18b80cf05da246c047808d0c9219fc48a82f98cea03a412d8317019e021c2cd94690c4e4f7c0cf80251ec213946c942ed81d2096c047808d0da216641fd8647122a20bc33186610ee622c447589130b2e4534442425b91a6096c17680e9010e0c7c0b080072ad60ba41b0894f05f10c7e12d891485f303a4045890b12262d3c47f425b84b6234a176c8d305da096c48a42ed91a603a40b086052ad6078407a891f0e5623c433588eb25ce244c3e888f485b7023c0448665232d096e074851103f207c462580070dd6021c044808d0e5619cc8b5840108e20c9c31a92ad04b609f400080a71bad09f62ce81cb1b5e15ba12dc02f02ae0be45738db9061235020f5cc4b1229061e288891482c71b94a5697110065057e28880e881eb223c8d3914e81d303a446980f502be22c207ac8a101ea0bfc0458089011a0aac0c381eb04b61c5c0b187770f621e320c3c18701e907ae3cd87af0f1903d607a888482bf057c4894187835e21ba0afc0f5110a03a40af82ff11a5057e2ad815f124a03a4045808f0112242c469914d03661dc43f68ff908ea11e423d853111ea23fc2b886df007e145c64284e082bf249407a80e9010e221446982ff122645340d9815f0eee23143d886e105d60c7c181839f05c1057e07488d3059203d444282ff124a156c8a687790e4e19dc154803925ce247c47588f50e1a19846b54125829e466c08a810f04763ec40f59495225250da07ac92501d2057c044808d01ea1b841759431022a09ac189812505f63a846e941258dc20baca18811504d6022c04782f304fa390a07ac0f502923214b51815f11a654347508089011a244c43781b71b7a36ec6d582f31b820b2c46240f5990a5a8c0af88d3030e0294043808b011e022417b950905f646c4609912b291e0914087811500ba41d416d886f024a38fc6da80f50165049636e891b011606dc68786f902490b6e043808b011e20b483784871be2349c71f8c591c95057e0c380a5010e057c64b427d8dc2021c0458089021e0baca188db720de22e480641ef855622820c3d44f030e07bc1768db883df07bc0c3827d05b6593c20a8357278e304c17b82ed82e257a216dc45d22d109f6044808d0826594411f82c51ba507be2b395e8830f05ecaf4415f8ace043c51640e981d22492092c8bd024a225a074c72905de2d6c17683391236231409288a0804f009c0178e4f0105039e26c82db119d016648d94c302be333417594310dc201348de95ed0e4e2a040f7826b0c22404c07392972cd6409c2748003083e0b945a584c329a213344ff8f93218a20b42c88359289e57a4124817b02ee05c47a98333179e2fc4570869b01d249ec5ea8059030306040c38e4480b32b8413e8059059242443c18747043a100c8988d7886672a049c28c111f06300a0c5c03f03dd057e0af833306be20e43d9818b15fe2db44eb944106065064657836502321bc21b2c33303162db40af835f10721ecc57f944106060bdc0a589d729861adca51920f1986534c288435f8c0a1bcc08c89b086671814a61833306be1bbc66194a30a220b141d1435f90721ecc0c5815f15fe29dc43e8b6c86670cdc0c58a0502be18143648aff14ee2db415581e30cce1c44199825f0aaa31a401c8cae83170d7c634860503160d7c00a81e106ca0cdc38883930cca22bc6c38a76872700540f086b727b622bc53b86651e510d966258cc286bf062c53b8337115e312c661815f0d92275c0d7835f105e20e43d9831f06064554aa28ccb0cbe00e49cd881e86bf275c3028f810de6327c01f89b0831736843028c4b1986275c634818b023232220afc33717ed027611f867122aa461c42686568077079408c82c100763184160803b19060cac2bb892f1342018c332936302b60274596415b8c3e0f5a04ed549184500ee195803b013a1f44310861f158d027619582c1181200ec49783670c3e140430686f280770b044d081e502c2018c1c9809d0c3e00ea04ec32b1342018c595839b2a92304201dc665125e07940ad80630a161ffc1b286f326c6057c4178835106e12c440487d50f9220041af96370846109c1e894c9088e038401d809d22720e921c2c3a7169d0cae0f28119070a0f64195862107d60da41d083f287fb) (q (ReplayFast.packedGroup 6 0x54293818929762c6473d429b818602fc88a90d104fa3dec10485f50bf618042ff82cd230a5414b0a8afd022a3c5417b427d84fa445486894c309e608242fd80332bfa4a7a13ecf7b222a4344a6184f3272e13547c982c684f3477c25f4267a4720b1a12dc7291f4a5a82126d48f01e508e6163844b05e908c613e9256845b1fdcb4840dd83661f3a053c15b1966029c370823118420bac54040a781ba2e9c0538be502b632cc1188c210dba08e4656822d22a631ea06ec24d16be0374ac791df0012561206ec24d16be2ba45d38caf03fe03744e480a717ca056c65982311842321412d8cad045a31ec21d8021192a048470a84f71951096e1268b5f15d22e9c65781ff1392056c6598231184218dca3e81f50886325483681211a2a38641138e06849b27245d38ae9014e2f940ad8cb304623084393824d28fa18e46578c9503fe04841f78cad08d6383c3398c57274e32a463d95c90cd21b3460e8c8519cd056e1188c21121a056c36a86d12dc22e9c657825b16be018c6568511232a2a3c5eb85f884b7056c36a8ba70c0a5b8435c8ca9046230840108c7b125e45920adcca915d21bac1188c2104b607842888cad0c420cac377956b106e20e45f287670f66056c4e48c7b0a1e06dc08c814116ee299212dcae904b632b431086ef105e32b457486211012223c6588231184211ac1188c2118ae264c332906b195d096e65486c9046230844868511189607e40f88b5f064e00bc12d940d1962000433186ef105e576415c8a6484b708c4610863518962d7c65486eb0396167487d8c7b125e36bc1ae8c410a02315c2e290010cd229944178301068d08c611883bb000e2f945748cb30c4a096c37988370ece2724037826714ca06bc0a042678462099c65683bb000e2f940ad943e84cf2ba41188cb30c4a096c37988350f1e0eec4e4806f0a22001c62581e117ca4db45af42318776001c1188267047308e41268b5e84cf32b41dd8279046200dc7fb86dd045a10bc63d423195d21f04393823116be0a6c1338cad15d232bc30e825b07760b045d381ff000e2f9406e80ef045a008c1538c7b0dbe1c0423e95591ab50b061188b5f04ce32b41dd818b05d6085c94b8e1f18f508c61338cad15d232bc30e83bb03c60034408879104620aac13c429b995e099c656859315d2187412d867507a6315a141c0df2352460a13cc00717c9099e57489c900de32bc30e83bb0e4e19cc31994e904ce0b24b9242678c6657b45d3425b93921434654422d95d208b4610836704ce32a427f89c900de06dc9c6422d845a0b0412d422d82b618e4af68ba715d20a0ca3e8c9508ee08b413385b309261f943b48227195227240db930884b7099c0ad947d192a11dc14184930fc22034393822d04f232bc2c9810b18ae4b2c3338b5f2be2096c574428382b651f464a84f1139109e6a3e8c9508ee18e436e8ff709d24f0c53d8cb082b7099c659827918ae19941b483fd02b62194141422d84ce08b4659827918ae19941b483fd02b641ac141cc95184232bc69080010fa232a2116cae9092216bc14d8c2106ce188c141822d14ca308439389c900de0b6c3809297143235d216dd0e5071e3ac40218d9085370a6c160c36918e10a6ea3e8c9504ce0a6c7fb8caf0b26185c4e487e30b710a6e31c95ed28fa325423b8267062e13a42498ca913921f843f281b7101a1ecc3c691f316be0aa4658428395d20d9c311822d05061f8440693050b7a16e465886650b26315c14d8cae850713a41b3849a845b188c3938ff7202632bc5d3859303fe16e440887910f8208b212dca6505fe099c0f082c119660a0ca068cb104b632bc30b8a23140e372a160c27900290a0e0f18b5f03c20c5ca1882a884f332a416086050a021bcc41b880104ce41c44e44267892224ba12dca651fee13a412d8c7b120a099c610947d192a32a44e4926b03621f943b4813d024249545d342679d322f941b38cb105fe50d43118ae884b73fdc12bc43b006d09361248be515d200dc1268ff708762724a068cb1195224bc63d866311d1029e57482c9014e32cc5ad825703fe32ba053c0a705920584656851122f20b1400140a7859205846568c4b0a2207c4003890d15d207fc657862b26621cac3398471132611a4053917084af0bbc5ad80dc8453105c20841ef83de08741148eee83df3b0c78c41eb83fe25ca0ddc2671e49061e0db8c8282bf530c0f34147847e34ec8c3413b829e02942ce85c505f504de17e84d281eb0c0426940e9885a04dc09d8d24811b0ca40e2408b942e15f47b48f6300022852044ca110afa5452007c4b7001e06144cd8147078a40649854087811203d4074808b105e02341fd86d11236168c369808711fe248c288408982be03a4045882f04b602341fd86b70c0a022448a879d1141057e45880e9011620bc04683fb0da6181437988ff007e0be2097c2f100050236450808b105e03d407496f71236231436a8f790dde1884312891511c234840dd8b5c811703d412d831701d21bac045812f011a388c08c801504f200e412293a2811b04bc04587990ee6096c044808d03c204640f7825b115a4534439412f81ea08fc045825b062e03a4375808722aa461c08d8fb5025e388c6f082c702260b448ab882c825f022c0f680f5010e04645839204811f04bca2a408b91ea061c0af88eb011e) (ReplayFast.packedGroup 6 0x14c288863b1e7e1abc86686a520ce432c48188c2808b0064175804329760104007802b000e071402d8189006a005433e80bd0089016e007802b252e1cb2029c01905d6010ca5d8041001e00ac94b804500a6159c13740538056003c00c82eb0082010ca5d9297008a1024015800f00320bac020804329764a5c022810f022a226431d86af219a1a94865827700a6123c4a080a480a71b943638e010bd20d12022c899000e07143968189006a070400a404380820064175800f0056001c8d78119038a4a5c44c804309f61cb40c493070029010e373847d09c63e6426e404180320bac007802b000e14942938119007e07141629297095200d486683b8806b062428880528033003c01580070086279400c8bcf20964adc0e28843071219d408c817700810066163804d001e00ac02189e5006a2fc404880191442046428f83a300e100661638043001e00ac4f2803517e2011496780ad0031011602690cb01e24de4059811904da028201ac08700c2046402280e1058e0134007802b0086279402d851f0a4e1b9c8de8071049257a4af6803702e21abc34d920d083e0164570927b00062f540c080df050240c401a806f287101c6373807080c3001cac44019800e2524007802b0086279449e862306d6433425480190a3e149c5c4803711f50116163800f0056010c4f28061019601340038ee7011214940c48527074600fc02240898cea1b84b2693ff1e5d0186007802b0086279408c8ee7289e149a021c043058d003e007802b00c21b9404480b705a6189c96440b78b361b94a298fc3094a1e84a618a2a811301843728fc3016e02240e840b78cea4f82044c0890d5612b4392408980c21b94015837b29860222030c0b700c218cc06140b7809e003c01595ed016e0e2c05f811921b21b9c16b8db2817f00ac00795ed016e312405f86e705ae2e2a05fc007038a1a742528c491f861b1c9f080391f324ccc27d81a2816f040c0278409213204742528387256a04b437384dd08aa3b142c180bf12f9018631d82eb0e4e085c8108bba801f02dc175800f00c218ec061c409219a12b411b40899f864814b3b40618186018408c86e528d259da030c06128d21a72030c04f022612944d240538312011621480631279003e00786e50186011408c81151f865c62022d4c3009e003c06194690d3a044c2528e008053082c55f400f801e12ac00780b705d6149a007c0c3016e0bac022802b001e530c16880291c7a014c60596770a22471cb5494250d8a06ac02794b1230244fc0444053809e3f7a014c053117600a2029c11929861b141a7804f02264814416921319ea0d3cae993e1086e09d41584029922e0d34363400f8056030c05b82eb0592032417380530d82003c04380451a3a00a460594c300c201741a596a907163bbca878f451eba368c71c8eb91eca0a244ad806d031a0804222903280c31a7433c952a80530464a618045000e2c74030838b002a27740e284b6801f00a4018810902325aa42568045000e0e2c0e290f3001d032605b82d50192083c014803103b6042425286c68193486405b82d5009e00ac06182eb01960a441038fdf1f86017490295d303a2302cb7885110bdd030e16280b781861b949cb820929860b1c6d88107019202dc2e18a470861041e10486e5008a00ac6d880c9016e12d41d18c0b0a4641dc79e40c9aa62009a061c0450056001c0a882e3231e0b7c37082c700a20cec90681d30196031406c80c92152030c017805d21ea041c44589dd0c0a48f479e415182a2064c19d82c682a305440c9c6e105ca409ca184151858e011401594c30592409c17286e700b20c441898195052a337c29284fb29b5041e255852281930114967838b1e6635fc1e285251e79030e2198472805700ac06480c30b56041c122845881870324a6183490186006caca8151188a5304990962d06f243220a8c59d022602da064c34901920544061810527e505462298106821300b400e819328b9041e00e94c306920ecc1d893f908fa26d41ca40c986923dec06480c707660ec408381ed1755041e01f80c3020e5ad441340c98692032406b831326b2054411d80c28193032417d82f50692530c02781050cee00cc0f68bab04ea04241da40c986923deca61823b0186041c363920500ba1a742768677259e0b14a3485bf165d030ea61864a8057030c1aa8353003e00bc0158031134638047ab40c388a6434488a80c3054e0b0413e82db0192082cae684d522360a8c23980d52aba0bdc01c966485b71334b0a85fb2b9909f62f385f509aa5732064c0c308a60324a6180da819309f48689115054e0b0406481292b9a08242fd8601230a4a5c1758007022a0714940831905b50b06003827d0d520b0483f82c28583001c06182c118c6048c9eb42c1800e0a9c13e8453222a4a5c86882eb007e0b0494c94c12c2a13545ff80332b9a17d4105811504fe52ec16dc1a30c0a062473d83cd1a710b0688a90d108a617ecae681290ea10a9e22980c329864c0214dd1850b3607ea061c0bf222a434413e82eb1ef60a6c016801b0912049c2f2800b2236122407e80c3018a02fc0898105294a4a049ae8527215e305a14dc29b017e4454868827d054e00cc82782c5175659f415ccf6b01490a9e13e82c501f6030c06280bf222a434413e82eb000e045458493df294a))))) (q (q (q (ReplayFast.packedGroup 6 0xf3a05cc0b91fed01d606087270142022c33d924701861b142ce94c303ea46f44d695e50a6a013c8c080bf086a01d2061c0a11b3903060508980817f1d8499a854a816f4da419e40b380520cfa050c635002e18cc048cffb01171cac33d843f0e49022638790f8810f09844ba40758ade57a2038c6fd0dfe368a035d5ed0c72005a032c1ef00c9017e63186b280a7005c02182c50a210106014882f0d92207c38780a68057046452740298c0a1bcc91e83fb0da2181437980291972143c4eb40298c0a1bcc274802900ea0102014c053007e181437984e907f61b4402d850b005600a45b680631985016e65b806316c900a623e8f030c5e0eb4853802902524b8c06692330b05014e302855f0de5010e029862b0085014e37282c706ea530c2cd94ad1171010e2cd8f5e802f010400380530086005c17580250c22003c02d923d133604cc29280a5101e2ef40e2805f00722ccc51a405f889e15f4744405b802e0bac0208007008648f4007899b0a4a016c01c8da1142e15f45de81c51d11016e00b82eb008214940218c4b001e03bc41e94c31336001c91e805b023204943f58a170afa128c7a7405b838a1e1c00a4043802e0bac0214041802e0bac0078c3b001e009402d801705d6189c617806b0b2a197ca2d94c300a61844563800700be0104a28884f00e2078408a8bab14e2043c6cd4071800e2b1c617865f0b2a0104077899b0c221bcc427883703c21d9c2938bbd038a34e409e86af20050106020899a80d7003c0298c3880b7003c00b82eb004a18ec61d85111896001c0078025002e0bac4cd863b00a62b1c09985c118764a6c49186c9125e231c45288db183a2362029c01705d6009403580710c76016c029407180d61b9c00b82eb004a530ca2d85a3049653e4ad886872532090c2938071010e183c13e83132949021e035824b002e0bac01285a32b62149ca8282d30bea254a038c6e709660b4c237406b802e530c03886e50b4653e44a095b100d61b1c0ec80c105ee04342a080330236123a038c017107a003c60d82eb004a266c00386ad0c762e4402c84092baa14940e28bbd1cbe3a0c6ff85df09723a347448689127501ae2d1886c80b707e40f885c12bba268a029c6e7002e0bac012863b08125a6c1c6859d0f41005e163804d002e00940f0800f03fa016c3088ac7000e01ac31d81f518762ca441a878f0456014c59b406b801e009400b81d311c601ac37285e90d8e3ef444f8faf0dca005c007802503a6238c2f486c7113e01c431390a880e3009400b829f03c201ac02d8611001e4b3c4a38c2f183630ec4d586d3229230e2035c00f11c6005c03582c703a6043c08a805b004a268ca6985e90c7501ae373801700b6009403592cf007e0b1c31d81f30bd2570a035c017298601ac163804d03a60a6c813406ba986005c8c78127058e0134a6990a8802f005c03586e729862d2c02d80252c3a5714584811b19ea18ea00bc06b0dce530c1728b4b002e016c01282c7022a534c31d90c51c22135434d934c80d701ac02d802513ce5b22035c00f1836016c003899b2baa14940e28bbd1ce5005e02d8025259e0b1c026863b03da1b949cb82e10206530c0d080331b36516c00b405b804a184400780070dc2016c96782c7009a30bc0f6806b05ca040ca61803319fe41bc038803f1346038c08e8591224e04ac2748f83181101c63708a5500d7016c16381ed006e2dfa02dd1bd29861b841638083284601347c990a90d8a1b8439392550e0e039c8d1405385562f0a022c0071785010e0078c3a805701ac6174025abda003c61d800f005600943028007058a0112020cb37187216549078bc2806b0b14783402b801e57b42048c2f00a60464012804307161814a61825129761b948f882c51e963c22012c00f158e00d4a189297004a19dc02081190812149ca5d838b1c9200ac90c8f6d04e21a845ee4041806a19dc01292972862003c563800700b654e4963967d0716010202dc99b038a2ef4b974025806a19dc49c800f2b7e30bc94b9431058e266c5638007004a07145de972f10ba0b4c104920503a2149ca5d805a804b4a5c0078ac700e2082401286a3044901c601a95bf0dca0464a1894bb0a4e59dc33b89391c22043c08a800f00ba47244d181631282449c0454035a86200d4007946900a630ba02dd655096d014e007805a806b014c38f9431001e2b1c003803503fa054c5638c2f00d62f0459a83ef1999016e0358c3a806b001ca619297044a40fc459972f006a0464616852729760e2c7244053801e2b1c94b8053044a001c81f94c323de03f41294053a862003c61d82c705a64a5c007899b158e001c3028511185e016c1488ff500a6324a02dc05b058d01ae0318b3680b751ec92786ac80a7078c59b4045933607145de8e76808709449ca8119297500ae0078ac7000e0b1ca18899b0082149ca5d802b1c92175c1699219096e07140ba90e88083003c4cd9431058e2b1c003803f0232149427d81c51c920b4c25b402b810e003c4cd8ac7000e149ca5d8da31c92585c02a806b05a60b3478c84b7184a03e40e4819903220f9200cd0851991003e00c82c500820064175800f0056010ca5d8045252e226402989dd00b615b4137405b8d5e102486686a50fae432c7ec8d8f04ee01bc54940538082003c0158019008a4a5c44c82eb022a) (ReplayFast.packedGroup 6 0x945c385c902320a5c0c0869b0d5e3e8417881c500062b845e78949127e08741414181a35253c2012c18d004a03ba06fc0ef031a1844012407781be063407782970dd6102403b40df800e01140c08bd90a0a1bb441787dd01be06340778511008a14143758409052e009419d968110ce029a06fc007030201140c68c4b17b21414376882f0faa1bac204819080ef011406f8007031a312c588943d0dde20dc400851103c2064c0d0807713e62f1457941a1a87a1bbc41b880114162f145b24193800e06346258b110a22078456e807716a506465e58bd9164e28cc1b18330831b00ec03741818daa2e02037c00702ea0464037417796d6510457c4175820e2eca037c6eb000e0114b0282f113aa2be494b806f0a4e35ea05bc59d0cda067c39090fb0e5602dc0ab92e1236227e42c240bd8cda073c05e4173847e19c417a83a918260a846f141638e5609ea0adc2bd2aca08fcb82817305f5054e1748337060e1b941354023802e008a0a8c1f50356043c33d82c7001e3b6418e823b28561ab413c40bb8b3a02ec204413da9163684689400f808a001c0078e22826f0d9c0224133a77642f2097c72b046104a6924935f061a0c3c093d2e3002d032600a81e112ee032436086e5024e0104014882f101218140974127826e18645ed40c992ee049c302801702661c6409b84fd132630a4a518303025219942308235127a03248b08be6826f00540f08029105e2024302812c8267530c4bb801503c200a441788090c0a01040999409111e16dc517859103da265a099c9770082005c00a81e1005220bc4048605132604be02c91c1281104b6b348c67111e31b2094c6051796293c63081b322c1049e3758015007a11f43739324821316ac01682452e52512c9ab4107859207945fa8109059207945399409020e175c36a80cf102e4f149a7916082130b240f28a73020e175c5b5810910721ecc24c8af882131b549e286ee820f0b240f280cf020e18440848a73024e168c16495b129f21a1c2038cb702b606cc4388c9d2b1e141a093c2c9019e0424aa482c903ca04360698c6682130b240f28cc2820f1b5416481e50dde20e43d98107281229cc9a78324820f0b240f280cf15f2330c155954916d503c618492e2816319dc17d8fb504e209d415f816f1d4200e405840e382be005a070d1f9002d02f6ac795ca8153069478e91b0808b001c5e1804501c21b740548317158e02f40868c2f1fee00dc0fb957309d210bc94b8c39014e513c60a84791812128c1c78c43092e089c10d80f11aad02f6613804501c228fc083855b158e038409985af0d9607dc0848b3701c602f2084c1b30ab6038436e87271fee00dc274842f2892305424d886709465b7405340f995aa3a4a05ecc1d1335011661a8109008a049c61c80e1000e005c08c8d51158e266c60a80a708f2309c28180750e4e43946178eaf1811011651f80bd05fe011205eca3f024e30e42cc810901f202a40708133021a30bc365865f103e1eac5638617173207840038bc3017a266c44981af01e20a940e28d30824f001c00b80e105520422086c07501c104260708075158e03e46178045026604dc59b410780ea30ba07cc92f184e046495440a981c21c8c9cf80a901f23022054c0a9186a041c56380e100d601d461780070266043409b8b74820f19dc59b40f9958e03e433b872301c24e7c03a855d0ac2041c08481ff021a000c595836f1879043656380e100ea30bc7f08044821302a460881191475041e070806b1706046450740f981c2001c078c06b2d4502a607086770cd6001c052806b2d461b747fb862d0cee19ac391939f00d61c141d7945b0822174436285a722ea307cb328543098a1e22051c0a30152455498091872e12052c19640e181f203c40708007002e2f0c17e8d13166d03e60708c3b000e005c40781e5051903c661d80ef800e005c06740e1802e30ec0708cba81c730e43318b3681c3038c61d801701c1039e771837c81c730ec00b800701c62dd456380250c4e2e1c5df81ff025d038e61d851103c22b1c6258017081200943138077166d00966258017000e17cc01240e1807630ba06fc505293d03765ec889d0eda124a066c70f0aaa207a064d3150b1502fe0e28cd8817717146cb402580ea102401280cf0a2239340f080bf019202ec17e80768177009405d8b6516da2c4c50581ff0366071473140c980ea2b1c5878aff158e02fc01280cf21f60d742ce80750812405c41788370fba200457989f329de2b44ab3803929ad02fe01280cf1c9a01d40128ab517ee2e041788fe48177186c3128b3080ef50f415580bb2dee01dc41c8a1d01ba2eb205dcc35197229dc285936a80ef216c84096f680eb01d439386330ce65a841ef94c30d8203242e640758e4e18cc33980bf00ee01d48f787270c6619cc06691a10176518c72340cd8c661c9c03b8075058603260f882c5163a1c2c1f19480817718cc33983e30ba901de31986730e4e01dc8d082c50e1502e6273851e80ef19cc39387250ce618cc39386b300d602e428c85170dbe01dc05d8435119101de22b867300ee032421a82b31fb6517467f91c6819343ecb3640b98ce618cc39386b300d6073c53480b9018700d411240b98c661c9c33980b907c602fe2ea85cd0d82354a05cc06b017229a4319851f02323d5c0038ac7094e)) (q (ReplayFast.packedGroup 6 0x41c0698b9280fb02bc02b88a280df029c49784610a5e341c639405b804a00ac000805700de196c057805b00fa0002057c057004a00ac235806e80b700043438057004a00ac0ba80010b4619c4329840d047a57cc02e40598056043202bc20f00ae009400086e50b461b1cad883f708ea00a441787ef0056016c48b80a718a2016202dc029005631f402d80af0c5e06aa057d5b10b461b9436385410a7653e4ab7886105ee576c823801480fb264c0d5405b906e200401584610b1232da02cc4610a59015e0008d210355014e08a81f3002901061108d7a804b000433695dd0b4651a431393df29f21a1cad8819f03aa0d2c019802503564cc402989930d6a02da012c6872df9000601280010082015c0d582e92a7a18d403e81cc804b015c62580010232016402b8001004a1444375805b0c82066c919804d0dd2394a02dc057035a144202cc001004a54bc02b400180ae312c05280410002015c339802500b645ac288856f29860582000c04100ae000437580af035501060678057189601642a6820f283e010409dc0a5162101660d5846b0276015c62581ab00b22c4462580cf283e01066258511035600a441786c9103e0104490816183360c9a02cc37700b104ee87780570a2206ac0878326825b25a4022405780ae00040158cb714e627540d8850f0de620dc400802b196e06ac23594c918cd022641b880119f1015e01580a50cee022402b80cf22d6060c2b380a71766321c36a850120022ab44174057814a0224096813b2986015c09280a6827719dc8b5872b041a2d9c0b69520825b00aca458039019e029c014882f155a04646434089805632da02bc029105e1f7401580570232219c6434057805604644e5403b80ae2bcc01d80a500021b24a9f8b03152a27cc331872f0602422441786d500522a8a01dc1ab00761674aee80570dd602240b186350e5611c409784692c162464b0180da81132ad402b8a95007614440f0859d0cda2bcc37586c901761e546d7938713e60d7456881b3023e026c05f405b88d6009202cc1e7125d015e0158c4b15f100ee57c802b841e00ec00a813b005611fc24184810236015a015c13b102a00ac332813b041e1814014882f1012046400a81e10b6e47042c891cf00b100ee08c813a805704ec08c81e5041e016c0158129179500ae01d813b041e016c33b808905fe00aa044c20f027616bc375805b062e00f46268c6109ea1b4c377882f101220c441c8089014e47b400a8a4f279a0784190921d047e04b2044c20f00b61b241c289cf011100ee302803a8277016c1d081670c0a00a4417880903c2058441b8801041e05bc09d8bcb13521424497907118c105be3028029105e20240b381e1111e016c0b787192382322caa48c8882df1814014882f02ce0784388820f188e2aa464141678356016c10780152bee0584092820f0c0a00a441787dd1012029c0c6816702de2b720c6c029105e1f744408867188d05be37585af00b6083c00a860502c20b1c33b8115014e08bc0b782a50416043cafb802910721ecc41787dd1012059c5ec83230606063410486af2e5d08260b482f6831b0b549e886ad0c5e38041048ddb031a37120b7c677058e082c13b965d02de085c698422f805220bc3ee88090c0a083c117816717b2320c0db89b6845f00a441787dd1102219c5ec8f8d1905085e16682f6841741b482d827682c304a402d4153a986119c14e4063aad6573c0a9405b8416016c0318b710cd60584014882f101218142d781ab2ad6573c0f08a450d0e2db48e0846b17b5082e02d8161005220bc4048605111e0784ab541d78a86029a088ce61014d016e01d8063042e016c1178111140215841078b3c822300ec031821700b624bc38b80291062075c3648111014e083c105422f925e15642a7855b014e08bc088d1ed0222045c3738c36845f083c4fd405b8b5e016c031896b007600a441b880100c608bc5934217807600a441b8801105e018c0eb86c9042e0a144b38b2316c208be2879070842f0294107803b005220bc4048605002a21a4535420f88d606aa105c0891bf62cf2101c14302960bcc566914283af2c44a61820f022a043c0eb82c5040600cc10b820f03ae08d4168810f04160454a618029105e1f7438d86eb045e02941969345046108d608794c3022a082c10781d7058a080c0198029105e1f743759419014e085c117886704632f6417e8b52845f261c5ab4217934616a4052420384060b3415c41d7822a083c0d587190b5e0b1c0f081fb03ae074c83580590dca4fe44f3939709aa2d32107c5af0dd626840f282f1192e0b1caed9423009a07ec0eb83a905ea0364117420b82322c4209dc66507d102ee09d80ba816f19b48c1954d0816090c05b805e840f0b241208ccc840303141a141f9a4d613c49c54125824a35420edc72b03b507be23c85570835076e33b92d281c3038400b41d9800e005c17841d197fa07640e88cbe83b3076401c80a683b3046410a8cbf191a44343fe925083a306dc4ee41cf807237b20e0c007089254220d5c0170049068636590a28327090c1c8418b85e206240e28e7481c3267c28d80e10315064617489e6831b1b144d141818ce2530c8aa823f053a232c22d40ef8dd614442ce89231571037e2cd911480ef1594053402581be063428881f901de001c375804500ee) (q (ReplayFast.packedGroup 6 0x112013d0bd0259004e04c80c1012a022c009803908d602c400b81191f6a0bec0ac82f1004d004e04c80130182079c181808b0346046436580fe8027026404a808b0026012401e893309ad012604a80a1002653e40e68677013a530c18982fb011e050c0f3859300925c14b2882bf0ea248540f0818106fa35142d486571dee0fdc20580a7029a05d42988ef30fe218448f54049812a0264009809d05f60c4418994c30cee028c6ec8f2d04d2012405592e702ae051c61b88b703a658c434c8f0701c902ae04a80a100260274a6180a3011e079c365808b0606063407d409d812a004c0458c13291e02ac0928c81013a03b42074125a6f23762076d4f90dd241ba055c08b012a19dc0554013811619dc00940a1812a022c33b80a100272d540768153013a04f400980ab84e60ea2009c109012e02ac0198105002503b633b82bf2399028604781e70cca032204cc0a1125e02540458677298602c40f081f503ce03b409280a7024e0ea40b9827300a602642ca8162824f0254a618fb5024d058e06481ad084903b604a8fb529860284045867701da049e188812681ff056c07d40ed955e03fa050c095011600e427c92831b422aba04ac23f0142289c0458299012a003c99f8e228143028411f80530e1a0bcc04a80ed0606022c00b809103ce1b2c32f80fb228e0494007816304ca444a050c23f00a60bcc04a823301da022c05081a9228e04940f380a70b2a02cc06483f9050e20743ec87f51ee602dc01e81ad065d0286045823f00a61c34181846b0142079c0d186cb01f5028633b80a12bca574ca5e40fb8166033c780808881db022c07681970cee03ec18a950902d609ca07dc197002e11c40e440ed81160712068c0fb25c610240e3408b800e022c029823f08d6022c02982bd0f4e11c4b43867702f6533a045c46b08e2022c23481792ad228a413f408b81a20794a9986110116079c2ca818303b603b40534179a4922462076c0af01660aec06440d181a218f415e872b0cee11a482a956902f21d4c07641798e4a2ec40bc8ce12489034604581e70b2a492415e872b0cee18bc0f6953308d611c4234867f0d1e036c068818303b62ec40de90b919de064c1d686e309be139c36281b90ba1064e0538175032633dc06440d18e5618bc23895330d1e492423480db057a09fc06841ed8c5e11c4a99868f249211a406d830f28062d9a000c001040d079e0008cc883a300040e8418b8002062a00cc0010031079600089dc810b00040424189800206220e6c0011999072e0008f0a8387000456541ad8002287a0d5c001162d068e00089ec833f00041ce419b800228c20c9c00118f106360008b2482ef00041b84175800228420b7c00114c505b60008b6e82cf00045b441638002519a0b0c0010879056e0009470829b000462a412f8002249a094c001193104360008b44820f000462f40f980022932078c00114d903be0008af081cb000458240dd80022d42069c00116c5033e0008bfc8193000463740b78002328a059c001197d02be0008c8c8113000453e408180022b3a037c001156501660008ada80af000452c40538002333a01dc615008900ae0008bb8805300045b94025829a029a00ac47f014d000600080250dd60054a0780ba804b00a401281ab002a0004375802b0cd6325c711897505ea0ea460982a108d6378a015c0152916530c106897515f603c417a4029804a0054000815b1a250096000866b005220bc3f7801529860004015803b00a609140128c1900b9009600a81150056000400a8029105e1fbc01d805700a6091445a8b79004a0c0c17b8143023201ba02bc00100560054014882f0fde00ec029824529860392029c001116a0bd418180248077530c640823f0146461c05393592e0a050c0a587510d1221fc32b811707ee2632012c02910721ecc015817717e9005602b80590252014c107801500b207b462580010cd6015c014882f0fde06ac012803b0056455411f8619230e032427e8b7f05a20b3c6b686c50286071449e8f1700de464421583ab01f1014e107801500b207b402980012986051a02cc20f010201643758081041e005402b860503560004aee859d124618d40e58ab90a4207140d1408181020004335820f002a015c30281ab0dd60ba48b58563171257742ce89230c6a36ca040c0010cd6083c00a805703560224ae7812f28463c940fd85ab0101022610780570002530c00a8029105e1f7430281ab0dd6071402c859d12461e5431a80ef0396335c2be835d1ed23a2c06e8305035e113203ec02f064e508a02dc0d90325015e0128057035600ec02d861b1bde070c2af8c8914ee2ed41ae89d719721cdc24d405b80ae14440f0802500023934625859d035600ec03e8a77141629bc50e894503fe143c7c8805b105e20d452d892f0fba1e3c3ca846b0c6a08ac1ae927d1f0e374412a882080fb015c000859d0356009403e8bad12e602cc287882f0fba1e540e5835d09362e6a03ec057004a00047268c4b035600ec364808912d6274c4eb81ff016620bc03e846b1351022602b80010b3a0094a1e81ab0dd6016c10a86ed105e1f740448c8313b2126a044c025287a0224376407d883221e4b5b809b19b5016e00081cb0355015e012802b14e64f144ea8cb70166143c044402580b600940578057000201f401586b5173e) (ReplayFast.packedGroup 6 0x145408c809d03ce07342c986cb08d600840b3847d095e03fc387871d17321de430b8a750396204c077406f8a2a00fc9a4405b813a039401480f50111002e28b803f0dbe31fc005846b00de046c82294170e420f74b6b400b8f96145c01f86df18fe11f4005834900b64302005c517007e1b7c63f847d282e1c84b6b8335001501be70786df0a2e00fc23e811b022631fc95d86c680b7035c82f9518807f038c373803f08fa046c862956b007e005c08c847d0dce046c02d846b02ce02d40e281770051016e8629430804b30740f2401f802602ec08a805b00de004c05294c301da009407581fb12060464290888d003d03b6009866b0149016e0378013014a016c79294c303f60bec09e866b01d700b401885ab020d016e02d8013014a530c16381191c46043c356832d1ed62de4290888d0cd6007e037801f00b603ac0f38667004a02bc3878ce5005e058475b916d03c60402037c013022a03b40e6806f03f611ac00740ed8026530c05294f92b620914202805c80df329c07680af004a1c3c02d80132986029407581e70cce1b2c00e802d00625ca41228f0f10f6050c1fb8203024e1fc417e880b001a01ba076d0e50026530c052869f022e23e4488836d10bd007e00f892e812f025c0ac40ab824a02aa00fc013014a007c076405b80262dec0968abb014a016ca618b1525c504b600980a52d0e576c0b882fa824f15447c541078066091445b865908ba4662055c13d01565ca4a61805c82030bf403740ed822e15ac09e80ab06a103ae0098028817702ec0524025827a530c01240e791160792012c1250e4a004c05280e7004a054c056815908c6399a073d55d05f500960928013014a02acb9480e702fa59cc669803305f60094093810318d65b2c0d2815903ca03ac32894ad098e58c444540e7824a039c05681992161039e00980a501ce0494055972901da04546698033291e0bec01281270ca24a6449d40ed82ba036a073c1bd037d02ae096814f02b1004e07681e7025e039c05580c90026552416c80530b2a040417b814b022a0bd46cd8233230a0a1c01787f3016d039e0738101827a03a600982f681cf039c04a805281cf039c05580c881cf03b40f38013023207340578479083206b432f82f701ca050c403930e815b04f40928162815757c40568727002602aca6182f702925292068c1ff005502f600c802880ff369c4668d2a800b00d430880050dba095c25d404f81fe075a01ad4c3017a0dcc08c80351c9e0b1433b95d3151609da01ac005009e02f41c183d501ca01fc30880d121521824351803481a3184400280bd07aa530c9c8837b08e211a42568e230e56132c48c820121e64f9205ec04f03ce029e0c180e4809f0014a97800701ca0014a9783871dce4ad4339840928d201fca61861101a206241a092391d261a8c5488608800b00140e680e5038606341c081e6807707340c680e4800b029c0028cb90c2e2bca002c0a700760f8c236800517ee185c55a4005817a029c01d861107c6212c236847108d21c9c24f96d7009e0b242c080e70c2e00144ad40e793ae06dc27b812110a620f40e28dfe817b029c30887272dae327c30b8ae4814f01d44ea861100760f8c425846d009e1c9cb6b849f08e211a403a8581193a0b245fa8cc3196e00160749317000a542201dc0a7015200ec57f40a980ea2be2053c075031a060c661404f80d601d4053846d0a36013a053c6110e4e127cb6b8075014e1604073804f015202f41f1884b020203dc074410192e2185c4ad40e989ee06dc74185d90bba3a345288e5e81cf01d45d48617153902f654b861716f902a654d86171741029e5da86110202146c00b409181d210b471d81351b49013e027803b031a2a7a027caa103062eba017c0b30ae602da00fc54f0aa6041a00dc02f003e006c0278f1a805f029c31a859d01f64a64aee802f018a02440a78007291e0bdc0a38033048a0ea2048c0a70c6a001c05381c70b3a03ec94c8075230618d404880bb0d2a03fc0dc402f81525774017805b0996054406d40a98d12054c8c1402f8b3a03ec94c80bd2bba00bc054814d02a2039a0a6c0fb05f60754121803301b6053c9708156815303ecaee969b1ed6077c5ef824301b605440a68156805f029c31a859d01f64a6403a802f056e02a20e3c07501c902a60a382f705f646c40548c310222149a053c59d01f64a64aee86732d5217340e3837f06ea0c9c0a382f705f60724a478c13049a02a40ab80a72a824a020e4c47108d2132a0e3c075081219cc2ce96a92bba02440f8800701ca39640dc411f8d9a047a0dcc0290166022406794bb05561d92022c3c1008906ae1e2804480db01b402241a9878e01120cbc3cb0089064e1e18044831b187402241838c4601120c0c3bf008905ee1e6804482f30ef40224175879201120b9c5290add05ae2948582814f151405341638a8e029a0acc549014d055e2a580a682ab101c05341538816029a0a8c155014d053e20680a6829b15ec053414782ae029a09ec14f014d04b624580a6824f123405341258ace029a07fc563014d03ee24280a681db530c0a8409180ea0242060c4510451016e062805a817b02f472640b188a6443a055c67704e5028e04e81aa8143038c711408183c6020204ec0b30ab6022204ac01322a9023e0038188809335846a240398772)))) (q (q (ReplayFast.packedGroup 6 0xa6000801f0e421c0c3618028803f000431c801300021c84016870700161b84ac086dd003e11b42b581c50ad24a5ca6a8f571116256c77392b50d5e00ac18a89f4805f00ac4ad401f895a000439083e1003d00ae000846d038a06d2014c4ad003f12bc81182ad003e00047fb846d20c2004cb3087230016038401182c52b0209e40e28639209a1a8c012895b1292403c25b80910272027c2d985db15e900960e295892e5d007e00080ff0e4211b438386e102264e9495a959f2361004e03a8000801f57a4000c013003e00040af80e3001e002c17884fb0049005604980968027003c00a801300510056124801f005600040058015005e339400f846b001e005c0c54015801e007c04e800108d6079c00580150026066c00b94c31c465a8c0f0942301064c9402680330d821ba4792810905ea0ea40298c1305423d543089444805b002c011402b811200a4064809b017a003c06781e70d960624015825f05560392015c00f016a02fa012c00f0002002c292803480330054027400f80c6022c0128001000e057c005800f0dd2006400f94c328463ff47c9802d0029009600c80010016003c37494c3000e046c42b80251ed623b2012c01f0002056c0af803f039900660898000801f0004007800708d615e2007c007003e022c000846b02be079c0ad81a3001e00ec014809d0d960c0442288470f361ddc072816503c6050c9da825c801f022c00f8089000e11ac014809b0191003606a900a8003003c0008025111a0064ab580252b0214840b78e2680030394007800d00020064395800d14ba000c10a8025000e18bc2908fa5008236ca006c025111a009400c892f011600f464180d301de04a4015847703ce51940068494807b02bc0128019011600a407280b7005646fc0f39465001b1f84406800d03220732015c019000e0094097872b0ce618d40f883270086040c9fe81e50a423e946d9804106150006000802a801f02bc059800f0077007c044400f80320794174808b0362003c01581f9016d009600c808b001d006600980290032056c067892f007602bc07280b30d9a009200cc92f019e012c02c803b005202bc07286cd055600f4ad894f902aa08cc387825903c251a400c403d81ca00a4067804b00b2073401e81e72772007c0c4403d815e1b34014892f0cea00ec70484db00b60224a5d87ab068e03341ae803c80b7382426d80e5011e1e3202cc01f0335012e00f819b01ca00ec06480cf005202bc044809b016a06243c687ab017e3ba201dc04b007619a4014403b80760322025c03b0192199433081e700a607d4025403b80b2022c01d81e70cbe014c0e881ce80b300ec0f38667005100ee01d846b000e005c7fd800e807700ec02986630cba11ac00b8ffb005100f60aa859d00ee174c220801f144100ee26d851d1816136c00b80072d460a5c0e381cd172200ec0688ee08077136c0cf4035838a06247394021a95e327a00dcd3d1cfe011474240138036079c36580e90286004c04a80530cbe056c05980891aca033a00dd4c3003602647fd82f7002e04147be401b83ea0282007c01f298600f400780791a4253e400b80070f99003e01e8021001e001c01a9686801f00a401e802100361c3c2ce866b2986002c00781e1124600ec235879506ba02bc044811f019100ee0e680e50076033c0c4802b055610e43c6400facea003a010c03d0016008202bcf0127963592010c02103ce073401480572d0e01dc387805a80af079c0e680e5019e06249dc4021839a01ec0f38593013a0164010805701023e0c034408183ca015c2818961060203c202cc6bd015e0c6c064402182ce079c2c99491108a2034010805880f7070c0f3405980b2134c06e4069821a0c0407c405780ae0c0406e403d81020b1c0ec803d01020b1c05194c300d201e40b6800b29221b8c0cd862f075a2d341d7881b0d8a169c3478fe922ea307c06d8303011a46040c4807b2e5e0212051d47b2d45020602994c300d201e40f3859502da002c01e819b013a07840768f55010211ac0d640818306028a03cd45b28d2166c98f88b880d300f4a61800b039a01a4040863500f23f5408283268103014c07280810cc600a2040c19b02b6023c05780890052033c774883e80d3056c01fc05b03cd00f6a6180070e5600f40058b892cfa30144cc806925c500f6005925708d618d40b980791faa051c19340358016006c26d81728043592c2db80810219002e010800b006a079c05380e7001602ec08c8035007e00f4983835a817702ec0058035004200fc23e800702320d6c0a2932480df417c7c240358042002c01f847d00de02ec20480f501d60b1400381c5031200d473b40eb8ce6538c20484af27be001c88a80ea81eb02ec010800b081201bc01f847d0b8217242579615000e03ae17881c5031239b4737804514d234ca073c021000d02ee01f802100162aec163406f80de00fc0108007190901be00580210952498c25687230ba612a42b582c5000e4a5c0e280e6805b00b47eb81d51f6a567a010c15f00de002c01081e7039a046405d871500b502ee0058021017a046400581e7039a164c235802102ce03ac076835d01760792076c5bb10221ecc0728029019e06243c640eb801603ac0f28119013a079c0e6859308d600840b38b21017503ae395870f02b603fc8d540bb8016) (q (ReplayFast.packedGroup 6 0x406a80410096010c01f803916b64c5c01d804fa96e274a01cc03f0096010401c8241004100fe0258039007e013c028c0031d4e00dc000404f800207fc01b89d6809701044ad803f0049010e00080c500720104ae38003058e42fc00b829303fe3c1c3188021007e275a020c0010072035406c816b00563c8414995c71e0a000c02093170e52342c7d1803d1c5235f410e8bcd12b50106000802b1e42571c00182931e0a031431f82c7190a42fc6be88bf12ad00e601c8973007f00046859317018a0b1c00b90bf0a323214445403b80564184037403981aa03640b5803900563c8406a95c700060a4c78280c5026200ec98b803d1afa0874551403d84b6000201dd4c5217e0b1a01cd401175900d663481ff172900b631c80008057000418182f705ea0b1c00b810503aa00ac28d961d02e200b4af48ffc805b000400b94c311e618dc021402b80024e9400b40298c5a0002012cae50ae62bca00dcd731d56088c77e4017a52e001c00b803b004a006c030402580020094016802900721c9c21b92dc804b00040128c3d058e01340148007002e3b9c39380750e0a0ea401595db03760abc1cc40258002006c012802d0052001c00b800b007e1b5c03a906112b632144a48ad70bd639e40d48d34803700940168029000e005c08c8c85252e256c01e801b0082011401a86a70bd606a497c4045a89e0002021d0fb1e72029201ac001006a1b7c08c94b08083001c014802d004a046400b8c85252e256c01e801b008601046c840438002001c014802d004a046400b8c85252e256c01e801b2d46010c0c980411aae363c68d85dd0dfe439477392b50d4e0c5469a8d83059608140db8a9c8087001c014802d004a046400b8c85252e256c01e801b1b1a01060008119289e00fe02080008037006c000804302ea06046ca86ff007d010e0008d9902f201c401fd0e500ea2b5a00dc00106ba05ec0cb80451eba33f437f813521ca1a9c00d403d804a256c94b8017000e321408c802d00520704586803d25fe06040bd8d76807b000416380350dbe0464a618fc3145647c201ac001004a256c94b8017000e321408c8c3d0382147c445402580860b1c01180010086009408c802d00521b7c01a8de52cee00f401f82191d6a0114758403f800200f436f8043004a04640148de52cee0b1c01f9297005a001c00b8d991b2205e403890e5256a14dc879403d806a010c0129297005a086c1108d4b030200f2021c007002e00fc5578087004900f600080290dbe4a5c08c8de52cee352201ac00100521b7c0129297023200b400380172d46530c0018043007a356401a81811bca59dc6ab403d807e00b400380172d46089c0d4803d1d2d010e0008d5f1dca01140d58edd1dde1bfc872804180ea0e3a01fd297002e001c01496a3018500d600086df035206040c98d5b1aae1bfc8f885cb1f86014487285c323163e52012d2970002005c01a86df187a009401480072d463c1c01ec0fd01e500d6012800100520b148dd40258052001c00b96a3252e0092016c0010052001c00b96a3005a008c94b800b0dbe00d401e8043009600fc027972f0082061c5ec403f800200b4011803f0982585436f83352986001c00b805d1c22484c17a8c130765013e000802d004600fcb0a86ff0dbe0cd4014800b000e005cb3e804f222a168c2fb86b30cea19dc77382470751013e000802d0052008c0038949006a002cb3e86df009659dc021803f098a585437f84e9007a0cd494b8017190a5a8ca618aaf051e013c2d694270bee092413182bf248e209495a8aef02fe106402995611a7a398c7438e911b8e019c0368f5080a724bc0298d2d028234d43b485b3150620148388aea80a70154033817b00da39747408dc31cfa0a2c399404f8002001c00b8aaf051e00b4011803f2c2a1bfc01482a90cd6193402f404b800200b4011803f2c2a1b7c19a80de808700040168023007e585401e80350dbe0cd4014800b252e001c00b96a32986256c112972f155e077402e842100ea0106b3b893d030604dc5d28d90807f000401680230dbe00a425d403d800e005c01dd50902d2071201ac2c5005b0004014802d0dbe46ea016c001058e01340148007002e5a8ca61802d0dba3d5a016c3352cb659fca0980d71d461a32014c0010c5a00040148701058e530c0168119006a433402681711fae38b428f4035800200a4380802d021e046400b8007190a0b1c37a86fb29861b1c7dd8f930b823ff419a92470a6a02e2016c00100521c04163804d0dea1bec0038017005a00d436390c50552491c7f584a92c3900d636284a12b8500b60008701058e013437a86fb0b8e170439286c7093a570a014c007002e321400080290dee008c15a862d2a3203ec01684df25c211540b5402d800218b488a402980020b1c00980290e4e00b400f964d001e4f4a016c69d05ba57c44444029802600ac00380172d46000c94b80291116256ca73802d043a35d40bc8d7708a60004316812b076d00b66b381971dfd00ae1638007002e093411c4029800e005c07b81c0803f0004014807508da1c8400f870b00164184011846908e200ac6c98fb3284600b48f2812305e900b60008721003e1c0c370800b2b0211b436e87232b9201d42b581c5044a256c4a484b70272403c2d98af880570004390801f0e16002c01190611591) (ReplayFast.packedGroup 6 0x467405c8b128053005c009801d0006020402c812100ea029468d401b972a31840db81f903d2006c527401d8072005c0098003004a02044e1804913aa007433f846b135219941b496390fc22034987808513ad00760098017000625cc02e89d30102270c024847713aa00744eb800113b61c342ca802713522d0c62e82ff016202e44a2402788d6005a00ec025000600a42eb861703fe36a4abf8d5e8007005c035802d0076020c6d180712986009400e80031ab6019410d85811a9a009c03e846915a9007600b8025010601c40168da300d611c400e80310422356c032821b013e353200ec017002600b423583f5004a020c0388da300d601ec050801d1a9a084410d8d5a817f36440148d8e81671c3c00d4005800a02ca05ac005121101ce002807281470014099406b80d6028a057c0051905029e002892e814b00149e840a1800a581a04ec00522fd02660028a1281270014a21408d800a59f2045c06b2b910226035808c810f01ac7c7407b800a0e5a036c00515a501860028060809300144db4041800a25b201fc00516a500de0028c88806700145cd402f800a321a011c00518ed007e01d8c9c8037049405c8019807a029200ac005044a084400e8031072e009a008c005006d002e002892f1766327465b8053190e04842789389246d001603580050016021c011400580224a5c002401181320016005802300da007c03591ab0022012405a806d003e00fc005806b00f601c4ac084af000a12dc429801501aa491c6c980951faa43cc68c802e802b01ac036804900f601c4044401180da007c01f95b7095e0dcc082809300660124005806b00f600540088ce50d82214cacf80d5033a00647da806b003e491c01f84af000a002c6c9804900f601c4ac080b51a324544879822510ee06146078ae48033091486a4015807e0124035800b01fe005400d81110032051c0a8958d008201b41fa838306e60304196960b25c5006e00d800b127500fe03580490d8600fc03d40498092022c020409980da007c03583f107ce524c03d4085802e010c979808480f3028404e8098800713240014075907a000a02cc0790005012603a800280530164001400d805200e4001808500be02bc0538049001a1a5c8e2400d87b601bc00692f2815f011405740bd9ade369a05dc06d190502e6092800e816f023c0234037806e296a05ac11900bd02ce0db850300c100ae0159008816300ac09d400183ee0002057c02b0d4d02a6015824c814f00ac98b40a387fe0002050c00100560aa204fc02b01e502760158122813700ac8f1409980562aba04bc02b1825025601583a8812300acac4408f8056523a046cca50001022e8a98000811300ac8d84087a03a0002042cff70001020e7f9800081031464000407b8e06000203cc6f9000101d637b800080e31b84000406f8dba0002036c51b000101ae393800080d300ac5e54067805628ca031c02b17c101860158bd880bf00ac0e2405d8056262202dc63100010166380800080af00ac593405580562e02029c02b17e901460158bfa809b00ac5fb404b80562fba024c6ff0001011e0159120808700ac01c96a28037035c06380d908aa006a020c00b004500fe000800b0a36008e0118002804b00fc0208add0d9a0092020c001000610ec00f4025805600040128041002e07144f98ab515e6256c0db80391546140c0fc8ae500ae146467640418056000401c801315f2199c32f8a9505522c0a012c001007e15b456880250cca02a2012c02b000200fc092856b15ba11e44ad8af30a0615b45688721156a06dc01c8017004a0bf454a80131a262be45818c4307f2184412790b315c900960008af3007e256c2b58add0d9a005c09284790a061c3c2b68ad10e4207bc62e8025123a2be201fc0010152000401f939f15a100fe015803d2a7e2ad4579855912b61b2c0db8665007e046456e850306d240142c7403f80562ad4579805713e500f68d68000807751f400040378056000401c8b9b17b2320c0d98037096207144db89090242000cb51883d15ba37dcaa5821b043e08846fa8df91fa2344201cc06b000100de0008c7728fa005a015c00105de000a00dcd41003100360008213255e1b149914007827a0bda001c00100d6005c0018469000e530c2388918800f000400b8639006e01d43938003000e523c18a82c7075203cc02693550376063a001c001000e006c1098003002e00ac31c803f0036003457f401b8002005c0158631000e1b741338003007e256ca618709289a2d6cac08e2115be2aac0db8e6b038a38441ed860a801b005c000947d00024e9400385d7042600e4006801a807300042eb800700ea2a0423486c10d2611c402495db1f69006e1f68194801b175c05840078002001c00b82a12b8e0a4c01c801b1a162d6c31f800d145200ec57f8001024a2d6c685803d24de0654361958d03ad00f600083ed08d900ee00080072b8e006c00b846d052600f41f68f0680370004003801701aa571c00182930072031498b82c7236232140a390bf009a04f408e851b1116256c0f58f070c62275a003c00101aa00ac01d8007252e4c5c037895b0082000c148801b006e477a020c95b252e00ac01f86af008d00ee00080d901aa032c01587270c72014401f895b007630fc98b403f9e4607f410d821f15323aac7e88efc8073))) (q (ReplayFast.packedGroup 5 0x34037800f017201dc5278b8506d202946fe400b802e00140128039000e0004053806b09d202240248023002200cc04980af034206dc01f81e901710026b9792111cd1001e0028039002e004c044800b13a9001600b8013007200145d989d5001229cc00f8007008a005400b8013003e014c05c8cb7036e07a200ac013005e319c2ae8039176627543668053004a2dac5ed8cb7036e30740f480ab198d002600b801300722ecc4ea802f00a606bc0fc801e800b005c01c80090022001402e805500ce00ec031809103f1001600b8009000a009430b8039003a25cc00a802d0cee07fc045801a803b005c0028009002200e40468211003a287404c803b000e06bc5d1926b28922eb200ec0250c2e07fc00dc091002e00b402f8e62802b009401c89731fc225aa004c009000f005c01d80070052012427589c28013005c00280250c2e164c00a800900c200ec0228063021601a200ac017009200ec0228465138500260028009015e011401286170b26005c01d8c9b02163182004c0250c2e164c0db93b9002e009401c802d00760114004802300e600cc090804300ea3862004c017007600b400486770172022c67282bb13d600d4778400996b2042c5a340058026005c01c8025176a275c01b8cc3009a002401d8005008a327c634847702421b6cb1c87db0fca1f9c3d984bd197200840db80b90f1a2db2004c017006e01344eb8039176a29dc0d781f90076327a002c0170076327c00b84e900d600dc2758cb88007005c009800309d201ac01c8005001200b401d846b004a00548ef801c8013005c01c808f0036011c04b800309d201ac9488005005a00ec49d80251d26161c05e40058026005c00d8039000613a403580090062023c0238293015200ac04d802d007601e40ce846b014649a404e80ad00fe00f405a8503000a3a74036403d92b6013c6a74031802e000c274806b0072002400ec0170026007400d8039000613a4035802d007600a44ad89d513ae185c5ce896f09d60102014c0b50a06008a00ec0391709006e00b803b0006001e0578c9b09e2274a001c017002600740018081000e00e40054007802e007401280030102001c0308063009600e402a801b012200a42b98ff08053018409280b9008a00f402b806900a2078c116401b80720154090806103f204fc03387630fba58e40228068800f006c01c8017003a000c05d81b70102008c0088033024207a403a8d11016e001a00dc0170026007401280030102016400d8c9b036e009c6268369014a02fc69a8617001a327a00dc0a7004a007401c802700360da4b1c81a70fca1f743d987fd00522eb450e81b70f1a) (q (ReplayFast.packedGroup 3 0x2440fc8066800f005c01c8007000a000403584e90112002c00489d3193632f4042867f0d1e0254119864310321f7cb1c926b18c201145374009802e002c00280250072001c3658001014e01ac2748089001225cc56c8bb71746068432f8b13001e000c5ca804500ee2d0450e4003800e00340014009802e002c0028025000e000404480030012270c4ed80271352003675982270459002600b8005004a001c02d8001014e02240068003036e00444808ca103422d6402184690011004600b81b70016001401280070002029c03584e9024207e40f48011002606840598ab68027282c09280188023004c01c8007000a) (ReplayFast.packedGroup 1 0x1061002e0014000808900720094003806100ba015403180510096000c0348675010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36639 : (runProg 6 (evenMask 217) (s36639,get4 s36639 0) p36639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,(R Z4930 u112 112),Z938,Z938⟩,⟨Z1900,Z5657,Z1900,Z1900⟩,⟨Z2658,Z7199,Z2658,Z2658⟩⟩,⟨⟨(R Z190 u84 84),Z4114,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5772 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2848 u56 56),Z7467,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4620 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R Z5188 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,Z6714,Z2254,Z2254⟩,⟨Z3117,(R Z7690 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),(R Z4832 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R (R Z5442 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6847 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4980,Z980,Z980⟩,⟨Z1934,(R (R Z5686 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2681,(R Z7248 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z270,(R (R (R Z4187 u63 63) u84 84) u127 127),Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5097 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2166 74),(R (R Z5813 u63 63) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u120 Z2913 120),Z7510,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z503,(R (R Z4720 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1630 u64 64),Z5242,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6761,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u126 Z3202 126),(R Z7738 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4851 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5475,Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z6878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3874,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u93 Z1060 93),Z5002,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1975,Z5712,Z1975,Z1975⟩,⟨Z2740,(R Z7322 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R Z5133 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨(R u121 Z2955 121),Z7581,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4747 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨Z2339,Z6793,Z2339,Z2339⟩,⟨Z3357,(R Z7768 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z805 u76 76),(R Z4874 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨Z2590,Z6937,Z2590,Z2590⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5029 u112 112),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),Z7420,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4511 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u89 89),(R Z5161 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2238,Z6075,Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z7614,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4774 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1718,(R Z5294 u112 112),Z1718,Z1718⟩,⟨(R u62 Z2368 62),Z6818,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,Z7831,Z3428,Z3428⟩⟩,⟨⟨Z864,(R Z4906 u84 84),Z864,Z864⟩,⟨Z1852,(R (R Z5624 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2635,(R Z6999 u28 28),Z2635,Z2635⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z4935,Z958,Z958⟩,⟨Z1909,(R (R Z5662 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2662,Z7203,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5064 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2854 120),Z7483,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4646 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1581 93),Z5210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2258,Z6720,Z2258,Z2258⟩,⟨(R Z3121 u122 122),Z7705,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5449,Z1756,Z1756⟩,⟨(R (R Z2475 u40 40) u64 64),Z6853,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R Z4984 u112 112),Z989,Z989⟩,⟨(R u104 Z1951 104),Z5693,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2694,(R Z7254 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1187,(R Z5117 u84 84),Z1187,Z1187⟩,⟨(R u74 Z2175 74),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7520,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z538,(R (R Z4733 u76 76) u84 84),Z538,Z538⟩,⟨Z1638,Z5247,Z1638,Z1638⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨(R u126 Z3303 126),(R Z7746 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,(R (R (R Z4858 u63 63) u76 76) u127 127),Z758,Z758⟩,⟨Z1794,(R Z5488 u112 112),Z1794,Z1794⟩,⟨(R u121 Z2550 121),Z6883,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5007,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5718 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2745,Z7381,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z324 71),Z4434,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5138 u84 84),Z1341,Z1341⟩,⟨Z2222,(R (R Z5862 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4755 u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1689 65),Z5268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z6798,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7799,Z3375,Z3375⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1832,Z5606,Z1832,Z1832⟩,⟨Z2602,Z6955,Z2602,Z2602⟩,Z3656⟩⟩,⟨⟨⟨Z156,(R Z4030 u76 76),Z156,Z156⟩,⟨Z1114,(R Z5037 u112 112),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5746 u63 63) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 Z2792 62),Z7442,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4550 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1421 90),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2242,Z6203,Z2242,Z2242⟩,⟨(R Z3069 u127 127),Z7621,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4782 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨(R u126 Z2391 126),Z6831,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,Z7849,Z3439,Z3439⟩⟩,⟨⟨(R Z888 u26 26),(R Z4913 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1858,(R Z5633 u112 112),Z1858,Z1858⟩,⟨Z2643,Z7020,Z2643,Z2643⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z4955,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,Z5667,Z1920,Z1920⟩,⟨Z2666,Z7216,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5069 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,⟨Z2863,Z7488,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u93 Z1590 93),Z5218,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2262,Z6749,Z2262,Z2262⟩,⟨(R u62 Z3181 62),Z7715,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4841 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z5457 u112 112),Z1760,Z1760⟩,⟨Z2507,Z6861,Z2507,Z2507⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u28 28),Z4989,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,Z5698,Z1957,Z1957⟩,⟨Z2700,Z7270,Z2700,Z2700⟩⟩,⟨⟨Z295,(R (R Z4251 u63 63) u127 127),Z295,Z295⟩,⟨(R Z1205 u56 56),(R Z5122 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2189,(R (R Z5834 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7544,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4739 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1649,Z5253,Z1649,Z1649⟩,⟨Z2319,Z6782,Z2319,Z2319⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z771,(R Z4863 u76 76),Z771,Z771⟩,⟨Z1813,Z5495,Z1813,Z1813⟩,⟨Z2570,Z6906,Z2570,Z2570⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3903 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,(R Z5014 u112 112),Z1087,Z1087⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5726,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2764,Z7400,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4466 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨Z2226,Z5971,Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R Z7593 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4760 u76 76) u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z6804,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z7813,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4887 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u40 40),(R Z5610 u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2610 u122 122),Z6969,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3665⟩⟩,⟨⟨⟨Z162,Z4054,Z162,Z162⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5754 u112 112),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z2807 126),(R Z7447 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4582,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5176 u84 84) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2246,(R Z6409 u28 28),Z2246,Z2246⟩,⟨(R (R Z3094 u28 28) u64 64),Z7630,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4807 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1739,(R (R Z5309 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,Z3451⟩,⟨⟨(R u90 Z899 90),(R Z4919 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 Z1863 104),Z5638,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2647,Z7182,Z2647,Z2647⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z4960,Z973,Z973⟩,⟨Z1924,Z5678,Z1924,Z1924⟩,⟨Z2674,Z7225,Z2674,Z2674⟩⟩,⟨⟨Z247,(R Z4166 u84 84),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5090 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u10 10),(R Z5800 u112 112),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u120 Z2909 120),Z7497,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4706 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1614,Z5237,Z1614,Z1614⟩,⟨Z2276,(R Z6754 u28 28),Z2276,Z2276⟩,⟨(R u62 Z3192 62),Z7728,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4847 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,Z5467,Z1764,Z1764⟩,⟨(R u57 Z2518 57),Z6867,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1051 93),(R Z4995 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 Z1963 104),(R (R Z5704 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2709 120),Z7288,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4338,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R Z5128 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2940 57),Z7562,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z555,(R Z4743 u76 76),Z555,Z555⟩,⟨(R Z1654 u94 94),Z5258,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2330,Z6789,Z2330,Z2330⟩,⟨Z3351,(R Z7757 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z779,(R Z4868 u76 76),Z779,Z779⟩,⟨Z1817,(R (R Z5508 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2584,Z6926,Z2584,Z2584⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,Z5019,Z1098,Z1098⟩,⟨(R u71 Z2016 71),(R Z5732 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z7412,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4488 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R Z5152 u84 84),Z1384,Z1384⟩,⟨Z2233,Z6043,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R (R Z4764 u76 76) u84 84),Z647,Z647⟩,⟨(R u65 Z1704 65),(R (R Z5284 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),Z6811,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,Z7822,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z4899 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R (R Z5616 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2619,Z6988,Z2619,Z2619⟩,Z3677⟩⟩,⟨⟨⟨Z166,Z4090,Z166,Z166⟩,⟨Z1129,Z5052,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),Z7461,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4602,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2250,Z6603,Z2250,Z2250⟩,⟨Z3107,(R Z7650 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z693,(R Z4828 u76 76),Z693,Z693⟩,⟨Z1744,Z5433,Z1744,Z1744⟩,⟨Z2438,(R Z6842 u28 28),Z2438,Z2438⟩,Z3458⟩,⟨⟨(R u90 Z910 90),Z4925,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1879,Z5648,Z1879,Z1879⟩,⟨Z2652,Z7191,Z2652,Z2652⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨Z1902,Z5658,Z1902,Z1902⟩,⟨Z2659,Z7200,Z2659,Z2659⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4118 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7470,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4624 u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1553,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2255,Z6716,Z2255,Z2255⟩,⟨(R Z3118 u122 122),(R Z7693 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4833 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,Z5444,Z1753,Z1753⟩,⟨(R (R Z2451 u112 112) u127 127),Z6848,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z4981,Z982,Z982⟩,⟨(R Z1945 u40 40),(R Z5688 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2682,(R Z7249 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z287,Z4196,Z287,Z287⟩,⟨Z1177,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨(R u74 Z2169 74),(R (R Z5816 u63 63) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7512 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z514,(R (R Z4730 u63 63) u127 127),Z514,Z514⟩,⟨(R (R Z1631 u28 28) u64 64),Z5243,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2292 u76 76),Z6762,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3207 126),(R Z7739 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4852 u76 76) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R (R Z5480 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u121 Z2544 121),Z6879,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z5004,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1977,Z5713,Z1977,Z1977⟩,⟨Z2741,(R Z7356 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4366 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5134 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,(R (R Z5856 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u121 Z2956 121),Z7584,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4749 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u125 125),Z6794,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7780,Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1826,(R (R Z5597 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2596,Z6938,Z2596,Z2596⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5032,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2781 62),Z7421,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4512 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u89 89),(R Z5163 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2239,Z6087,Z2239,Z2239⟩,⟨(R u121 Z3058 121),Z7615,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z676,(R Z4775 u76 76),Z676,Z676⟩,⟨Z1723,(R Z5296 u112 112),Z1723,Z1723⟩,⟨(R u126 Z2380 126),(R Z6819 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3433,Z7837,Z3433,Z3433⟩⟩,⟨⟨Z877,(R Z4908 u84 84),Z877,Z877⟩,⟨(R u104 Z1855 104),(R Z5625 u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2637,Z7012,Z2637,Z2637⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z4936 u63 63) u127 127),Z961,Z961⟩,⟨Z1911,Z5663,Z1911,Z1911⟩,⟨Z2663,Z7204,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5066 u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5785 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2855 120),Z7484,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4647 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),Z5211,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2259,(R Z6721 u28 28),Z2259,Z2259⟩,⟨(R Z3123 u122 122),Z7708,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4838 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5452,Z1757,Z1757⟩,⟨(R Z2477 u64 64),Z6854,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z992 u28 28),Z4985,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z1952 104),Z5694,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2695,(R Z7255 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z292,Z4223,Z292,Z292⟩,⟨Z1193,(R Z5118 u84 84),Z1193,Z1193⟩,⟨(R u74 Z2177 74),Z5824,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u120 (R u104 Z2921 104) 120),(R Z7522 u28 28),(R u120 (R u104 Z2921 104) 120),(R u120 (R u104 Z2921 104) 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4734 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1639,Z5248,Z1639,Z1639⟩,⟨Z2310,Z6777,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7747 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z759,(R Z4859 u76 76),Z759,Z759⟩,⟨Z1796,(R Z5489 u112 112),Z1796,Z1796⟩,⟨(R u121 Z2551 121),Z6902,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5008,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2755,Z7385,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z4450,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5141 u84 84) u112 112),Z1358,Z1358⟩,⟨Z2223,(R (R Z5865 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4756 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1692 65),(R Z5270 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z6799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7800,Z3378,Z3378⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4883 u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1833,(R (R Z5607 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2605,Z6957,Z2605,Z2605⟩,Z3658⟩⟩,⟨⟨⟨Z158,(R Z4042 u76 76),Z158,Z158⟩,⟨Z1118,(R Z5038 u112 112),Z1118,Z1118⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5748,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4551 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1424 90),(R (R Z5172 u84 84) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2243,Z6299,Z2243,Z2243⟩,⟨Z3071,Z7622,Z3071,Z3071⟩⟩,⟨⟨Z680,(R (R (R Z4783 u63 63) u76 76) u127 127),Z680,Z680⟩,⟨Z1734,(R (R Z5302 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2393 126),Z6832,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7850,Z3441,Z3441⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4914 u84 84) u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1859,(R Z5634 u112 112),Z1859,Z1859⟩,⟨Z2644,Z7025,Z2644,Z2644⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z4956,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1921,Z5670,Z1921,Z1921⟩,⟨Z2668,(R Z7217 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5071 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,Z5794,Z2157,Z2157⟩,⟨(R Z2877 u127 127),Z7490,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u93 Z1591 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2264,Z6750,Z2264,Z2264⟩,⟨(R u62 Z3182 62),Z7716,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4842 u76 76) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z6862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4990 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1960,Z5700,Z1960,Z1960⟩,⟨(R u120 Z2703 120),Z7274,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨(R Z1206 u56 56),(R Z5125 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,(R (R Z5837 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u120 Z2926 120),Z7548,(R u120 Z2926 120),(R u120 Z2926 120)⟩⟩,⟨⟨Z545,(R Z4740 u76 76),Z545,Z545⟩,⟨Z1650,Z5254,Z1650,Z1650⟩,⟨Z2320,(R Z6783 u28 28),Z2320,Z2320⟩,⟨Z3328,(R Z7752 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z774,(R Z4864 u76 76),Z774,Z774⟩,⟨Z1814,(R (R Z5498 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2576,Z6913,Z2576,Z2576⟩,Z3619⟩⟩,⟨⟨⟨Z88,(R Z3947 u112 112),Z88,Z88⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5728,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2766 u125 125),Z7407,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4467 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5148 u84 84),Z1375,Z1375⟩,⟨Z2228,Z6035,Z2228,Z2228⟩,⟨(R u57 Z3021 57),(R Z7594 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z638,(R (R (R Z4761 u76 76) u84 84) u112 112),Z638,Z638⟩,⟨(R u65 Z1700 65),(R (R Z5276 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z6807,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,Z7817,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u40 40),Z5612,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2611 u122 122),(R Z6972 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3670⟩⟩,⟨⟨⟨Z163,Z4055,Z163,Z163⟩,⟨(R Z1126 u94 94),(R (R Z5046 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u104 Z2078 104) u112 112),Z5755,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7449 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4586 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,(R Z6411 u28 28),Z2247,Z2247⟩,⟨(R (R Z3097 u28 28) u64 64),Z7631,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z687,(R (R (R Z4812 u63 63) u76 76) u127 127),Z687,Z687⟩,⟨Z1740,(R (R Z5312 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2402,(R Z6839 u28 28),Z2402,Z2402⟩,Z3452⟩,⟨⟨(R u90 Z907 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1864,Z5641,Z1864,Z1864⟩,⟨Z2648,Z7184,Z2648,Z2648⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z4961,Z974,Z974⟩,⟨Z1930,(R (R Z5679 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2675,Z7227,Z2675,Z2675⟩⟩,⟨⟨Z267,(R Z4170 u84 84),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5093 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u10 10),(R (R (R Z5801 u63 63) u112 112) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7498,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4707 u63 63) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1620,Z5238,Z1620,Z1620⟩,⟨Z2282,Z6756,Z2282,Z2282⟩,⟨(R u62 Z3193 62),Z7729,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5472 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),Z4997,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z1965 104),(R (R Z5707 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2716 u84 84),Z7289,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4342 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),(R Z5129 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2210,(R Z5848 u112 112),Z2210,Z2210⟩,⟨(R u57 Z2942 57),Z7564,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z564,(R (R Z4744 u76 76) u112 112),Z564,Z564⟩,⟨(R Z1655 u94 94),Z5260,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2332,Z6790,Z2332,Z2332⟩,⟨Z3352,(R Z7763 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z780,(R (R Z4869 u76 76) u112 112),Z780,Z780⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨Z2585,Z6933,Z2585,Z2585⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,(R (R Z5020 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u71 Z2018 71),(R Z5733 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),(R Z7413 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4500,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,(R Z5155 u84 84),Z1386,Z1386⟩,⟨Z2234,Z6051,Z2234,Z2234⟩,⟨(R u57 Z3034 57),Z7608,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z652,Z652⟩,⟨Z1706,(R Z5285 u112 112),Z1706,Z1706⟩,⟨(R u62 Z2364 62),Z6814,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3424,Z7827,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1849 104),Z5617,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2620,Z6990,Z2620,Z2620⟩,Z3707⟩⟩,⟨⟨⟨Z180,Z4098,Z180,Z180⟩,⟨(R u7 Z1132 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R Z5767 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),Z7464,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4614,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5183 u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2251,Z6607,Z2251,Z2251⟩,⟨Z3114,Z7676,Z3114,Z3114⟩⟩,⟨⟨(R u74 Z696 74),(R Z4829 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1746,(R Z5436 u112 112),Z1746,Z1746⟩,⟨Z2440,(R Z6844 u28 28),Z2440,Z2440⟩,Z3469⟩,⟨⟨(R Z913 u84 84),Z4926,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R (R Z5649 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2655,(R Z7192 u28 28),Z2655,Z2655⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,Z4932,Z942,Z942⟩,⟨Z1903,Z5659,Z1903,Z1903⟩,⟨Z2660,Z7201,Z2660,Z2660⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4119 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5062 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5777,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7472,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4628,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1574 u29 29),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2256,Z6717,Z2256,Z2256⟩,⟨(R Z3119 u122 122),(R Z7694 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4834 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R (R Z2452 u112 112) u127 127),Z6849,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z4982,Z983,Z983⟩,⟨Z1949,(R Z5691 u112 112),Z1949,Z1949⟩,⟨Z2686,(R Z7250 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z288,Z4208,Z288,Z288⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨(R u74 Z2171 74),(R Z5817 u112 112),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u120 (R u104 Z2916 104) 120),Z7515,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨Z515,(R (R Z4731 u63 63) u127 127),Z515,Z515⟩,⟨(R (R Z1632 u28 28) u64 64),Z5245,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6763,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7741 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4853 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z6880,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),(R Z5005 u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2743,(R Z7359 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4367 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5136 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2220,Z5858,Z2220,Z2220⟩,⟨(R u121 Z2961 121),Z7585,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2344 u125 125),Z6795,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7792,Z3372,Z3372⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4876 u76 76) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1827,(R Z5601 u112 112),Z1827,Z1827⟩,⟨Z2598,Z6942,Z2598,Z2598⟩,Z3649⟩⟩,⟨⟨⟨Z141,(R (R Z4022 u76 76) u112 112),Z141,Z141⟩,⟨Z1108,(R (R Z5035 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u104 Z2057 104),Z5741,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u62 Z2789 62),(R Z7434 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4524,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u89 89),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2240,Z6099,Z2240,Z2240⟩,⟨(R u121 Z3059 121),Z7616,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4777 u76 76) u112 112),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1724,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2382 126),Z6825,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3434,Z7838,Z3434,Z3434⟩⟩,⟨⟨Z880,(R Z4909 u84 84),Z880,Z880⟩,⟨(R u104 Z1856 104),(R (R Z5631 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2640,Z7014,Z2640,Z2640⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),Z4953,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,(R Z5665 u112 112),Z1914,Z1914⟩,⟨Z2664,Z7211,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2857 120),Z7485,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4648 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,(R Z5215 u112 112),Z1584,Z1584⟩,⟨Z2260,Z6727,Z2260,Z2260⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7710,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4839 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5453 u63 63) u127 127),Z1758,Z1758⟩,⟨(R (R Z2479 u40 40) u64 64),Z6856,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z994 u28 28),Z4986,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 Z1953 104),Z5696,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 Z2697 120),Z7265,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z293,(R Z4227 u112 112),Z293,Z293⟩,⟨Z1194,(R (R Z5120 u84 84) u112 112),Z1194,Z1194⟩,⟨(R u74 Z2180 74),(R (R Z5827 u63 63) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u120 Z2922 120),(R Z7529 u28 28),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4736 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1640,(R Z5251 u112 112),Z1640,Z1640⟩,⟨Z2316,Z6779,Z2316,Z2316⟩,⟨Z3318,(R Z7748 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z761,(R (R Z4861 u76 76) u112 112),Z761,Z761⟩,⟨Z1799,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1799,Z1799⟩,⟨Z2556,Z6903,Z2556,Z2556⟩,Z3616⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3881,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1079,Z5010,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z7393,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z4462,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5142 u84 84),Z1372,Z1372⟩,⟨Z2224,(R (R Z5868 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4757 u76 76) u84 84),Z632,Z632⟩,⟨(R u65 Z1694 65),Z5272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z6802,Z2348,Z2348⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4884 u76 76) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R Z2607 u122 122),(R Z6961 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3661⟩⟩,⟨⟨⟨Z159,(R (R (R Z4046 u63 63) u76 76) u127 127),Z159,Z159⟩,⟨Z1121,(R Z5040 u112 112),Z1121,Z1121⟩,⟨(R u104 Z2069 104),(R (R Z5749 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z2803 126),(R Z7445 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4552 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R (R Z5173 u84 84) u112 112),Z1427,Z1427⟩,⟨Z2244,Z6335,Z2244,Z2244⟩,⟨(R Z3092 u64 64),Z7627,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z682,(R Z4803 u76 76),Z682,Z682⟩,⟨Z1735,(R (R Z5306 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u126 Z2394 126),Z6835,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7851,Z3443,Z3443⟩⟩,⟨⟨(R u90 Z895 90),(R Z4916 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u104 Z1861 104),(R Z5636 u112 112),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2645,Z7031,Z2645,Z2645⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z4957,Z969,Z969⟩,⟨Z1922,(R (R Z5671 u63 63) u127 127),Z1922,Z1922⟩,⟨Z2669,Z7223,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4162 u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u10 10),(R (R Z5795 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u120 Z2905 120),(R Z7491 u28 28),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4691 u63 63) u127 127),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1604 u127 127),Z5235,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2270,Z6751,Z2270,Z2270⟩,⟨(R u62 Z3183 62),Z7719,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4843 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R (R Z5463 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z6865,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),Z4991,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1961 104),(R (R Z5701 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2704 120),Z7276,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z297,Z4330,Z297,Z297⟩,⟨(R Z1207 u56 56),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2196,(R Z5838 u112 112),Z2196,Z2196⟩,⟨(R u57 Z2938 57),Z7550,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z551,(R Z4741 u76 76),Z551,Z551⟩,⟨Z1652,Z5256,Z1652,Z1652⟩,⟨Z2325,Z6785,Z2325,Z2325⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z776,(R Z4866 u76 76),Z776,Z776⟩,⟨Z1815,(R (R Z5502 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2581,Z6917,Z2581,Z2581⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1090,Z5016,Z1090,Z1090⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5730,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2767 u125 125),Z7408,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4478,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R (R Z5150 u84 84) u112 112),Z1376,Z1376⟩,⟨Z2230,Z6039,Z2230,Z2230⟩,⟨(R u57 Z3022 57),(R Z7595 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4762 u76 76) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1701 65),(R Z5278 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z6808 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,Z7819,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1845 104),Z5613,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2612 u122 122),Z6978,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3672⟩⟩,⟨⟨⟨Z164,Z4062,Z164,Z164⟩,⟨(R Z1127 u94 94),Z5049,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7450 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4587 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5178 u84 84),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2248,Z6419,Z2248,Z2248⟩,⟨Z3105,Z7639,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z689 74),(R Z4826 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1741,Z5431,Z1741,Z1741⟩,⟨Z2408,(R Z6840 u28 28),Z2408,Z2408⟩,Z3454⟩,⟨⟨(R u90 Z908 90),Z4922,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1868,(R (R Z5642 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2649,Z7188,Z2649,Z2649⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R Z4965 u63 63) u127 127),Z976,Z976⟩,⟨Z1931,(R Z5680 u112 112),Z1931,Z1931⟩,⟨Z2676,Z7244,Z2676,Z2676⟩⟩,⟨⟨Z268,(R Z4182 u84 84),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5095 u84 84) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2163,(R (R Z5806 u63 63) u127 127),Z2163,Z2163⟩,⟨(R u120 Z2911 120),Z7499,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4718 u63 63) u127 127),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5240 u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2289 u112 112),Z6757,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7730,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4849 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z6870,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5000,Z1056,Z1056⟩,⟨(R u104 Z1966 104),(R Z5710 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2719,Z7290,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R Z4343 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),(R (R Z5131 u84 84) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2212,Z2212⟩,⟨(R u57 Z2943 57),(R Z7568 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4745 u76 76),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1656 u94 94),(R Z5261 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2334,Z6791,Z2334,Z2334⟩,⟨Z3353,(R Z7764 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z787,(R Z4870 u76 76),Z787,Z787⟩,⟨Z1820,(R Z5591 u112 112),Z1820,Z1820⟩,⟨Z2586,Z6934,Z2586,Z2586⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3998 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1101,(R Z5022 u112 112),Z1101,Z1101⟩,⟨(R u71 Z2019 71),(R Z5734 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z7415,Z2772,Z2772⟩⟩,⟨⟨Z334,(R (R Z4509 u63 63) u127 127),Z334,Z334⟩,⟨Z1387,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1387,Z1387⟩,⟨Z2236,Z6067,Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z7610,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z4771 u76 76),Z654,Z654⟩,⟨Z1712,Z5288,Z1712,Z1712⟩,⟨(R u62 Z2365 62),Z6815,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,Z7828,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1850 104),(R Z5618 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2623,(R Z6993 u28 28),Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4100,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z5768 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2818 126),Z7465,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4618 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 Z1515 62),(R Z5185 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2252,Z6615,Z2252,Z2252⟩,⟨Z3115,(R Z7688 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z702 u94 94),(R Z4830 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6845 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3471⟩,⟨⟨Z917,Z4927,Z917,Z917⟩,⟨Z1897,(R (R Z5652 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2656,Z7194,Z2656,Z2656⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,Z4933,Z954,Z954⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨Z2661,Z7202,Z2661,Z2661⟩⟩,⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2852 120),Z7477,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4642,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u93 Z1580 93),Z5209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2257,Z6719,Z2257,Z2257⟩,⟨(R Z3120 u122 122),(R Z7695 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4836 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z5447 u112 112),Z1755,Z1755⟩,⟨Z2461,Z6852,Z2461,Z2461⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z4983,Z986,Z986⟩,⟨(R Z1950 u40 40),(R (R (R Z5692 u63 63) u112 112) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2693 120),(R Z7253 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨Z1184,(R Z5116 u84 84),Z1184,Z1184⟩,⟨Z2173,(R Z5821 u112 112),Z2173,Z2173⟩,⟨(R u120 Z2917 120),Z7518,(R u120 Z2917 120),(R u120 Z2917 120)⟩⟩,⟨⟨Z535,(R (R Z4732 u63 63) u127 127),Z535,Z535⟩,⟨Z1637,(R (R Z5246 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R Z2294 u76 76) u112 112),Z6773,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7744 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z754,(R Z4857 u76 76),Z754,Z754⟩,⟨Z1793,(R (R Z5487 u63 63) u127 127),Z1793,Z1793⟩,⟨(R u121 Z2548 121),Z6881,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3877,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1072,Z5006,Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2744,Z7375,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z322 71),Z4424,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2221,(R (R Z5859 u63 63) u127 127),Z2221,Z2221⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7586,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4751 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1672 1),(R (R Z5267 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),(R Z6796 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7794,Z3373,Z3373⟩⟩,⟨⟨(R Z808 u112 112),(R Z4881 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨Z2599,Z6944,Z2599,Z2599⟩,Z3651⟩⟩,⟨⟨⟨Z155,(R Z4026 u76 76),Z155,Z155⟩,⟨Z1109,(R Z5036 u112 112),Z1109,Z1109⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5742 u63 63) u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 Z2790 62),Z7440,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4528 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1393 u89 89),(R (R Z5165 u84 84) u112 112),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2241,Z6183,Z2241,Z2241⟩,⟨(R u121 Z3060 121),Z7619,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4780 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1726,Z5299,Z1726,Z1726⟩,⟨(R u126 Z2384 126),(R Z6829 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,Z7842,Z3437,Z3437⟩⟩,⟨⟨(R Z885 u26 26),(R Z4910 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1857 104),(R Z5632 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2642,Z7018,Z2642,Z2642⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z4954,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨Z2665,Z7213,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z5789 u112 112),Z2131,Z2131⟩,⟨(R u120 Z2858 120),Z7486,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4654 u112 112),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1585,Z5216,Z1585,Z1585⟩,⟨Z2261,Z6748,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7714,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4840 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5455,Z1759,Z1759⟩,⟨(R (R Z2480 u40 40) u64 64),Z6859,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z995 u28 28),Z4987,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u104 Z1954 104),(R (R Z5697 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2698 120),Z7268,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z294,(R (R Z4250 u63 63) u127 127),Z294,Z294⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨(R Z2183 u122 122),(R (R Z5831 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7542,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4738 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1642,Z5252,Z1642,Z1642⟩,⟨Z2318,Z6780,Z2318,Z2318⟩,⟨Z3321,(R Z7750 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z770,(R Z4862 u76 76),Z770,Z770⟩,⟨Z1808,Z5494,Z1808,Z1808⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,Z3617⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3895 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1082,(R (R Z5011 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5725 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z7398,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4465 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5146 u84 84),Z1373,Z1373⟩,⟨Z2225,(R (R Z5871 u63 63) u127 127),Z2225,Z2225⟩,⟨Z3018,(R Z7591 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4758 u76 76) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1695 65),Z5273,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),Z6803,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z7812,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4885 u76 76) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z5609,Z1838,Z1838⟩,⟨(R Z2608 u122 122),Z6967,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨Z161,(R (R (R Z4047 u63 63) u76 76) u127 127),Z161,Z161⟩,⟨(R Z1123 u94 94),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5752 u63 63) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 Z2806 126),(R Z7446 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),(R (R Z5174 u84 84) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2245,Z6343,Z2245,Z2245⟩,⟨(R (R Z3093 u28 28) u64 64),Z7628,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4804 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1736,Z5308,Z1736,Z1736⟩,⟨(R Z2396 u112 112),Z6836,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3445,Z7852,Z3445,Z3445⟩⟩,⟨⟨Z897,(R Z4917 u84 84),Z897,Z897⟩,⟨(R u104 Z1862 104),(R (R (R Z5637 u63 63) u112 112) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2646,Z7032,Z2646,Z2646⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z4959 u112 112),Z971,Z971⟩,⟨Z1923,(R Z5673 u112 112),Z1923,Z1923⟩,⟨Z2670,Z7224,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4163 u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5089 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2160 u10 10),(R Z5796 u112 112),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7494,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u74 Z484 74),Z4702,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨Z2271,Z6753,Z2271,Z2271⟩,⟨(R u62 Z3191 62),Z7727,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4844 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R Z5466 u112 112),Z1763,Z1763⟩,⟨(R u57 Z2515 57),Z6866,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨(R u104 Z1962 104),Z5703,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2706,Z7287,Z2706,Z2706⟩⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨(R Z1208 u56 56),(R Z5127 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2198,(R (R (R Z5842 u63 63) u112 112) u127 127),Z2198,Z2198⟩,⟨(R u57 Z2939 57),Z7561,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z553,(R Z4742 u76 76),Z553,Z553⟩,⟨(R Z1653 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2328,Z6786,Z2328,Z2328⟩,⟨Z3337,(R Z7755 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z777,(R (R (R Z4867 u63 63) u76 76) u127 127),Z777,Z777⟩,⟨Z1816,(R (R Z5505 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2582,(R Z6922 u28 28),Z2582,Z2582⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1097,Z5017,Z1097,Z1097⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5731 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2769 u125 125),Z7409,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4486 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5151 u84 84),Z1377,Z1377⟩,⟨Z2232,Z6041,Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z7596 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4763 u76 76) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1703 65),Z5283,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),Z6810,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,Z7821,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z5615,Z1846,Z1846⟩,⟨Z2613,Z6980,Z2613,Z2613⟩,Z3675⟩⟩,⟨⟨⟨Z165,Z4086,Z165,Z165⟩,⟨(R Z1128 u94 94),(R (R Z5050 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z5760 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7451 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4594 u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5181 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2249,Z6463,Z2249,Z2249⟩,⟨Z3106,Z7641,Z3106,Z3106⟩⟩,⟨⟨(R u74 Z691 74),(R Z4827 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1743,Z5432,Z1743,Z1743⟩,⟨Z2423,(R Z6841 u28 28),Z2423,Z2423⟩,Z3456⟩,⟨⟨Z909,Z4924,Z909,Z909⟩,⟨Z1871,(R (R Z5646 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2651,Z7189,Z2651,Z2651⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z4979,Z977,Z977⟩,⟨Z1933,Z5685,Z1933,Z1933⟩,⟨Z2680,Z7245,Z2680,Z2680⟩⟩,⟨⟨Z269,(R (R (R Z4186 u63 63) u84 84) u127 127),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5096 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R (R Z5810 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7508,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z497,(R (R Z4719 u63 63) u127 127),Z497,Z497⟩,⟨(R (R Z1629 u28 28) u64 64),Z5241,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6760,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u126 Z3201 126),(R Z7737 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4850 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5474 u112 112),Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z6872,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨Z2735,Z7301,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5132 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2216,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2216,Z2216⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4746 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1658 u94 94),Z5262,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2336,Z6792,Z2336,Z2336⟩,⟨Z3355,(R Z7765 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z798,(R Z4871 u76 76),Z798,Z798⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨Z2589,(R Z6936 u28 28),Z2589,Z2589⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1102,(R (R Z5028 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R Z5736 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2777 62),Z7419,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4510 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u89 89),(R (R Z5158 u84 84) u112 112),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2237,Z6071,Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z7612,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z667,(R Z4773 u76 76),Z667,Z667⟩,⟨Z1715,(R (R Z5291 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u62 Z2367 62),Z6816,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,Z7830,Z3427,Z3427⟩⟩,⟨⟨(R Z859 u89 89),(R Z4904 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u104 Z1851 104),Z5623,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4106,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R Z5058 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5769 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7466,Z2825,Z2825⟩⟩,⟨⟨Z387,(R (R Z4619 u63 63) u127 127),Z387,Z387⟩,⟨(R u62 Z1516 62),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2253,Z6619,Z2253,Z2253⟩,⟨Z3116,(R Z7689 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z705,(R (R Z4831 u76 76) u112 112),Z705,Z705⟩,⟨Z1750,Z5438,Z1750,Z1750⟩,⟨(R Z2449 u112 112),(R Z6846 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3472⟩,⟨⟨Z926,Z4928,Z926,Z926⟩,⟨Z1899,(R Z5656 u112 112),Z1899,Z1899⟩,⟨Z2657,Z7198,Z2657,Z2657⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36639 ok36639)
