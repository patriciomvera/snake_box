import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s22524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053968763756265483) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 1144046255204073556) (lf 12282355879) (lf 12282355879)) (node (lf 1712269) (lf 882806693175001126) (lf 1712269) (lf 1712269)) (lf 140203706269886)) (node (node (lf 1663115) (lf 128649974693916) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 6051198663690790535176) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 8191291226307494019142) (lf 66526963769429) (lf 66526963769429)) (lf 3211569)) (node (node (lf 14161240211) (lf 9371981911925203976236) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7231790286609372577804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 3162479)) (node (node (lf 4228128799) (lf 8486367065097252634678) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8781587009179482718228) (lf 106115691323553) (lf 106115691323553)) (lf 9372026984762366017710) (lf 1116987274648551468))) (node (node (node (lf 1204359) (lf 1053936877918584860) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 1053968763756265558) (lf 1351817) (lf 1351817)) (node (lf 14966989007) (lf 972878685991010346) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 1187979) (lf 139646433230876) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 7305604282303086018568) (lf 16174686381) (lf 16174686381)) (lf 69825498701903) (lf 3260743)) (node (node (lf 10256777031044682629126) (lf 8855301945472603127860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622837) (lf 855785093665898508) (lf 16711622837) (lf 16711622837)) (lf 2040039) (lf 3375481)) (node (node (lf 14966579351) (lf 9150666024534118629430) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 7969885235038023893014) (lf 15235342531) (lf 15235342531)) (lf 974931) (lf 1116991672963498036))) (node (node (node (lf 2483134469) (lf 864791188308672540) (lf 2483134469) (lf 2483134469)) (node (lf 3288703019) (lf 1117018059967332448) (lf 3288703019) (lf 3288703019)) (node (lf 16174948497) (lf 882809992917844030) (lf 16174948497) (lf 16174948497)) (lf 3277077)) (node (node (lf 2214731789) (lf 6715425585324827770924) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 7231916385199915925512) (lf 1499315) (lf 1499315)) (lf 1585320401457315920) (lf 3490133)) (node (node (lf 12416458901) (lf 1053941275965440052) (lf 12416458901) (lf 12416458901)) (node (lf 434221) (lf 7674566191972782178324) (lf 434221) (lf 434221)) (lf 130857656139978) (lf 100064618266635)) (node (node (lf 6644080675) (lf 9371972915721065496640) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 7305649331493499338784) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523800679) (lf 125351037141003))) (node (node (node (lf 1122439) (lf 1053947873035026460) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 9372026978707803340900) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 936859785516154954) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 11879587985) (lf 864785692227010604) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 8781532959386884407304) (lf 30239992635415) (lf 30239992635415)) (lf 1876069) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 8486529193584326639668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 891813891221798932) (lf 140200686117047) (lf 140200686117047)) (lf 110621361578709332567834670) (lf 6442680331)) (node (node (lf 10773348927598900822020) (lf 126450683084884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 828753601907441700) (lf 1663051) (lf 1663051)) (lf 25233924184) (lf 125351037190155)))) (node (node (node (node (lf 155659) (lf 1144040757645852683) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 136347495645270) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 972878685722574886) (lf 5436465227) (lf 5436465227)) (lf 3260675)) (node (node (lf 11611021453) (lf 6443188252) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 7231790284410349322248) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8191327260602071187536) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 46732801122323) (lf 819754093865517108) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719541) (lf 7969660049559096819724) (lf 106115288719541) (lf 106115288719541)) (lf 131407143526567) (lf 3375473)) (node (node (lf 6375596059) (lf 1080963973643927606) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 828753600967917590) (lf 106115624206496) (lf 106115624206496)) (lf 9372022478413690945710) (lf 98961684070411))) (node (node (node (lf 1335435) (lf 819754091852234780) (lf 1335435) (lf 1335435)) (node (lf 1515657) (lf 1117021358502264918) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 882806693846089776) (lf 16040714443) (lf 16040714443)) (lf 3260685)) (node (node (lf 1695889) (lf 1117018059967332380) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 7674566185375712411656) (lf 12953460881) (lf 12953460881)) (lf 105785658228184424395685918) (lf 3457353)) (node (node (lf 12282159251) (lf 98962086985780) (lf 12282159251) (lf 12282159251)) (node (lf 2039993) (lf 972878683977744396) (lf 2039993) (lf 2039993)) (lf 136355549855972) (lf 3473785)) (node (node (lf 53330676293661) (lf 105559559405632) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 7305649328194964455450) (lf 55531042021443) (lf 55531042021443)) (lf 1666396739890462770) (lf 100062001020939))) (node (node (node (lf 4630814725) (lf 100062001020956) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1144040757645852768) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 999903583229689918) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 3288473609) (lf 810742496966901804) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 855785093397463048) (lf 1466515) (lf 1466515)) (lf 6913040483) (lf 3359067)) (node (node (lf 12416458889) (lf 98962489688116) (lf 12416458889) (lf 12416458889)) (node (lf 35738356211743) (lf 828753600833699860) (lf 35738356211743) (lf 35738356211743)) (lf 1071985919098699946) (lf 98959536390151)) (node (node (lf 11476967587) (lf 6040502356) (lf 11476967587) (lf 11476967587)) (node (lf 5436399685) (lf 828759099197227040) (lf 5436399685) (lf 5436399685)) (lf 7986798647) (lf 139646433132555))) (node (node (node (lf 1122313) (lf 5772050460) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 9150666050922397696102) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 1071971072872398928) (lf 65426780905495) (lf 65426780905495)) (lf 3162407)) (node (node (lf 1204243) (lf 9150449846254446313516) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 7969930263337716285448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 195719848296484) (lf 3424613)) (node (node (lf 18143888236565) (lf 9371972909123995729972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292319) (lf 7674701299961603538964) (lf 12819292319) (lf 12819292319)) (lf 140203907735787) (lf 128649974218759)) (node (node (lf 11611185285) (lf 139646433230932) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 891813892295540772) (lf 15772278987) (lf 15772278987)) (lf 2089087) (lf 125351037239307)))) (node (node (node (node (lf 548883) (lf 819749693805658140) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 131948912312406) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 7674728331454972461094) (lf 5302214727) (lf 5302214727)) (lf 3482023)) (node (node (lf 385041) (lf 131948912263196) (lf 385041) (lf 385041)) (node (lf 11216124835161333678124) (lf 7969660047360073564168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1558295504352788506) (lf 3309887)) (node (node (lf 10182981046450943836164) (lf 9371765743541136310324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 7305604284502109274124) (lf 136902151184567) (lf 136902151184567)) (lf 131407143297191) (lf 3482023)) (node (node (lf 10805829787) (lf 1116992771199811638) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 891813891356016662) (lf 5033730115) (lf 5033730115)) (lf 202317723713584) (lf 98965375418420))) (node (node (node (lf 1597603) (lf 98962086723612) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 136347495694426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1071957878195994672) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 1433735) (lf 1117019159478976540) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 828753600028393480) (lf 3691421747) (lf 3691421747)) (lf 17047478430) (lf 3260747)) (node (node (lf 14563860629) (lf 1053941275965423668) (lf 14563860629) (lf 14563860629)) (node (lf 12013887643) (lf 7969885229540465754124) (lf 12013887643) (lf 12013887643)) (lf 1630363545429098538) (lf 3416479)) (node (node (lf 10625756967207516209168) (lf 1080969471202082880) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369543813) (lf 891813891624452122) (lf 15369543813) (lf 15369543813)) (lf 1859795) (lf 105562176749632))) (node (node (node (lf 13221601413) (lf 1116992771199516700) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1144050653250650208) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 972885284000301124) (lf 48933972254741) (lf 48933972254741)) (lf 3195163)) (node (node (lf 5436219409) (lf 8633886968994110799916) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 936849886690279432) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7181459491) (lf 3490139)) (node (node (lf 828750302433935496) (lf 1116991671688183860) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893667069982) (lf 8781397857995132813332) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 62129856929871) (lf 105562176487452)) (node (node (lf 15235113123) (lf 128649974693972) (lf 15235113123) (lf 15235113123)) (node (lf 5436399625) (lf 936849888300892192) (lf 5436399625) (lf 5436399625)) (lf 16712130743) (lf 6443155467))) (node (node (node (lf 1138699) (lf 126450682986524) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 9372063010803357253738) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 7305793463174249873470) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 10134659219) (lf 1026915279752036396) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 5682263784414951669772) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 3408231)) (node (node (lf 1946378261) (lf 9371981916323250487348) (lf 1946378261) (lf 1946378261)) (node (lf 140200551833775) (lf 8781532965983954173972) (lf 140200551833775) (lf 140200551833775)) (lf 140203907735759) (lf 136347495137291)) (node (node (lf 125906229502117) (lf 1053968763756265556) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415749) (lf 7305766427282834440228) (lf 14027415749) (lf 14027415749)) (lf 1720444884563509310) (lf 136348502524000)))) (node (node (node (node (lf 1138821) (lf 94564040146972) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 1053967664244621398) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 7305703380186586021930) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 385055) (lf 126450683084828) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 7305586267904576503816) (lf 132503030849709) (lf 132503030849709)) (lf 69825498701915) (lf 3178821)) (node (node (lf 12147925125) (lf 864790090944610356) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 828753600296828940) (lf 12953526453) (lf 12953526453)) (lf 16711999717) (lf 3424627)) (node (node (lf 10671579287) (lf 8855464076158700388406) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1071957876451164182) (lf 14161584323) (lf 14161584323)) (lf 132507191877809) (lf 1053941278180196404))) (node (node (node (lf 1409359877) (lf 1053941275965161500) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 1144050653250650202) (lf 15772016811) (lf 15772016811)) (node (lf 6510223377) (lf 7969876242132420296752) (lf 6510223377) (lf 6510223377)) (lf 3326223)) (node (node (lf 1695919) (lf 1144042956669141020) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 7969741112153366380552) (lf 12282405043) (lf 12282405043)) (lf 53332690018385) (lf 3375445)) (node (node (lf 12416376969) (lf 98962087002164) (lf 12416376969) (lf 12416376969)) (node (lf 11946770586) (lf 828747003763834900) (lf 11946770586) (lf 11946770586)) (lf 131407411962059) (lf 3441023)) (node (node (lf 1335331) (lf 1080969471202164800) (lf 1335331) (lf 1335331)) (node (lf 6912860231) (lf 7674737332057157451802) (lf 6912860231) (lf 6912860231)) (lf 8523817079) (lf 6040485899))) (node (node (node (lf 73735) (lf 105559156588572) (lf 73735) (lf 73735)) (node (lf 96768634470540) (lf 8855491123045232099428) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531272257522401300) (lf 936857586492899398) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522845)) (node (node (lf 14026940557) (lf 7084369473998944649260) (lf 14026940557) (lf 14026940557)) (node (lf 99517749035156) (lf 7305793433487435923464) (lf 99517749035156) (lf 99517749035156)) (lf 15369789603) (lf 3375457)) (node (node (lf 972878685320429704) (lf 1053941275965521972) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575607) (lf 7305703368091958116372) (lf 12953575607) (lf 12953575607)) (lf 69826572574767) (lf 5771591691)) (node (node (lf 55528894341157) (lf 6443188308) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 7674728328156437577760) (lf 5973254153) (lf 5973254153)) (lf 2039929) (lf 136348502523990))) (node (node (node (lf 614411) (lf 6040502300) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 7305541231908302716936) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 7674737355146901635140) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 10403111059) (lf 1116987273641721900) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 6272559594774731063308) (lf 105015642841239) (lf 105015642841239)) (lf 13208400242012121219142) (lf 3441003)) (node (node (lf 10477894764999764770828) (lf 9150666023434607001652) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362477601) (lf 8781541973183208931348) (lf 4362477601) (lf 4362477601)) (lf 131407411994799) (lf 94563637493771)) (node (node (lf 10846928735012479320070) (lf 1080992560946430036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 828755801064947750) (lf 13624713357) (lf 13624713357)) (lf 140203773386943) (lf 1035953265466703883))))) (node (node (node (node (node (lf 155653) (lf 1080990361923141643) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 1144050653250650196) (lf 15503646887) (lf 15503646887)) (node (lf 1613965) (lf 891813892429758502) (lf 1613965) (lf 1613965)) (lf 3162371)) (node (node (lf 80999653353768227677749252) (lf 131948912230428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 6124985639985762959368) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 8191327255104513048646) (lf 8120901717) (lf 8120901717)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 9150638997438796218412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7305577262904345001996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 3285391)) (node (node (lf 6375612447) (lf 9150449851752004452406) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 7305604289999667413014) (lf 869299194036617376) (lf 869299194036617376)) (lf 8855513644349823500462) (lf 819754091852234763))) (node (node (node (lf 1335431) (lf 1080958476085461020) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 1080990361923141718) (lf 12416589961) (lf 12416589961)) (node (lf 16040730831) (lf 7674737340853250474026) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 1187975) (lf 1035953265466703900) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 7969687068957837836296) (lf 106114751766673) (lf 106114751766673)) (lf 69825498701855) (lf 3293511)) (node (node (lf 10256777044238822162438) (lf 9150449850652492824628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581241) (lf 882806691430170636) (lf 1581241) (lf 1581241)) (lf 1974501) (lf 3408249)) (node (node (lf 14966841503) (lf 9372026953419035902006) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 7969930271034297679894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811091) (lf 100061329932299))) (node (node (node (lf 4630618117) (lf 100061195714588) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1144039658134208608) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422773392) (lf 891817192172601406) (lf 131955422773392) (lf 131955422773392)) (lf 3293461)) (node (node (lf 3288473613) (lf 7084360466799689891884) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7305703361494888349704) (lf 12282388643) (lf 12282388643)) (lf 1585320401457315872) (lf 3359063)) (node (node (lf 14563942549) (lf 1080962874132316212) (lf 14563942549) (lf 14563942549)) (node (lf 434205) (lf 828752501322055700) (lf 434205) (lf 434205)) (lf 130857656139946) (lf 9060401163)) (node (node (lf 2886000675) (lf 8855473088855513284672) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 828753601639006240) (lf 126457193447558) (lf 126457193447558)) (lf 8523800663) (lf 126450682986507))) (node (node (node (lf 1237127) (lf 1080969471201902620) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 9372063007504822370404) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 972888582535184458) (lf 52232641470487) (lf 52232641470487)) (lf 3178789)) (node (node (lf 14027071633) (lf 864785692898099244) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 7453376393276635529224) (lf 34638307581975) (lf 34638307581975)) (lf 195719848542276) (lf 3514795)) (node (node (lf 10404368998033136959498) (lf 8634103146174271488052) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117039) (lf 936849887495585812) (lf 140200686117039) (lf 140200686117039)) (lf 110620845065368920025317422) (lf 125353386082332)) (node (node (lf 11611185315) (lf 128649974775892) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 7305676355290286866468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130777) (lf 126450683035659)))) (node (node (node (node (lf 286731) (lf 1117021359509012586) (lf 286731) (lf 286731)) (node (lf 1368229) (lf 125351037239382) (lf 1368229) (lf 1368229)) (node (lf 5436465223) (lf 999900283486847014) (lf 5436465223) (lf 5436465223)) (lf 3293443)) (node (node (lf 11610988677) (lf 125351037190172) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446957) (lf 7305577260705321746440) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033349713947) (lf 8781623070961850581072) (lf 50033349713947) (lf 50033349713947)) (lf 3408183)) (node (node (lf 46732801187861) (lf 819754093999734836) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 8191020978444014092300) (lf 12416639157) (lf 12416639157)) (lf 127008828350631) (lf 3408241)) (node (node (lf 4228112407) (lf 1116992771199762486) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 7305658333195195957270) (lf 106115221553312) (lf 106115221553312)) (lf 1974385) (lf 98961818288135))) (node (node (node (lf 1597579) (lf 864790088797028380) (lf 1597579) (lf 1597579)) (node (lf 828759099600830600) (lf 1117024657037197398) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972615) (lf 891813893100847152) (lf 14966972615) (lf 14966972615)) (lf 3293453)) (node (node (lf 1302667) (lf 1144039658134208540) (lf 1302667) (lf 1302667)) (node (lf 16174817457) (lf 7969714090555602108424) (lf 16174817457) (lf 16174817457)) (lf 105785658223678075989245982) (lf 3162443)) (node (node (lf 12282224791) (lf 98962489638964) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 1071957875780075532) (lf 12819259563) (lf 12819259563)) (lf 1925227) (lf 3506553)) (node (node (lf 10625612834976808796176) (lf 1080969471202066496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778691653) (lf 828753601236353050) (lf 6778691653) (lf 6778691653)) (lf 2023651) (lf 1035927976698888203))) (node (node (node (lf 13221568645) (lf 1035927976698888220) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 1117021358502264928) (lf 3288702989) (lf 3288702989)) (node (lf 5704933395) (lf 1071961177267748926) (lf 5704933395) (lf 5704933395)) (lf 3277079)) (node (node (lf 5435957257) (lf 810742497369554988) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 882806691161735176) (lf 1482805) (lf 1482805)) (lf 7181475939) (lf 3391835)) (node (node (lf 14563942537) (lf 1026919677798596660) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956087) (lf 7231871355800711905300) (lf 69823350956087) (lf 69823350956087)) (lf 1957999) (lf 98965106622492)) (node (node (lf 11476983971) (lf 6443155540) (lf 11476983971) (lf 11476983971)) (node (lf 5973270597) (lf 7305703374689027883040) (lf 5973270597) (lf 5973270597)) (lf 7986667575) (lf 9060434006))) (node (node (node (lf 1188959098322862084) (lf 6040485916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243499) (lf 9372026979807314968678) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 999917876880851032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211559)) (node (node (lf 1543675923) (lf 9371810775139363586092) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8191327221019652587528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369789637) (lf 3457381)) (node (node (lf 18143888236557) (lf 8634112153373526245428) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325175) (lf 7305793440084505690132) (lf 17114325175) (lf 17114325175)) (lf 132507192090831) (lf 128649974218763)) (node (node (lf 15369347237) (lf 1080989262411497556) (lf 15369347237) (lf 15369347237)) (node (lf 15772246211) (lf 936849888569327652) (lf 15772246211) (lf 15772246211)) (lf 69826438225983) (lf 126452897726560)))) (node (node (node (node (lf 548899) (lf 864785690750451740) (lf 548899) (lf 548899)) (node (lf 1515687) (lf 136347495694422) (lf 1515687) (lf 1515687)) (node (lf 6375989323) (lf 7674737338654227218470) (lf 6375989323) (lf 6375989323)) (lf 3514795)) (node (node (lf 647185) (lf 136347495645212) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 8191020976244990836744) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12765570287405265141786) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 864790090139303988) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515703) (lf 7453178237092054122508) (lf 1515703) (lf 1515703)) (lf 135805189808295) (lf 3506545)) (node (node (lf 10805829783) (lf 1080963973644025910) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 936849887629803542) (lf 5033746499) (lf 5033746499)) (lf 202317723467824) (lf 1026919677798285323))) (node (node (node (lf 7158066364012550996100) (lf 98962489376796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 1117018059967332442) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 7305766433879904206896) (lf 6510223439) (lf 6510223439)) (lf 3244303)) (node (node (lf 1695879) (lf 1144040757645852700) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 7231871349203642138632) (lf 3557187619) (lf 3557187619)) (lf 139652943691934) (lf 3293515)) (node (node (lf 10805764233) (lf 1080962874132299828) (lf 10805764233) (lf 10805764233)) (node (lf 12752142506) (lf 7231799298206673846292) (lf 12752142506) (lf 12752142506)) (lf 1630363545428901930) (lf 3359103)) (node (node (lf 12953329823) (lf 1080969471202115648) (lf 12953329823) (lf 12953329823)) (node (lf 125357547602052) (lf 936849887898239002) (lf 125357547602052) (lf 125357547602052)) (lf 1859763) (lf 1035933474257109003))) (node (node (node (lf 13221666949) (lf 1144014369366392860) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 8634112179761805312100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 999906881764573252) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244315)) (node (node (lf 9731940489) (lf 8855247897879028072492) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 972878683709308936) (lf 99517816152213) (lf 99517816152213)) (lf 15504023779) (lf 3211615)) (node (node (lf 972865490509791368) (lf 1144013269855060020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11732696719620923834398) (lf 7231889370199221420052) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 62129856929839) (lf 105557411463179)) (node (node (lf 1351717) (lf 131948912230484) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 972878685319921696) (lf 5973270537) (lf 5973270537)) (lf 17114783975) (lf 125351037157387))) (node (node (node (lf 106507) (lf 128649974677532) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 9372063014101892137072) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 7674737351848366751806) (lf 53332287348821) (lf 53332287348821)) (lf 3326247)) (node (node (lf 10403094675) (lf 1053936877918912556) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 5903624713299868942348) (lf 101717107859607) (lf 101717107859607)) (lf 61029808365607) (lf 3424615)) (node (node (lf 18143888187405) (lf 8855491096656953032756) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 7453376399873705295892) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203907735727) (lf 136348770959388)) (node (node (lf 125905692565637) (lf 1080990361923141716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712331) (lf 7674737337554715590692) (lf 1712331) (lf 1712331)) (lf 140204310388959) (lf 136347495694347)))) (node (node (node (node (lf 1204357) (lf 94564442800156) (lf 1204357) (lf 1204357)) (node (lf 1450149) (lf 1080989262411497558) (lf 1450149) (lf 1450149)) (node (lf 7449862223) (lf 882806693443436586) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 647199) (lf 128649974775836) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 7969669054559328321544) (lf 12953460911) (lf 12953460911)) (lf 53332690001999) (lf 3293509)) (node (node (lf 98966046916740) (lf 8412580087702768582708) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 828759097855049740) (lf 136902151184565) (lf 136902151184565)) (lf 1892581) (lf 3473779)) (node (node (lf 12819095707) (lf 8855473083357955145782) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 7305793441184017317910) (lf 15235326147) (lf 15235326147)) (lf 16174948529) (lf 1080962874132037643))) (node (node (node (lf 2483101701) (lf 1080962874132037660) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1035953265466703968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 7674737344151785357360) (lf 7583965201) (lf 7583965201)) (lf 3178773)) (node (node (lf 7600842271574581133446) (lf 1117024657037197340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1482931) (lf 828755799051681800) (lf 1482931) (lf 1482931)) (lf 53332690018337) (lf 3391829)) (node (node (lf 14563860617) (lf 98962489655348) (lf 14563860617) (lf 14563860617)) (node (lf 532533) (lf 7231817312605183361044) (lf 532533) (lf 532533)) (lf 131407411962027) (lf 3473791)) (node (node (lf 2617548835) (lf 1144019866924875840) (lf 2617548835) (lf 2617548835)) (node (lf 6912925767) (lf 7969885237237047148570) (lf 6912925767) (lf 6912925767)) (lf 8121147495) (lf 6443139079))) (node (node (node (lf 188423) (lf 105559559241756) (lf 188423) (lf 188423)) (node (lf 95119165653132) (lf 9150639028225121796196) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721043) (lf 972886383511928902) (lf 52232775721043) (lf 52232775721043)) (lf 3178785)) (node (node (lf 10805715081) (lf 819749695953223724) (lf 10805715081) (lf 10805715081)) (node (lf 101167217803412) (lf 7674728314962298044424) (lf 101167217803412) (lf 101167217803412)) (lf 15772475619) (lf 3408225)) (node (node (lf 972878685320413320) (lf 1080962874132398132) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575599) (lf 7674638249566820237332) (lf 12953575599) (lf 12953575599)) (lf 69826438324327) (lf 6040027143)) (node (node (lf 55528894275589) (lf 131948912263252) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352457) (lf 7453376406470775062560) (lf 5973352457) (lf 5973352457)) (lf 206716307161176) (lf 139646433148939))) (node (node (node (lf 1155211) (lf 6443155484) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 7969624018563054534664) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 7969885260326791331908) (lf 66526963769431) (lf 66526963769431)) (lf 3326251)) (node (node (lf 12013723795) (lf 8486529189186280128556) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 6493920523659648335884) (lf 100617327796375) (lf 100617327796375)) (lf 13208400242012121219110) (lf 3457387)) (node (node (lf 1302559) (lf 9372026952319524274228) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 7674755343157132083220) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140203773485263) (lf 94563771711499)) (node (node (lf 10847144907794593103878) (lf 1117021358502264916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663117) (lf 828759099599880230) (lf 1663117) (lf 1663117)) (lf 140204243271902) (lf 1080989262411497483))))) (node (node (node (node (node (lf 286725) (lf 1117019160485757030) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 125351037190230) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362766885004) (lf 909828290939273254) (lf 114362766885004) (lf 114362766885004)) (lf 3195139)) (node (node (lf 9887580933094851559428) (lf 136347495612444) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 6493920521460625080328) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 8781623065464292442182) (lf 8120967257) (lf 8120967257)) (lf 3309873)) (node (node (lf 1220629) (lf 9150666019036560490540) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7453151215494289850380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781959) (lf 3309935)) (node (node (lf 2080595991) (lf 100061330178102) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 7305631311597431685142) (lf 106115624272048) (lf 106115624272048)) (lf 9372026984762365821102) (lf 864790093561856052))) (node (node (node (lf 1597575) (lf 1116987273641295900) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 1144040757645852758) (lf 1515697) (lf 1515697)) (node (lf 13893198023) (lf 7969885246033140170794) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 1302673) (lf 1053967664244621340) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 828750301493461000) (lf 132504104607917) (lf 132504104607917)) (lf 69825364451415) (lf 3342663)) (node (node (lf 10256777044239291965446) (lf 9371810779537410097204) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 891813890684928012) (lf 16711688377) (lf 16711688377)) (lf 2040037) (lf 3424633)) (node (node (lf 1318945) (lf 9372062982216054931510) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 828750302701420570) (lf 1613893) (lf 1613893)) (lf 811059) (lf 100061598367755))) (node (node (node (lf 2483200005) (lf 100061329932316) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1053968763756265568) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 936853188446388286) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 5435957261) (lf 810742496564248620) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7674638242969750470664) (lf 12282388627) (lf 12282388627)) (lf 1585320401054597152) (lf 3424599)) (node (node (lf 14563844233) (lf 1116991671688151092) (lf 14563844233) (lf 14563844233)) (node (lf 368669) (lf 7305649324896429572116) (lf 368669) (lf 368669)) (lf 130857655943338) (lf 9060483083)) (node (node (lf 3422871587) (lf 9371981922920320254016) (lf 3422871587) (lf 3422871587)) (node (lf 126457663250566) (lf 7305658338692754096160) (lf 126457663250566) (lf 126457663250566)) (lf 8523800631) (lf 131950455947348))) (node (node (node (lf 1368199) (lf 1116998268757737500) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8855491124144743727206) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 972891881070067792) (lf 47834326425623) (lf 47834326425623)) (lf 3195173)) (node (node (lf 14027202705) (lf 8412580083304722071596) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 7674737322161552801800) (lf 65424633159703) (lf 65424633159703)) (lf 195719848542244) (lf 3375461)) (node (node (lf 10671579283) (lf 8855464075059188760628) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 972878684514615316) (lf 140200686117023) (lf 140200686117023)) (lf 110621361578709332299202606) (lf 125351036682251)) (node (node (lf 12148056227) (lf 131948912312404) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 7305703376888051138596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16711884985) (lf 139646433181707)))) (node (node (node (node (lf 548875) (lf 1117024658043895920) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 126450683084886) (lf 12416589991) (lf 12416589991)) (node (lf 6376005711) (lf 1071957877524906022) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 774698310208405636) (lf 126450683035676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 7453151213295266594824) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275530) (lf 8781650096957661364312) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162431)) (node (node (lf 46732801122309) (lf 8412535051706494795828) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526455) (lf 8781316788803793485836) (lf 12953526455) (lf 12953526455)) (lf 135805726941383) (lf 3441009)) (node (node (lf 6375596055) (lf 1080963973643943990) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7305703369191469744150) (lf 1597507) (lf 1597507)) (lf 62129856716849) (lf 98961818288139))) (node (node (node (lf 1335443) (lf 98961684070428) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1144050653250650198) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 936849889374634032) (lf 16040714439) (lf 16040714439)) (lf 3326221)) (node (node (lf 1695883) (lf 1053968763756265500) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 828752500516749320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 17047478478) (lf 3195211)) (node (node (lf 819742003734659206) (lf 1026919677798547508) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 7305793435686459179020) (lf 12819259547) (lf 12819259547)) (lf 61030076604459) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 105559559422016) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940565910645915652) (lf 7305658335394219212826) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023635) (lf 105562176667712))) (node (node (node (lf 10000375941) (lf 1053942375476805660) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1117024657037197408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 891820490707484740) (lf 6107619411) (lf 6107619411)) (lf 3293463)) (node (node (lf 3288604689) (lf 8412526040109193527340) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 891813890416492552) (lf 3557187605) (lf 3557187605)) (lf 6778806307) (lf 3440987)) (node (node (lf 14564139169) (lf 1053941275965472820) (lf 14564139169) (lf 14564139169)) (node (lf 69823216672815) (lf 7305658332095684329492) (lf 69823216672815) (lf 69823216672815)) (lf 62129856929895) (lf 98959536390155)) (node (node (lf 12013854883) (lf 125351037157460) (lf 12013854883) (lf 12013854883)) (node (lf 4765294601) (lf 882806692772347936) (lf 4765294601) (lf 4765294601)) (lf 17114800375) (lf 6040502283))) (node (node (node (lf 1122437) (lf 6443139100) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 9372063008604333998182) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 1071975470918910040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 1812111379) (lf 94563772039212) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 8781623031379431981064) (lf 101717107957911) (lf 101717107957911)) (lf 15369543845) (lf 3506533)) (node (node (lf 2214830107) (lf 8855473082258443518004) (lf 2214830107) (lf 2214830107)) (node (lf 17114325167) (lf 7453367392674450538516) (lf 17114325167) (lf 17114325167)) (lf 132507192090799) (lf 131948911755271)) (node (node (lf 12148056197) (lf 1117018059967332436) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 972878685588357156) (lf 129206509461699) (lf 129206509461699)) (lf 1720444884563640414) (lf 126450683084811)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563637493788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 139646433230934) (lf 1368201) (lf 1368201)) (node (lf 7449731147) (lf 7969885243834116915238) (lf 7449731147) (lf 7449731147)) (lf 3383707)) (node (node (lf 385035) (lf 139646433181724) (lf 385035) (lf 385035)) (node (lf 11216124835161333678096) (lf 8781316786604770230280) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1826911) (lf 3440961)) (node (node (lf 83418980840616371454885892) (lf 864790090273521716) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 828750301761896460) (lf 16711622839) (lf 16711622839)) (lf 9076870067985174806694) (lf 3359091)) (node (node (lf 12819112095) (lf 1116992771199860790) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 972878684648833046) (lf 13356277955) (lf 13356277955)) (lf 16175194321) (lf 1035926877187244043))) (node (node (node (lf 1089541) (lf 1026919677798285340) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1117021358502264922) (lf 11745468587) (lf 11745468587)) (node (lf 7583965263) (lf 7305793455477668479024) (lf 7583965263) (lf 7583965263)) (lf 3260687)) (node (node (lf 1433759) (lf 1080992560946429980) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 7305658325498614562824) (lf 3691405347) (lf 3691405347)) (lf 139652943691934) (lf 3342667)) (node (node (lf 12416458903) (lf 1116991671688134708) (lf 12416458903) (lf 12416458903)) (node (lf 12752142490) (lf 7305586274501646270484) (lf 12752142490) (lf 12752142490)) (lf 1630361895557480490) (lf 3383707)) (node (node (lf 12953329809) (lf 1026926274868412480) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 7305793443383040573466) (lf 1630279) (lf 1630279)) (lf 135255098540210) (lf 9060401236))) (node (node (node (lf 13221798021) (lf 105558753935388) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8855473108646722584676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 1071964475802632260) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277083)) (node (node (lf 10805715085) (lf 9150395803058917769260) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918116) (lf 999900281473581064) (lf 101167217918116) (lf 101167217918116)) (lf 15772459235) (lf 3318163)) (node (node (lf 972878685320429716) (lf 1026919677798645812) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 96114251527134608588390430) (lf 828759098391920660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69826572574823) (lf 9060384796)) (node (node (lf 55528357404707) (lf 136347495612500) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352517) (lf 7305766425083811184672) (lf 5973352517) (lf 5973352517)) (lf 17114783927) (lf 126450683002891))) (node (node (node (lf 221195) (lf 131948912214044) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 5460866824533992112136) (lf 11879702699) (lf 11879702699)) (node (lf 5973401685) (lf 7969885257028256448574) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 12013707411) (lf 1116987273641623596) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 6051198665889813790732) (lf 135802102669463) (lf 135802102669463)) (lf 65428391780423) (lf 3457383)) (node (node (lf 2214830101) (lf 9150639001836842729524) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 7674737328758622568468) (lf 1581121) (lf 1581121)) (lf 140203773485287) (lf 139646432673799)) (node (node (lf 8412526040113556504708) (lf 1117019159478976596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415693) (lf 7969885242734605287460) (lf 14027415693) (lf 14027415693)) (lf 140204310388927) (lf 139647037456480)))) (node (node (node (node (lf 1335429) (lf 1026915279751708700) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 1117018059967332438) (lf 12416491657) (lf 12416491657)) (node (lf 14027448523) (lf 891813892698193962) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 647215) (lf 131948912312348) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 828747002958528520) (lf 12953460909) (lf 12953460909)) (lf 69825498701911) (lf 3211591)) (node (node (lf 1237015) (lf 8486367063997741006900) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 7305703363693911605260) (lf 1515701) (lf 1515701)) (lf 16712081639) (lf 3506547)) (node (node (lf 14966579355) (lf 9371981917422762115126) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 7969876227838769135638) (lf 13624729795) (lf 13624729795)) (lf 132507124760752) (lf 1116991672695062580))) (node (node (node (lf 4630585349) (lf 1116991671687872540) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1053967664244621408) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 7969885249331675054128) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195157)) (node (node (lf 1187857) (lf 1144046255204073500) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 7305676339897124077576) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3424597)) (node (node (lf 14564139159) (lf 1026919677798563892) (lf 14564139159) (lf 14564139159)) (node (lf 532525) (lf 828750302298767380) (lf 532525) (lf 532525)) (lf 131407411765419) (lf 3506559)) (node (node (lf 2885984291) (lf 8486529200181396406336) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 7969930273233320935450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147479) (lf 9060483156))) (node (node (node (lf 319495) (lf 1026926274868150300) (lf 319495) (lf 319495)) (node (lf 96768634421388) (lf 9371999957110039068772) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 999907981276201030) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 11879456905) (lf 8855256905078282829868) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 7969876220142187741192) (lf 1499191) (lf 1499191)) (lf 15772442819) (lf 3440993)) (node (node (lf 1269787) (lf 1116991671688233012) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 855785094202769428) (lf 12953575583) (lf 12953575583)) (lf 61030076833871) (lf 6040027147)) (node (node (lf 10773132750418740527108) (lf 136347495645268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1477229061658427460) (lf 7674737335355692335136) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 25233924214) (lf 9060483162))) (node (node (node (lf 1269899) (lf 125351037157404) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 5534689829625983565832) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 7969930296323065118788) (lf 8120901719) (lf 8120901719)) (lf 3391789)) (node (node (lf 14161207443) (lf 8634103141776224976940) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 828743704692031500) (lf 105015642742935) (lf 105015642742935)) (lf 13208400238163494748198) (lf 3506539)) (node (node (lf 2214846491) (lf 864791190456238134) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 7969930269934786052116) (lf 106115691389105) (lf 106115691389105)) (lf 140203773485231) (lf 94564040146955)) (node (node (lf 10847144912193109417990) (lf 1144042956669141076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712325) (lf 7305703377987562766374) (lf 1712325) (lf 1712325)) (lf 140204243271870) (lf 1117018060974129252))))) (node (node (node (node (node (lf 155655) (lf 1117019159478976523) (lf 155655) (lf 155655)) (node (lf 12416508069) (lf 131948912263254) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 936849888703545382) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 9887652990688889487364) (lf 139646433148956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 828743704423596040) (lf 16040583343) (lf 16040583343)) (node (lf 2031833) (lf 8191291228506517274698) (lf 2031833) (lf 2031833)) (lf 3391797)) (node (node (lf 29139004465171) (lf 7084369478396991160372) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 7674512144379207122956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15503777959) (lf 3342703)) (node (node (lf 4228112411) (lf 1035927976699134006) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 7305649325995941199894) (lf 106115624272032) (lf 106115624272032)) (lf 9372026984762097385646) (lf 864790088797028363))) (node (node (node (lf 1204363) (lf 1144008871808172060) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 1080992560946430038) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 855785096081817648) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 1433745) (lf 1080989262411497500) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 7305631303900850290696) (lf 132503030833297) (lf 132503030833297)) (lf 105784551419033653416149022) (lf 3408201)) (node (node (lf 84023517546408279781031942) (lf 98961818550324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 936849886958714892) (lf 16711688377) (lf 16711688377)) (lf 2040049) (lf 3449251)) (node (node (lf 53330676293663) (lf 105558888316992) (lf 53330676293663) (lf 53330676293663)) (node (lf 5704818755) (lf 7305631313796454940698) (lf 5704818755) (lf 5704818755)) (lf 679987) (lf 100064618610742))) (node (node (node (lf 4630683653) (lf 100061598367772) (lf 4630683653) (lf 4630683653)) (node (lf 3288703013) (lf 1080990361923141728) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 972881985465417790) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 2214731785) (lf 810742496698466348) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 7969786148149640167432) (lf 1466531) (lf 1466531)) (lf 1859683) (lf 3490135)) (node (node (lf 14564139157) (lf 1144013269855027252) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 7674584206371291693076) (lf 1564735) (lf 1564735)) (lf 129207784521898) (lf 136348502523915)) (node (node (lf 6644097059) (lf 9150639008433912496192) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 7305676353091263610912) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986798679) (lf 136348502523988))) (node (node (node (lf 1630343) (lf 1144019866924613660) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 9150639029324633423974) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 999913478834339920) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 7674638256168252833928) (lf 8633941012189639344172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 7969885227341442498568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1603336999258325028) (lf 3391845)) (node (node (lf 86871821664394) (lf 9150611980239078457396) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819292335) (lf 1071957876316946452) (lf 12819292335) (lf 12819292335)) (lf 132507192090855) (lf 126450682527755)) (node (node (lf 12148121765) (lf 136347495694420) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 882806693040783396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905708208312) (lf 125353386082400)))) (node (node (node (node (lf 286739) (lf 810742494416699420) (lf 286739) (lf 286739)) (node (lf 1450151) (lf 128649974775894) (lf 1450151) (lf 1450151)) (node (lf 7449747535) (lf 7305793449980110340134) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 253969) (lf 128649974726684) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 7674512142180183867400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1558297154224275482) (lf 3244351)) (node (node (lf 10182836931262867980292) (lf 8486322028001467220020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 828747003226963980) (lf 12953526455) (lf 12953526455)) (lf 135805726941351) (lf 3457393)) (node (node (lf 6375858207) (lf 1116992771199778870) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 882806692101259286) (lf 4765294659) (lf 4765294659)) (lf 202317723713616) (lf 98962086723595))) (node (node (node (lf 1597587) (lf 98961818288156) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 125351037239386) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 972878686393663536) (lf 16040845519) (lf 16040845519)) (lf 3162383)) (node (node (lf 1302663) (lf 1080990361923141660) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 7969732104954111623176) (lf 1466419) (lf 1466419)) (lf 14966964382) (lf 3244363)) (node (node (lf 10134659209) (lf 1035926877187506228) (lf 10134659209) (lf 10134659209)) (node (lf 12819194011) (lf 7674737324360576057356) (lf 12819194011) (lf 12819194011)) (lf 1630363545429098570) (lf 3219847)) (node (node (lf 10625756967207516225552) (lf 1026926274868330560) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 7305703371390492999706) (lf 15369543875) (lf 15369543875)) (lf 2023603) (lf 105559559241735))) (node (node (node (lf 11074117765) (lf 1080963973643681820) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1144046255204073568) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 936856486981271620) (lf 46734814781461) (lf 46734814781461)) (lf 3162395)) (node (node (lf 5436088337) (lf 8486313016404165951532) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 909828288926007304) (lf 3557072917) (lf 3557072917)) (lf 7181492323) (lf 3473755)) (node (node (lf 14564139145) (lf 1080962874132348980) (lf 14564139145) (lf 14564139145)) (node (lf 69823216672799) (lf 7674593213570546450452) (lf 69823216672799) (lf 69823216672799)) (lf 69826572574827) (lf 98965375057948)) (node (node (lf 15235080355) (lf 126450683002964) (lf 15235080355) (lf 15235080355)) (node (lf 5973352519) (lf 891813892027105312) (lf 5973352519) (lf 5973352519)) (lf 16712130791) (lf 9060483158))) (node (node (node (lf 1187977) (lf 125351037141020) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 9150666053121420951658) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 1071978769453793374) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260711)) (node (node (lf 1812127763) (lf 94564443127852) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 5534689831825006821388) (lf 105015777091751) (lf 105015777091751)) (lf 125909249589412) (lf 3359079)) (node (node (lf 15944730714125) (lf 9150620987438333214772) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 7969876226739257507860) (lf 17114325151) (lf 17114325151)) (lf 140203907735783) (lf 131948911755275)) (node (node (lf 15369412773) (lf 1144039658134208596) (lf 15369412773) (lf 15369412773)) (node (lf 1053955576127045770) (lf 1071957877390688292) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1720444884563640382) (lf 131950455947360)))) (node (node (node (node (lf 1106053) (lf 94563771711516) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 1035953265466703958) (lf 12416589989) (lf 12416589989)) (node (lf 6375989319) (lf 7969930279830390702118) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 385031) (lf 125351037239324) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 828744803935240200) (lf 11879702701) (lf 11879702701)) (lf 53332690034775) (lf 3547567)) (node (node (lf 12147925139) (lf 864790090541957172) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 7305631306099873546252) (lf 12953526453) (lf 12953526453)) (lf 16175128805) (lf 3391859)) (node (node (lf 14966595743) (lf 8486529194683838267446) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 999900282413105174) (lf 13624713411) (lf 13624713411)) (lf 16175194289) (lf 1053941277911760948))) (node (node (node (lf 872488965) (lf 1035926877187244060) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1117024657037197402) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 7674728336952530599984) (lf 7584096337) (lf 7584096337)) (lf 3293455)) (node (node (lf 1695903) (lf 1117021358502264860) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 7674593206973476683784) (lf 3691405331) (lf 3691405331)) (lf 139652943691934) (lf 3342673)) (node (node (lf 14563942551) (lf 1144013269855010868) (lf 14563942551) (lf 14563942551)) (node (lf 12752076954) (lf 7674521155976508391444) (lf 12752076954) (lf 12752076954)) (lf 13355938164155175485482) (lf 3408255)) (node (node (lf 105563922088080) (lf 1035933474257371200) (lf 105563922088080) (lf 105563922088080)) (node (lf 6912794691) (lf 7453376403172240179226) (lf 6912794691) (lf 6912794691)) (lf 2023543) (lf 5772050443))) (node (node (node (lf 1105927) (lf 105558888153116) (lf 1105927) (lf 1105927)) (node (lf 96768634470564) (lf 9371981942711529554020) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531270608053633044) (lf 909835988728627270) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326235)) (node (node (lf 11879456909) (lf 9371756731943835041836) (lf 11879456909) (lf 11879456909)) (node (lf 101167217918100) (lf 1071957875511640072) (lf 101167217918100) (lf 101167217918100)) (lf 15369789635) (lf 3342687)) (node (node (lf 972878684649324680) (lf 1035926877187604532) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732696719070564040734) (lf 7231916391796985692180) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826572574799) (lf 9060401180)) (node (node (lf 55528894275619) (lf 139646433149012) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436383241) (lf 7305793446681575456800) (lf 5436383241) (lf 5436383241)) (lf 16577781943) (lf 131950455947350))) (node (node (node (lf 352267) (lf 139646433132572) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 828739306377019400) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 7969930293024530235454) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 14161191059) (lf 1026915279752052780) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 6124985642184786214924) (lf 105015642841255) (lf 105015642841255)) (lf 61029808136231) (lf 3391851)) (node (node (lf 1946329101) (lf 9371999930721760002100) (lf 1946329101) (lf 1946329101)) (node (lf 35738356162593) (lf 7969885233938512265236) (lf 35738356162593) (lf 35738356162593)) (lf 131407411994831) (lf 139646432673803)) (node (node (lf 1368103) (lf 1144040757645852756) (lf 1368103) (lf 1368103)) (node (lf 1663173) (lf 7969930278730879074340) (lf 1663173) (lf 1663173)) (lf 140204310257855) (lf 139646433230859)))) (node (node (node (node (lf 1597573) (lf 1035922479140667420) (lf 1597573) (lf 1597573)) (node (lf 1515685) (lf 1144039658134208598) (lf 1515685) (lf 1515685)) (node (lf 14027448519) (lf 936849888971980842) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 136347495694364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 7231817306008113594376) (lf 11879686289) (lf 11879686289)) (lf 53332690001951) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 8633941016587685855284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 7674638245168773726220) (lf 16711622837) (lf 16711622837)) (lf 1974503) (lf 3252619)) (node (node (lf 12819095703) (lf 8855491097756464660534) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 7674737329858134196246) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 1116991671687872523))) (node (node (node (lf 1409392645) (lf 1144013269854748700) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1080989262411497568) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 7969930285327948841008) (lf 16174948559) (lf 16174948559)) (lf 3227925)) (node (node (lf 1140957193) (lf 1144050653250650140) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 828759097586614280) (lf 12148170899) (lf 12148170899)) (lf 53332287299617) (lf 3473749)) (node (node (lf 10805747849) (lf 1035926877187522612) (lf 10805747849) (lf 10805747849)) (node (lf 532509) (lf 7305631310497920057364) (lf 532509) (lf 532509)) (lf 129207851638955) (lf 9328361479)) (node (node (lf 3422855203) (lf 8855464081656258527296) (lf 3422855203) (lf 3422855203)) (node (lf 113263053914246) (lf 828752502127362080) (lf 113263053914246) (lf 113263053914246)) (lf 8121147447) (lf 6443139083))) (node (node (node (lf 581639) (lf 1035933474257109020) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 1071965575314260038) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 14026940553) (lf 864785692092792876) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680279) (lf 8191237149027105013768) (lf 34638307680279) (lf 34638307680279)) (lf 8634112179769926238370) (lf 3473761)) (node (node (lf 10404098780955983101962) (lf 1144013269855109172) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114341567) (lf 882806691967041556) (lf 17114341567) (lf 17114341567)) (lf 61030076833839) (lf 6442680327)) (node (node (lf 10773348923200854310916) (lf 139646433181780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477229060987322376) (lf 7969885240535582031904) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 206716307161176) (lf 6443188235))) (node (node (node (lf 1400971) (lf 126450683002908) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 5903624711100845686792) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 7969930297422576746566) (lf 6510288981) (lf 6510288981)) (lf 3178801)) (node (node (lf 12013756563) (lf 8855473077860397006892) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7010429357724455305228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577847527) (lf 3539307)) (node (node (lf 2214846487) (lf 8412580088802280210486) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 8191291198819703324692) (lf 106115691389089) (lf 106115691389089)) (lf 9372026984762366017742) (lf 1035922479140667403)) (node (node (lf 88859811120685952352403462) (lf 1117024657037197396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027366541) (lf 855785095410728998) (lf 14027366541) (lf 14027366541)) (lf 140204243140798) (lf 1144039658134208523))))))
set_option maxRecDepth 524288 in
private def p22524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf921dec05f077907fe02e81fe83fb01740fe412780b6049a090c05b0241048e02d8122824b016c092411f80b6047a1f1c07907c502160398084846701dc11943e780f20f9a379c7270e311ba639386f28d8b1c9c36246e38e4e1ba233ec7310cf9181e38f86068ccf1c7c333463f8e3e18fa317c72d0c5d180e39686028d571cb438046978e5a1aaa32cc6970cb11b8637186e08da31b8c36846c78dc61b1a360c6e30d811bee38886fa8deb1c4437a46a98e221aa2375c7110dd5182e39a860a8ddf1cd437746938d261c1a36bc6930dad1ade34986b68dab1b5438246618e061982302c72f0c09199639786648b531c742d447158e3616a2305c7150b51005630580148c13182400a46078c0e0052302c6050029180e30180149aaf031c02c8d5686a3061c135835099ff017467f4d1581de016c68a4d9182fa36426b9c41f1ae5074603f81d09937019c64d4d9781be327a6cac0e3194508160328204847701fc11d412d80c604b2046c07b011909f603e827c82cf01f40b343c380ce0f0a1e2c067078932ce1ce8cb2839701940e54d93850e02aa6abcd5700d5364603a80ed02d2057a69dc0c91a75348613280cd06ee0a3a33ac675046519de6908676878f019c1e34d8f81c6110a6c6c6490d1d362e0cb84b49b1315a430046918daa1a4235ac6930d69193e396864e9a9b01cc06182490082020a338c0151a9a19c26c3c07d033a35fa67cc02f00360eca04fc09f0b1a33e26c2c249018633f20fdc05d03f518d631a809e9b0701741718d189b03039420f80ba9aff03946bec421017535ee697808685370a6c05d46418e0619020d5c377035535e603b8d3e9aef194434e4d7586260c026b9c0650a0e0f126b8c4f91adf1c5c3784d519aa206ba68ccd19013d33fe1348cfe9adb03946b646ad8e5e1ab26b6c07f04ea02ea153c2a70175346e04f8d1b02410fbe04083ee84ef019413b80ba83bb077419d828e9ad70b8c6854d69806e021a6b3c61b0cf118e631c809e86af17ac1ab4d6580b20482317c62f013d33e667c82949a0334040fd47178e621c5c2d44d6180b235826b1c61b0d05358601d806a9abf031c1318d0a9abb01646834d2586ee0a52685c0591a4a1b5433881f9001e00146854d2580b2187c3268d249a3334640fe4d5b8bd60d52688c015013e34443024d598172110a352c6930d4934be697809e8c6318c404f4d579a8206aa6aac61b0c4d354e2268497091d08be03b822e9aa3192432f4d4f8d6e1a4c3164253893233ca027c07b01ae094c02746958e4a1a52307c60f0d6d353636a860a9a970e140a083888c27184c3604d498b7217726a3c7370d971cc436547258e4e1c9231bc637013d32f636386e30e791aee39886ba8ceb19d465e828e99db170c24e85f08e671cd43998cec8157108c05d404d814a02ac0264d458462027c68886769a871cb433a466d8e3e19b26a0c65f0c371c7c30d4d3b80ba34ea69fc05b013e346c0934d3d8cee34841494d3b807201aa312c72f0c4933ee67d82929a73324c3724d3789ca34162d48d050dc9013e027808c9a5301dc02e81c31a5208c43358d358e5e19da68ccd190cd934ce02e8d289a6305f40b5809f010a34be317872d0c4534b60618249052534ae2a788b28c1f027c30786388c6718cc04f469f8e3e1a7a694c1c303f5349e1c98467077934960358003023d348e041828f0c4a348639786809a3f020468ec41d01751a16342809e8c931c7c3244d1b8c92346638f86328d0b18d465c811e8c1b183434246458e5a191268bc05b0076031c683c06b19ef027c67b86168cab1c0c32a46699a0e19a268ac185023d344e39686688ca31cbc3284d118e5e18c2687c65b0359343606681ab013e33dc32d464b8c961c0c3374d0b823e01ac684c6451a0f1cb430b463d8e5e18f2682c7350e29340e30686708def1cc437b4d018ce2027c306863699ff070c0fc4cfd851e33ee04f8cf98cfe33de396862e8e1f086c1c5404d809a0232308c6110e1d33d60f78cc0992b16e464a456f8ade17f2679c485086e333a0e7c1cd039e16d2678c4550d82177c309c6130e55185630a873299df16ec2ed4ced8b7217c2343c7310d0d185630a87210bbd33ae2e383bb08d533a615c82d699cf02e425a4ce58ba20c442f34ce38b72177a670c4c3088e1b7435e84548d131cd43444cdf85760c8416b4cdd88f20eec6424cdb864a179a38cc7190b511af639386bc99b317342fe46c98e6a1b2266bc46b0d721b0e39a86c299ab0cd419b82c70475334e2da84df805a00bc26f41d183a20a0411d4cd18bda163c39987350e11333e2ed8ccd8982332e39287270db9332623a8cc7888e114a662c335067201fc0e4827f0475330e1af833499830c5c16a4cbf8cd232f6396867e9977029405484ae8d1b1cb434643bf80ce0efa65cc7030c9532de15d82d4996b02b405980329967019c21283be996317342564caf885e02ea656c197095d32ae204843c995300bc1cc839b02360b4c2da4ca7814602bc0db4ca58b9a179a651c4210885328605a81b6896309ec2c343c180ce0e541e044ad896202dc2564c9f883e110a64ec4210965326e20f83be993317742728c978e461b9e39886e6992b17742f7872119271cd4399427d8202059a0e5c1cb04fa0812648c497089a12324d6c47d090a26b2647c3bb07b9) (q (ReplayFast.packedGroup 6 0x3a862238ceb09821b0c36c4e638166028c7314e9f84c6374274ec2630e5d3a6e16083349d3306ec74bc27103f532d665a83c69d2b10b41e34e938152029c2fc85889d230e040db4e8f8baa17f2746c267018618ca359c3e50ac61b5435941638912058a1abc18f04e60d5a745c18501de049a744c26903fd3a1e07e812c9d0b1c8c37384e29d07174c2fd43158ba20c542f34e81875639fe26584e29cfb065470c4e7b88fe39e61d58dfc9cef1c2c2c94e7589321232739c38505121642738cc5515ae39be1e68c5e9cdb2ac460083cd180539ae5fc8c050a5a3032734c6e30e19399e03d807f03e2096a2b7c5d30add39961c98d109cc716542214e61992617ba72fc5a91cbb1b042294e5b8d8216a259ccb3d167205ac57e4e5980f601fc15282589caf10542b286d50c6d395626584e49ca7112422a4e518dd6138a727c2190715123e24c848e8de71bcc39c4e4d8ad21672301c05d0376180a725c415072613dc1de4e4981de346a723c079082618ba722c26f031e18ca721c3191c83046416d4e3f8a5608ea71ec5c10bdd38ee0708195017538e60708197017538de62883d718c938d65b183d716bd38ce21683c48e671ccc3904e318892123a717cc970bb938b602a8da89c57386405d807d067138a66f085309c4f1644712c6110e51351e6a3848e9c47038c06a8b0696a3098c1338b509c4308fc11746678a5a199a70fc48907c5387629683e49c37195431480849a4b34943134d69808e35a270cc07f04fe02ea70bc0eb01de2bc268dc05b1a35359e6b3822e9c2b090c709c1c3045d384602a80329c1f175c2da4e0d8152029c2fc858485470a8c04482588cef09841478677045d08c613081bd047e08c2702c58d0529376e0cc80f9025934de2128e0499c314c41a3822d066520261ac82c10665201e64985ec90070d1c6ed480188e63382368c6d108e612743d983470d760e1c36d87f9834a130a3e1c4c909c91ece223847308a91eae37786e48da3111c3684795899234da3bfc49d19da1d9e26186ff8dc21cf2368c47319da115435e87388cb30a741c5435d83ce0b520bcc07300ea1b4440487c3100e1d9c3fc86ff0df6196439d833f068a0d0c3d9877f0f2a0c6c15d82d7020a05e40d2838707160d1c1ac82a50f560d7440185c5100237ae2a785ee8ff31d9c3e18807067e0d141a1835d0f661dfc3ca880106360aec6f182d503e21fe21aec7670f86201c19f834506861ecc3bf8795063637ac15d823705ae0d7419c8e0b81e6059a704c27f06e5381e21785869c0b0e741e34e038b6613ba700c499098537fe15d83389bfb1aec37384e30b46114a6fdc4a509251f560f882bb05b11f0e03c87d50e461b2c03a87c28fab1b4440485b90bbe11f43ea4df9846e0ce2299c54f0a6537de26a85409beb1aec24e8df38db613026f8c2ab071537b636d86dd0d761c9422a85a10bbd136626c84d70065377603c80770a650a9e14c82a68fdb15cc05d46d18da21fb23f1c1ef05a91bf611b85428da301d403c8ddd0dfa1b443e1c7e31ba61f0a6eecded1002377403c80770a66152c2fe835f0f660cfc3b34def846e0cca6f6c7671bda0cfc3d94ded86be1d9c6f5c34506861dfc3ca82371bd30aec1994de7854a16726f2c1c90475378e03c80771ba9378639286f89bbf0a741c24ddd8faa1734403847b0b6e01d43f18dd99aa637643664ddb834a0e1a6ecc7250bbd375e1af85fc9bab132c29a4dd3889212426e8c05d0d461a7c6818633001607ea6e7c079082a18ba6e6c07b01aa02ea6b7cd6f09f5372e07181b6963f032c05f80c9163d37260cb80e31af9020e0b980829b57136c2a04c39987230f41ec8c3498730f341e98c389b47020c6d581ac9aaf0ddc0c08d569a7b062c171811e9a2f032413481c31a2d199e11f81bd1a79045631f86670c0e368c08a45998b32110a1d0c4f107890e7e1d0839f0b69371e17180eb19fe192c08f4dc5892e06b2334c1bb1ac219a40fc4dc385720b526e0c395193536fe031819f017536f62b485449b7702fc01b806a9b730dcc16083389b6f0d7405d4db584f2068c6bf4db3834632ba2b5c56b017536c6078812c8e2b184438a4d93833e018c6c94daf805e0efa6d6c1ad010a36ae312865c9b5334241d94d9b885e366a657c287195d369e21583c49b4b13542a34da3875207826d0c63f0c4d35066a081ac9b3f0e546cec42b077d366e2fc8d7a8c13048465c86089b330e541df4d858242191431d4d8188ce049a687c62f1a1d35ee14385869ad3114408846418c821822119c1c30465345e12180371a2d08ce6a182329a7b098469e82309acb17e425a4d5f8bf20a1c1b94d3189da0eca694c6c70b51349e077817d02bf057c3114d258c3601aa691c4ed1a330e541d94d178462359c035467580ee08fc0de86749a130e6c1cc85b49a0301ac6848d1499531b84260464f818601041248ca882bf193c0af43078cd634d411942ff85fe16bc183467584c219d2654c0731a451cd60398d848e6301cc6bd472f80ba3402396c05d1a311c9e0608d308e3f014c654471d82fe345a38dc2651a491c662098d268e23019c6c0470782fe3592382c17f1abd1c0e0398d688e0309a4694406b80b201aa0afc07502bd07e602e81f8810f01cc043423180ee08c20b0c07502c1058e03a8162810701cc04143e580f2) (ReplayFast.packedGroup 6 0x201601080170f022da44024743882e015c0c684670e86000e06482630c5e346c30b800300d52d4e30b806a900b019c4028b5316ee0f6c5ba4b5387a60f445be480580ce01844028a8a8f03019c3c08b5307a62dfe1e88c6496a7316c59dc3db18b12abe0e1872e8fdf09a469947c788fa11d43e347e7831635aa3dec7331a911e060338061159a2b4c1e78ad08e3b098c0dd82490e62021c1dc86270cda07ea2aecbd707a22f62119cecf0aba08cc75487f10166028c03280610f7a120c3c08ab90e3a2b741e483ab15d21fbc3f3471d84663aa43f887bd09060e9438e47ef8886398c28b8c8b0fd51e061198ea90fe21ef4241855d079a1ef438ecb3b0bc115761198ea90fe202cc051806700c215743de84831d9e2b9c63d83d7075631fc5a987e68abb08cc3c08aaf08623aa43f8874500ce018c0308025002e1ef41d98483090e2d445738c5b1742087c5768523044a1fbc61e843504c61c742ae4aaf84661e040128017076602cc0518ea9155e2d4e2918442955f1fc40338c59028e2aba5a8c06700ca305475e8c1295db2fd41ed8bf2955f2bb463f47818f02019c5578b7516c2019c0308a8b07b62ddc5a0c5e5090d2cee39186bb08b12abe1198781086202cc0518ea90fe2110c291851f0fce1fac5578aed88fa1f3a557cea90fe216ec2ed87290d520f741d587bc8f031e041e683d10d662dfc1e983d116c62df45a38323044a2d045ad4a9382d63682546c07300f229d41fc8a8c950b01840328a8304c6071e1128a84838b071c0e2860a901b176c405c60b0e41201654883cf151d1e060308a93016602bc2574747874a131c27584e30fcd08ce03082331d523b643a3848715211a7e031806114fa05fc05980a30886019454180671516015c2cd8e63150a2a545a880cd083213dc34f83bd001a004468d469f8d421a7c65c8633001204823a3ced90466019c0308747159a051c57347479d52203475487fd046602cc051806500c21d1c5688ab10886398c3c08ad68e8f051c3a3823300c2087c55747478166028c11987470886166c402814703a60194030822a900b02cc05182330e8e110c73187fd1d522034032806115da2ae43c0c4f70a3e2cea3a3c7fd1d5201843a3880d15d11d1e03087fd028e2b42119ced70f02051c119472780ea1c9a119c7fd04660f4c5a987468f3b09bc6b5474784660f4c76b87fd0166028c03287471902110c60b821f17ee00ec0dd8225187e0324131806b0cd20c8c189861718ee344c0fd474784663aa428f880507761f62119cea9101a3b5c3c08b810ffa3aa405980a300ce31fc2218e630b36321461e8b53100a087c2918bf5046615760a08bde846700ec0338065182a1d1c064827100c62e8438e806b0aba0c7430b880b04661e7411b8c2497031ff475480b30146019c4068c7f0a3e110a5b4c31d02352cee5a988048f033b5c3fe8ea90166028c0338b3b16ea110c406806716ea166c5ac8b6903a62d4c2008b0304ba09243c04b7187ea2c0a5b4c0671d6d2cee3fe8b3a968f087c5a34b4180ca2d3c13180c90376018c59b80af029a2d040bf87051ac235ac16e861716d2344c6af81fb09ee2e025b6c22516b52d4e66685e096770f4c1e686b31d9e2df2359c0b30146110c2cd8e6307fa2dc45ab80c90d660fcc5b646b380ca2d2c27b82710832018c59980b30146110c2c580b1015e015c010802300f20e4c359852b0a5a2d4c11d823d19f606140b38b3a9daf1ff40338ed716c62d841e683fd16bd3b5e76b81430ffa019c76c8c5b18ca3b6e1e683fd18a13b66754880c9daf018c0308ecf02b13b56033806500c6015c1e6803d18062e445e78c2b04e2031c0bf806b0c2e186430f8dcf0c4a183462b829507ea06a40428b249a63009400b8d309d3f3a7c00683bc9d6f087c5a24da1806e34966928084974f05cc6d047fd8ffa3aa42438eb696232c445d3816f162d2c460b9816916213ade1ed80b3015e3ada309c5e10c26332275bc4af1d6d3b4e2dc85ec8ffb3aa43fe880d890a11e43ec47fd8f8a01840338ea90faf121c57347c5886e3aa41e783c90ffa20342f087230d761f1466487d69da306ec74e4ecf9d52121a3fecea90ffa01841e483d1079e121c56e4ecd87260f8a724c1851c913b06057802102cd1ff601280170a460eca3cec7810f3a07643fe4da1810a36840884eb380c201cc03c8a7707f22b3a755c7431a35165e138826315ae165c55f4ea99d523acc2f2806700c2009400b8ec1159a3aac75c4ec180c2009400b83d107923b02765ceb915993b2616083049d8f13242714ec5888e33aa761c2a507153b067558aca9513019c54483d107ae2daa544c06700c22a2c1e48a889d7f0aec16b4eb987a20f5c6264eb780ce018457583d119053ace75983291d713ace75483291d6e0f3c7594ebd80ce019403083cf07b62ad275dc47f08ea1f3a645c06700c22bb427b8ae698ef02bc0338063174631fc17184f718ee357c6454c8180ce02cc051844319120f4c6404eb7816602bc75b4eb9816602bc6358eb78bce173425a4eb583fe192c093480798ba13dc63746d9900e1b62759c06718b93ac62f88eaf99521cf2756c35f0711380e0f88e0305a93aa619480b30146009400b852708863aa4755c52507653aa60308ad100ce3a9e62c8ea5879a313a751ce7b1be534a62e38d2919d5))) (q (ReplayFast.packedGroup 6 0x13c5c280eb00ca2f145e782331a76098c30b8d430c8a34f45ea81b1038e2c5c588832f1c2a2f1a0e3c1410466013c0338bcf036201945e28d3b0c3e183413180c90146005c046823d067e0a3a0d8c06700c62e140758065178a34ec30b86190c7a18940648039022206c45ee81c717ae0e9c0428b17043e2f04301807907ea2f6a0e3c06707fe021458b41b180ce032421883d70aba02142018b16809f0504119803900ce019403180c70cbe013c3a281c7013605fc5c58b9f171a0f5c3ec8d3b1736186430e86210cca198435b81b100c6019c0328b8b004a005c69883b3170e13840dd843d0516077a0e3c2330282019c03280630d6631646098b9f187603ac69d86170c8a1c1c0e38b4118fd1ace1198141018e00e43ec86b28e8b013c11980c7028200e403380630eaa1f64112874517211d5632f8067044a3162027c65f0466050406380a300ce0194031801702e605a43aa8c13173e2cbc5dc817f011a08f43e5804f04a22fcc6118d61037609a46b347cb80c6019c5cf8065182630ec3b18d3b1ad6185c6398d43065e384c6114755828208cc1eb8ec10ea91d8e033826304de09a4619832f18311d560b480c700ce0194031805716222eb45d88b83176a05fc1fc8bb7044a01e42048baf1a76098c67b474582fe1aca32fc233028200e405980af0146019c010844308020ff40b38b110eaa197c1d585230ec5197e0338063165a2e6c5da8d270f9d08ce030806700c62a640a08acd04661f2c553817f01d60484324865f0c9a1834323880515ca033c3ec81ad02e61d1453c47d9897a1ff23a2c0cf00c2019c0318a9902fe03ac090864d0c1a32e40328ab50146015c00b808d047a29f455e87d904a210dc21a8ac30e8a098c31a4a7d80c2019c0318a9902fe03ac09086471a6a019455a82691c2520160308067154e02cc05184430b16201401f804714f20ffc56c48058c4a01840338063153203ac0328ab500ae1f3c53c83ff15b20fd43ec8ae3157a0e443eb47d98146005c046823d00ca019c0308ab504a22b0c13180cd05251f3e0b987ce8faf01dc0e186048f9f030404247cb80c2019c3e5814d15cd1f2e05780a30f9611fc24187cf036e0c9c3f847cf80c2018c238810502a51f2e03080670f9629e403380610802100c57283d515b11f2e030806700c62a640758ec1154206146c2803f02de04423a1c63f0ca51a7e0b98dac864300fc0608ba6846701840338acd06520184033806315321f5c0e3c45f08f211f475487f08283019c030823302820c843a181c70d3e051c545469f80c601840a6814714fa29fc233869e838f02cc051874308860c840e3823300ce0194031806100ae2b345588a971596105c0c68467071e398c2cd8e71157e13dc1de86a50f961f1e2008a768e870c840e3806700c21d0c5668acb07922b423a1c1c706421f1c3a147cb80e6098c06186388e8701845448a8e887738942c743218282019c03283210876300c0a38b4c88770c840a0843b0e86019c0a68147167d1d0e190814100ce2d840a18bce887702cc3a180a30886162c21d803d06420504119806700ae069406381830f96398c2cd806b18be3b5430b841b04e21d1431747cb8306031c0338057028e1f647318b79083601ac30b8e470c5e2dcc0398b708e8710ec1eb83210282019c62c814716e91c7617187048d673504035460f8492021a21dc067038e0c846268141028e2daa190c3d1079a08cc20b81c7028202cc051806700ca018402b8321031a119c21d8ea71802110c731859b1ce230a427b80c91d3e000a21dc2330282071c1e6832100ca051c5a582250e862d5a190c063171e051c59941c7864205040a381c700c21f2c1d2823300c610ec2338a7d0d662cda21dc1c704661f2c20b8321074a0194031843b0d662cdc5a7818d0c1e2c1c1fc8b7b044a2d6c03c80570005183e1d286b316da02fc01b8065169e015c38e8b46887701841fe8a8e838f08cc3e5841706420504031806107a229f423387cf038e12f40a68a7e838f018454684ed15022a140318a7d031a015c21d84a901a2071a254c60f087910ee21d806100ca2a0c0dd8a8500c629f40c680570c721b5c254872f0bd2162c05980b100c213c42aa858715291f3e012801707651f2e19081410466019c1fe87cb16ea1f3c25e814d167d1f3e033806115161f642f28063166a063420680cb00ca2d3402b87cf0c6618e430d866d0d6e201421e858b0a5213c410f81fb03762d12402c4ed1ac22d123eec1bb03f11f660328067169a098c1128b588f9f019c039807916060fe45b947cb86421f1e0a381408f6b155427c47ad8aaa0d2c71e4321828208cc03383fd07ee3b043d6832116c2316462b8bb10912050c3ee84bd179d1eb60308ec107ee0ff45688a87159e2a7424481430fba12f455243219d820fdc1fe823300c60f445c98c611766119c24487ca828320140a0832107fa019c03087578eae2b341ec8c4c8eaf0f4c1e58aca86430504402806700c22b4c76d8c5a835316f42ef4141900a018c03083fd028206a43e38153064e329a0d4c06700c22a445bb83cd16dd05064028ec108020ff4218823300c6018401080170282046c19083190f8e2a4c0d4846715360f345ce41a98f9e1ed43ab87d90f5a37b40d484c48f8f3aec3e387b49527019c0308ae717be2cc45dd80c71525) (q (ReplayFast.packedGroup 6 0x2cfe2e085550bd92cde1a18876966b0d0c4554b33868622e24f8c9f113f12cc61a1833b10c52cbe71a8a8693e315544f84b2d86860cec4334b1d8a9e156c52349f38a9e156c4f94b17893212744e44b11889239d2576c45308d60f242604ae380aa0eca55ec36b1d352aee24c87bc956b0d0c4204aa19c6e2b4a2cbc59702b12a662628ccb0bc12a562a689f68e671ccc2ef4a93877613e2548c10b0f652a3e1d58cc8951b0a7412e4a8b90760cfc4904a898df61cec2f743b1907e0cfc49241f3876207cc2774a858e4a3522541c5551c792a061a1833b10b529fe419833f123129f61a1886c94f30d0c442430f861e0bfa48fc91b067e20d2405c80b11ab0d0c19d8854901720b419f89128ea320e419f891e8e971d443a5480588f227423fec6010bfe174c2bf47d9853a1f623fac5cd0bfd1fc6079811a8ea30d0c19d87508fd70cec1a188608fcf0a042c247d986460e123c2c5b90b7e24423a5c74b067e1e123ebc0c11b451f3e0d0812c80c7030403147b58b821ed23e5c0731d191f160688e048f63017472247a78316371a1fbc5bd07ed0dfe03d837e8c1f010430741638312058a3c0c0c501091dae13c8e3a810700fc0414763889a37ea38dc0cd0e351c6602f8718846706741194755833a059a3a3c03f0f9d1c0e0d18d5e817f02fc381453b833a09f20e8c53b03a11d162178741850202ea359c5af06651aae14483888d3f0d0c3b546958b5e330a32fc2c1060118862628593034a0a241c546158ba6375a301c0391aad17de15d83348b2f36c40ad4581847e34822bfc429050214f42c1455d885e12ce0d18d6488df070c74443f788ee111c23743f386860d1446a43818672093c662437f80c2034c657437b8c960492172c1bb04de07e2032c5b900c909162808e948467109c25941df89ba0fac2a041c7833e0dca0a9c57f017216020a0c23704ad04560238114816716ec2648e850bb902c640585dc815f13dc74b40a38892114a032c6150bd9018e01f869e80af19ac0fc402582fe033468d402382e6368200bc0231682005a011c141002e041405780a300c601840a98323036d005e00b814100c601840128a9701d6008c568840b038e063423381df157e02c41198061004a05040318a9701d6008c568801707922b2c059864700ca2ac402b8d31155a06ec302839307ee2b3a119c02500c2005c0118ad107923acc56541df80c2018c54b80651562098c0688eaa838f0094030801700462b441e48acb0f0211c40328ab100ce018c56a87c51d521fc40e387a705fe0d1c3de87f50bf217dc56b830509ee16cc28a87ea838f3aa43f8806115aa018c54b80651562019c17182e515921ef42ed87f50e4617e42fb86e715ae13dc3f587470a2902ce0128061002e008c56883c915961e04238814100c62a5c07580651562019c69e8ac9009e2b543e28ea90fe21ef43fa85f90bee2b5c27b87eb0a2a16cc3a383050dd61e9c39482e50bb502c6022821b1559008e0308025080229dc1f9801700c20094567841100f205041fe8acb008e0e3c0318a9701d6019455880b30146015c01184430b2e166c7608abf153a030c0c28630804701cc0328061156202c402b80230d5a189430287d707ca06ec55d852b155a08ec11e824f010e030c55f4025804a032405f801707a2071c61684011635071e05980a3038e166c22141c780ce005c1e88ea7004a02fc0d8c403164d00960a0803900d600940d883f70282005c1e88063172603ac0328c070c2e00e463080790726180c6988bea83630ff4012404f831a119c0904025802e0f340328c0107a2313c30f860d0c2e1aac68980b30162028c03380610046110c731858b0b3639c4614841909ee099c1498d330ac608f471f8c1a802f050405980a300ce0194119804f002e300c0128eb918b2110c731858b0b36317c6158267019234ec30f860d052a0dd465340258466005c03381410072013c0318b910362316406580eb00ca300c02b802518ba063420681c703be30ac1318d3b0c2e18bc03b8075183a0cbc5d841df802e08cc0a0806300ce2e440758039009e06c462c80cb004a31740c6840d038e02bc0518e90838f018c0338b9100ca300c02b82ff188609bc17187410d09009600b80670466050401c804f00c62e4401281b118b211c40328c03092a3aa43fe87f1038e077c1a382e305fe1e9a0efc0671856069462183810f620dec34a85e0838f005c0328061051234c411541b180ce02cc05780a30802110c7318b250b16166c62f80bf00d630ac133861f0c1a0a541ba8dca804b0504031801700c204140ab401784660504033822506fe005c61e83db1876019c2008b1d017e00e4012861900d5009605f806700c62e340328bfd007218940428087043e05bc5f28baf048a1d8c60c8669065e0b8c619401786fe06c40a082330072019c0128017038e10045a88d3b0c32199410f8aed03760ecc270824703bd071e064803900ce0ff45a88d3b0c2e18643228625043e071c59783db1661071e0338085010e05bc3078243038e2ea41978be286ff0534027428b831a047a0e3c06700c62e1c5f880eb1a7906c60278233044a329c1bf806700ca018c0a68c390192071c1ec8b9b181e06c463841c78192019c03280631742305463a81b184c61f9a027c067009e2f3c0d88225179506c60a0806700c6) (ReplayFast.packedGroup 6 0x36060c68d809dff13542a14efd8ad2150a353c6bb0d4d3bee60482e3188d0c4e26d86fc85ff0c4c17f4c4b989613dc6214ef987c2150277bc44708d52dd62408b749c4b38942ee4ef5956213dc5664ef3855e182a778c6e70dee1f0c298c53103a608b412b4eef85120e12776c6fd046e30e2338c1bb0ce20b923e2c2670f890dfe0d1837e8c1f030c30740838182020a72bc0791cad1a1602d86849dd705fc75d4e4980ea392215fc12d057e0b5a774c1e7196d1fb62b887ec9dcf0e1471cc27b1c710d8e1b2836301752f56241848513c5161605380a90b0904a609483049463194430c450f8a1e16d222bc44908ad28265ea8a0914613b9649580a312913b8e03e807f06713b866208c530bd6315276ec0811db93b7e13a827b0a851e0602187809dbb0e5c0194ebb81d60482707c2a504b930ee0528e0e8b130a1c2c44c3788ce3922562cac5186e0f3461d4b17988e31ac2f58c6c91873aec46189dc8587175c16185b491f30af415f803285870b0c58b48f591f211fc47a4edb814e02a42c44b17858a00ca001c05d0005282624e8a0893972c5c4e54ed998d217ac6224a1188fe11e449349d9988e30bc1bb8bd29397272c25289d881ef279423a8a1081eb03d407b85b4950b2a147694db78bea16d21adc35b1b6d26a623e8483067a26a276bc33b124d11f6241847d11d92726241847d139112a62c684a89dab029c05283729d9f0e541e1452f899614ba760c3171be13aae75582d4952715345494d4f9a9e10f275ec5c3197a17b26a3c5c3094a11346a385ec9d77112422689d4901b111c4064cbd997a11b275bc35f06460e1a759c54b0bf51cce2dc873297730c345dc4dd988f63762755c1e503da00ca660cc9903a63302754c30b196d3a9e19d890c9d471b247184e9f8d2e188a371c6e30a613a6e068858d04ce33ea730c34112552f962df8be4992f176c64b8e5485b31b9c35d8e5505b21152709c5cb056216a2645ce610e112f8e2e1844d094a351c2f84b1d99162f8a527cb1d1c26293a74bc4151d2b1abc1f14e8d88fe3a323b3c7670be13a4669c8e5485b304140e982d88db31b642614a89951214c626585309d1b10dc7514b45886e39ec5a24e8999b210bc3fa4e85884e12ba6f4c36d19b20a046f44e6388fe2eba72ec497098539161cf83c69c7f2dac2744e3b8b8e111c72f4dd98b7a3762389c713098138d615d831f0fc538be2a78cae9c53127459f47138dc21c4a704c3391c120cd270ac6ef0e11384e2a68a489c1f02a425a4e058a9e17142f64cd586be33526fdc22d0a61357e39486f509f5190615b82b50c82043a33cc1bd0c0e19e4117448d891a357c2484df38a9e163a6f6c4d31c1d123e224848e9baf38a42ee4dcb899e156c29849a9890a26a26e3cdb912ba11fc49a4db9890a120c4954dad895a31aa6d1cdad08fe12146d14db19a660cca6d6cdb1090636b26d8c9cb08fa279a6d6c4751425368e23c89d4933b16e42df85bb1339368621384291769357e0ae8d5e9b0b133c2a685309ad735ac4a98497128d35ae24e84991271359e19a833700fe34ca6afc4950d29350603e807f066d34ee2178cac9a670b1c164803299ab0cdc19a807f0b5e335234ac69519c134c61af838699ab0d7c66a8337050217f2693c4af19ef10bc2fe41d1866607442da4ce186be17fa5b9c49716e6324221dc43b19c53336267855b19c238f2665c21b09dd32be7138d48994f10dc21d8d4899170d0419d88e2990308b463bc2c106d60cca5ecc46b0d8a1b323fec7fd17b123465fb883991a220e2502c499140931d61a58cec97ab129424c8a12919f2f54467483f868a20fa639c339066a31c613f823a987b12945054c398b660cca619c3f3107930a637484f8984b325c2ed4c2385820d9c1994c1b8686217260cc2c10ba216d2609c3730665303e164833297fb38bc73f4baf87563a0472e86ec9187111c504481391860cec1a18812973b0d0c5ce48c391862eba5fbc341068620825fac47f0756114a5f9c34110312f8e5f1891897e3156c2e085ec97cb0ac44064b9b84062e6a5f1c33d11952f7619d834111d52e060b38b81066d2f6e462834510592f661af86b297af12742f64bd5868a20da5e5c5d106220c025e3c34510692f1626485bb19312f0615885c90c152eee267855b15252ee6155838495db1b8436386c10b86111c24e8aec976f0cec41a4bb58b9a17ea409c34110252ebe407833d10552eb62dd85dc975310c42a5859c974f0d0441248c3867e230a5d0c34110292e7e19d834111bd2e761a0881c9737175c32f48d1868a2342461c34511852e36223885697170cec4194b87868621c242fc33b10bd2e162ea85fe970707ac12b4b8182ce36e2359c6b30bfd2df6160836906652dee045825896f31d3419f878696a30cec3a9492396a2248a5bbc0b706e52dd62618ccb0bb5281624e8a048dc71be43718e7e96e71b2c6f949ab867626aa5b8c5c5069617ba5b7c5bf0bb92db6252893a8163133c2dd80b096d71b0437645158ba614525b4c837067e24725adcb3f150b2a1439c4b5986062d5e0cc80f902cd169e2d384548ffb0d7c3fe4b5186860cec4324923907a0cfc4914b3196622a2a5a7c34310e92d361ac8e9a969739e43914b47868622da596c7230bc11fae59683b08ea31fac3a84b458e16163a5a0c5e51549)))) (q (q (ReplayFast.packedGroup 6 0x10247a0c39107c908461088afc9d6b2bec745c22515f907fe1438245085a00ac05d400f8316016c1718e8b0c6634fc336800f03fd3a2e004800b1d6932fe2c680d104be0a0c13f8af715f23d0457a87ef197e3d32325c1ff0c963a2a7b3c3d1160d3d7e1be87029c43098471046a395fa081c57a421d843a2bd2090c6a10d4632e46818121001e07ea030c06101ba02ea798c18104ca18ba09acf31027a3d7c09a8afc9ecb2c1458685011a6d04f609e8afc9e6304ec7984d6d84c609a457d8d6d15f13d8e2118d649e6304cc7b08f31160d3d8620584091e7a2c0a7afca7516123cc41ed8b069e632c247988a7502b60bd417683d316060e7c64d4f5d873a326a708cd091c213d6e1e7814e9eb304ec584423f847e2be27abcf4f1c453d560968aee9afb105c6be8b0a9ea7003c0fc414982922bf27a8cafb04462bf27a7c3d1079e29d40a58b089e9b08fc1494f4b85e62bf22b0c2ef15f9093e19585e9015209fc1278381055a14ac2bd858b0ac22c32557c077155d3d260bd818316163d1e21084ae96a707f43968d1300022d4a7a0c3d11e81053e584814f15f93d161f88b008e0308fc3804d7d8822102c5828b07010235f27a1c07700ea2be467dc32f15e1158e131805d0e5e18dc67d81b903861b5411e8af90ac60cbc295832b18e53d0653a821d843a2bf279fccb316053cf66598b049e77081c57e4f3984262bf209ccafd027204f453a8f3787a62c2279acf35026a2bca79ac17d1bb62bc2799c22915f93cc609c8afc98fb13dc1c7841907792ce6068840f0b1a10f256ecb3915ba0f4463e4b3987920f34574416f82de2ce2797c17f08c20492796c0eb0d093c7e03b8f1e9e57106c3174f2980a6046a790cf2104b537160c28cb90caa19840908dc502c13c9e19c819b06653c960e9814082bf03bc0af401d803a00c41d94f23888e11dc22a4f21803200a47904c2781a2309a790c2a103e93c7e13586849ccb10447324ee385823b8a73fc16b035937fe03f807d1bfd35de38c8d7702c530966128e7e9e3b01fc0408da49aab10a46bd40bf9aaa02fa6b1c43712850a566b18294824703ac0914f1b8a961bf278cc2cf1789202611b88089a0b341427140b38166228278bc22707153c560dd8f1384c607ea788c6250e8d3c3e0c180629e1b13245e04ed783163aea4d3ced7134d260e19d8982813f034404f4e919d2237aa6ebc4cf0a9a375a773c19703221a52744c35f1d121fd47738cd89e170c946ef4ee79dce34c2782c2890a613bbe1af83849db303246b04e39885e38e2769c5751769193e1bb82650c9d0a3e1478d609ce72ed46da8cd89ce312647694e698b7a125c6674cbd888e170c676849d08e632f266bce8109063092587ccc7088e335a332c237066e0ccc07f875482df39a40b78b0e83bb19ac33686650d060772734c173161d38960a98583085e17fa5d2c41f07890d8e1b185fe961f2c540b48b0e82df05bc5d24dfb9c4a164a6a8c0ef0241330627686d2851f358c147409f84ce027a613c1bd047e19da3b0c17f1aa2047a3afc07704c208fc67e400d801a004e009872e8de7106c20784c085d7016c02e82ea8aaf155c25085ec8da701540fa467d91f200cc08b82d68b4b1bcc2f844a7894e058432886d2876b155473943838b1e39a4271428d8dea1cea11cc61109c61ed41e4858e8167216c1da87290e42184464980b30a420c9444c8527113a15541468a828167227c059889710b60ed43908c930b7208e42f783470e461bdc1c18e710b4a13ba2f5c29d028116961d287230d7621b424180a311110e0e26385b309aa0ccc6fd889a8473148c44e85550a362262059c85b113e16e41da872119261ca430880b3113a1d7c40d834110660c5c11c85ef051b1644126c3471ddd08e644f85b90166227440d83411066169418b83b50e421a2464987290c221c8c365867d0dce1d8400b854b0a9e155c2ac85551136226426d8dab0a8608b465b823903a613942d184cd0bd617c41c1835910920b9c174818d0e5e0a342c980c504990e0e18b8cb70a9617dc10d8383184e34742c68ed88bd70f841a385eb0bee057424988888b4b16941578cc08ebf216c059889d113e0ed43908c930e52184439186e7053a1d7c782854f0a611d7e11e85b910b61d843af81d309ca3954263889b046e1bf4404854b1092163c76985ef1e1316440c7834d0df53c160a0889a9dd30c5c77440b3913e147c44c80b3075621b2738c1eb03de30a6786881a876b3c1444e85e91a92227c29083250a4a226444b84c90aaa30a414482270b221c2c38686e70dd2138c3da83a5076a0f341e48e7115a2108c2584c299a92227c2928897064a30a47858f091036076465b88329e0b149c7824f0b98523c2c44c8f0f113a3c445d6889e9e230aac0e9881b1e123c42787cf0b1132074c614881b0aaa352444f83251e1e225c739c7c31e0e1b9c1a3870b1ce53c4644b8f0f83de3c361a088329e1714847824f098a420c9444c8385068e3c1c293889c9e0f2a0c69ccd390f8530a67838897053a352444f8521064a22641c285c109920d1c43d8527113a2a0c2aa83bb18521ce2783c5251e0b352444f43098612370a37dc0d1081a33f2298c4cb0dd61bec29884e487130a941c44d1d832201f40718d1c9e07063422f8eba9afb037c03081a31af93c06076817d02c1) (q (ReplayFast.packedGroup 6 0x85c07c8b0d02ba04e4581802f00360084013814f080e105c20880bb16162c14749853d05df34cc19c424f95f6085c79c8af702722c0c04a8aef0042009c0a7816315fe093c203840b1afa02ec7118a750e0a2bca127cafb02c62bfc7be80f9161a0254577818500ea04e4581806101d20084013814f1a7e119c585842f1b6617e47b18d8b1e66039a0b1c2171efa3ce457b816302722c0c04a8aef0042009c0a78407081602ec58380df1c4629d438e8af2842f3df407c8b0d1e722bdc04a8aef02722c0c017814f01720a1c57f82e302c6105c2088b0b160a0fbc2be84b681f33ce457b809515de061409c8b0300c213dc20c80f9042e2bec7be824f05c60e8457f421781f202e409c8b031e722bdc04a8aef029e09d413c8af915fe070c17182ef095e2c2a07cc13916063ce457b84f7012a2bbc0748021004e053c07c80bd1eca02ec5838421083a2c2c6bb8b0481f304e458184191e722bdc04a8aef030a01d402d80610c6e340c10b8afb01f202bc53a837d800a341a10bc09515de3ce457b8afd02722c0c20c818500c201d402d86371a0613dc10b8e9915e9093e09c8b0308320254577818500c201d479c8af709ee1cb20b1c09515de01d40c280e900c21a1209cc1630272141c57b4139812a2bbc0178139031a36745854139805e009c04a8aef02720b8c57f806102c613c41ce83a105ba053c57e83e715f60df43888b071eca0dcc02d8aaf15f20cbc57880750e5e18dc0dd86d515ea093c1df43e787ce10b46d743e780c23df41ce816309e22abc57c809515de04e41718aff161a0f9c2b1807519f50f9e586802f0b1a326c58343a184f209fc57d8af91efa2aba1cec02f080e0efa13bc09515de0084013814f1b6a039457f827705c62bda10ec32f15f1058e01783c2827336bc2158b0b012a2bbc203818d083e2c1c7b280e900c2109458280790d0903f617181f881f33df427b8ed10439025604a80b9005e03e204ac02f012a03e609c83bf1605025604a8f65160e107c5818f3314ea031c57981371e6d025607e8aff012a2bf41788f34812b0254212841d16062c1c1e883cf1eb229d204ac0f915e201d40308407012a2bdc02e86350caa03a45828163161610ac108c139160508360108027029e02f47b280bb08462c1a009c013077903f607c834701f60cd204acf4b01fa03ec0168205012a2c0c28585130b69025607e80fb005a081407c8af100c208341088a75073a02540c48b0b08423d9a1cec0c91ee5025604a821114ea2c3420c805f00ea0e72106cf75004e00840a780bb017a03f407d802d040a0254586841900be03e4578807500c208341cec6a31a0d08360138021029e02ec0be8af307a2388a030c25f073a2c340168061041a140c102420d80c2083457d82650ac10e7603082671ee50e060b18b04812b142428740618122097c074802f00360084013802d029e2bdc138826f04c609a45868aff15f62be404a80bb00c229d4699832f15e20e7411d8381054e2bd47068b0b07de2c146b08a3102c50e7657b826f15fe02541388b0d073a12cc585439d95ee09a457c8271161a14f4582852b04de2bfc1978af1013a03a4017848902c6195c35a83e707260914581409595ee09c45868429160a10b45818393085e2c2c010839d160e09a457c826315f609bc57f809d012e0254074802f0036009c699832f15e212240b186530cae1ad41f3852b07022bd40dd860700763d6c53a439d84e22c340a784231ad90d560c78f3505e22bfa177c27108ce13dc32542e5881e106420a8b0716062c140408710840f17a4579817f05ba02f40508afb029e01a40738afd05de2bfc7b4837706aa1a3c30d82071ee102ae13d80aa82f7340c237414f82f63ce457b82e5160e3d947b68a7502922bcc0a78b0b0342068c0ce8aef15fe2bc470b826f05c601d434284330ec1053e1728b071eda29d40a48af3097a10347b28f3915ee01740bd814f15de067c0cc8aff15e209bc03a86350cc23dea0a7c2e5160e10347958b03016e053c0cd8aff07420e720a7cf6d14ea3ce457b814f04c63d420a7caf105ca2c1c2068f6d14ea3d94724845f029d3db61728b071e562c0c05b8d8387ae3db23b0cd830ec13dee0d78d8386ee3d421cecf3915ee0b945838f65073a05ec1378d82873b3cac58180b700f22c141ce83be9ecb032c0678f7a9e570b9468acb070cd30f4433442e585ca19a67998a7485cb3ce457b805d02f60b9457f81950336068c5798af11616031c03a86691606345457e82251b822bec5808263007a341a68ac41b08263d92334c2e515fe066c5788075032a2bcc06381a31616067c5778e171e722bdc0bd841708ce013c0018cb915f618746b08f8285cb3ad41728aef03262bcc063819915e201d40d08b0b016e02942218f3915ee09bc02e817b0b16165438d8b0d1e5619fa172cf3915ee0b8c13782e51a2a2bcc063871d0cd23e027c1c21b15e90b963268d031e722bdc171817b0f3a0b940648f8195ea086c57d4f7f8f3a2bfa7a2cf4516093df606680c91ef72bcc0a48a749ef336645814d158326064468a8aee8ac3158457f421384262bda7bbc3a116053dd61088a749ee7083457d4d159a2a2bc27b8cd6115e908361068afc9edf1a8c6ae4f6d9b322c027b5c19f02591a8e01d86a29ed309941398afb161a039421182769e9b) (ReplayFast.packedGroup 6 0x3ccc53a807515e200240338aef0316018405e800d06ee358430b861d0eaa1a34322866116161c1c0d7849d06a5019e108813d001a053c096813505ba018405e80a91e6629d40338b071c460394579815b15f60bcc17882f505da2bdc57f8e4504c606042788b5280cf2c2479983db14e901860308b03013a019c21580ff1615019e0338b0700c22c0c7998d8314e902760338b071e6629d404e83d7160102760308b03072a018458183bf00c22c0c2128b0500f20f0c278812680cf02740308b03027205245828b0d00c22c0c20f814f00ce05ec0b18e1915f214b479c8af703863ad413183070fdd05ee0a48b0500f2049c0308b03027313c45d2412782723ad479c8af704c63ccc53a8f7d00b2049a0b1caff083e053c0c7818116162bcc6d38d950ade12d20a4c0611e7d04e60308b0302722c3420a8f3c8273018458181018a0238ca030c00d029e018404d8101026a04b2030c00d029e04e416e8f5502923ccc53a83d3161205fc0308af282733ce457b8669160e04e47998a751d6a098c0fe86730d26052404e8b0d07a62c247a48af3026e2bbc0c68b0b084236546c5858b0bd215920a4cf3915ee19a458381391d6a098c7998a751efa00340a78101025a0b745a9413989ee04e2080c669160e040409cc09d1619040608084f11d6a3ce457b8aef0cd22c1c1318f7d029e10641278017155e119c57c8b0b0842328c25a8e190add040675a8f3915ee098c7998a751efa01640808b0d09ee10640bc812786fa1cba080c669013a2c1a07fcafd06aa063457740f984ce18ca074c1cd05f60812055c4d509dd027657e82131d162bec57e809d15e63df42ca805d04c608a410f8a7515ea00ec0dd8d610c2e187c6a18d130c1a07ec05584f115fe366c7108b0b15f200a42bf8b04815734841a28d56813b038c04ac5950127108c221408f872a0912030c14d15f900a60c18e4680430394055400f802e003a009c79d15ed003e009814f001e09ec6bf4013801a00a400c802b01022c142088b030a0232d2007caf314ea2bec0078407029e02ec0098af7004201841038407029e12d2030caff06ee29d4049809d1e762bd4281828f039608fa010c407029e3592009c14f0e3a2bfc2fc84070969003e142828715ee1c7457f400d805e04e4581801315e203fc080800d080e106420b8411161a2c2c58283ef0a7216d42f98232801b004c578809515de01840748021004e053c07c8b0b043a003c0068b0d02c610bc05d808f160e388c6c38af3004a2bea047c00f01f22c2c0068b0d02c6083410e809515de0184074808f15e605fc68d408f82723d3c581400d82722c0c10b8af709ee03e4585800f041a087404a8aef00c20084013800d02fe2bcc0a48dc91ece29d2007c21d042e2bdc09c8b03012a2bbc030808f04462c3427b800f15fe09e413f8afb15f232fc3f78b070ce61a947258c7d1e89023e05c821d042e2bdc07c8b0b02722c0c04a8aef01d2023c7b28f7d160e2bec13b827b04ea049c5868af90c9a13dc0bd4223843a085c57b809515de0184074828705022bfc57c818b05c635e210ec0f91616053c10e820d017212ba10ec1391606025457780f916160084013821d02fe2bcc0a48a75044637247b34223817232b210ec22315fe04e458183bb042e2bdc0098af100c22abc10e422382722c0c04a8aef042e2bdc1718223161a058c1dd8061042e1cb457b42238446085c57b81391606018427b872d02722c0c10b8af709ee152c07c8b0b005e0084013814f00ee01e40bc8af9160a109c1f780bb187614fc28a4223842e2bdc07c8b0b02722c0c017814f0172088c03b807915f22c1414083ef161a12dc29f84f70a2a05e2111c21715ee0254577805b00c218cc3368223161a0a0467f8af8844704e4581806109ee07f210bcf7502722c0c1e880f91616053c7a38b06841b0084013814f017a3d9405d8421160d03e607c81219e722bda07cc0f915e6085c57d81391606083458684f7012a2bbc0308afd0242031c1114121831a119c00640f9841a2c3410b8afb02722c0c04a8aef01d203e413c8aff05c60d5c6c68d8081f304e4581820d161a13dc04a8aef031a119c0098af100c2008407c8f65160e347458281210e31083610b8afb012a2bbc0c681391606119c03080e904f6083468d8163805e058a111c22314e9093e27b800c842f3df407cc09515de063409c8b0308ce0184017800d09ee2c3407c816380ee01e457c8b0508520e8207cc09515de01840c681391606119c0748d1a801b374400683bc802704e4581809515de016c0308075030a3ce457b838115f6093c7be84f101f22c2c23384170c721a9400940f981f22c340b18aff0bf2009c1c08afb042e00840a782ef187602ea0b1c38115f63ce457b809515de0b8c0b1438181f22c3479c8af7012a2bbc0c2807502722c0c03080e90042009c0a7827b041a0bbc05d80e5160e102c57e8c370d0a2c2c16e82e31ebe2bfa177c0f9161a04e41778b02849f03e458681391606093c177c4231a29093e0ae802f0036008401382ef02722c0c04a8aef029e03e45868afb042e093c79c8af705c62bfc2598b0b08ce009c01080bb1efa0614030807500b60e7431c86d70c621944074802f070217a42558489160a0e8629e83ee87033b6c29e8380873b02545778f3915ee093c1718aff15f6))) (q (ReplayFast.packedGroup 6 0x1bf4214854b106e08dc545874f0e961a3c41a86830b221c2c38686e70e4a1f0c0e9814102923b7c25880d701760dbc7938bad066e0cb4491468390260a240a081d3178a1a0a349c82b10260c4c2ba87eb0a961a34160882916e21ce439285c509b620ac2ee86838d06248a346c813062615d43f5854b09b608dc199868d068e3254491468f902607ac0a483f901551a0e409868d067e0cec34188290dfa152c0308429046e1d3c3a5832d066e1c0c143868f1da60dbc41b80bb0b920fac19f833b10620abc409874f0e9634cc04481f30292202c41a81d308921e52347c33f067620c441483e10fd62dc439b86cb10663244417432d867e0cec41882c902ba0cb43aa87f50fd6351c417468d8d061bf411b8df906663c9c14383730b9a09f42da4683846e30641608b7d04fa37e2339ca3f14361274530467186ee19d2334c4b7146215aa1bdc23704b103f60c582e306f603f232bc07f0e89195605280b7088519465b6895e8c9730f4521463999de37846c2447d88fa23d230fc343102d16662fe8e390bfd15ae01c80c700d50c060728442834f31b45f68c6518b6069c60442f586020bd22b3c2371dfd159623a8cc90d4e0f722b1c479089a125c69445618186346a29fc4811ca514f62ba8daa8a2b2284240887684ab01ec12a4513805e007c08d41e980aa348a0f1c1e303d200ca135c26f04d62fe2288c0fb1ed5143e5048a3888df05f423743e7831e0f9a178c5c105e1142e23a8aec81fb09bc07e450982fe0492283c5c317ad140e2088ecc85e7039417944e3854a095a25bc1691e0112d620b8c368967103c74d44ab8a82151c216874088df030473f4433830a3542212c6490cda3d4c69e43ef80b6062c31b41a787de069c59443ef837602bc13883d115a607741138c2e834f0f2462881a707f2318a0d3c1bb015e19cc27b84330cda1a0c35b866b04e2106402f839307a20fbc5698c2f01a21f1459c84250e5e069c5e9443380e601e45948c6307ea31941e483f918a1109609f813316ca2e5402280eb0c090fbe1e8822715a50f9e1398d5a81f303e456e83d3079e0f2c56d40f981f20f9c1ec83d515c90f9e63c83db15b103e607c8c7a87433b2c62c439d8b5616cc0e6433186f22a6206ac0d50ea106a624e8eb081ab03544b981a912ee0cc44ba8959128212742e18cf2866325040d4897712b2127406a839d12e506a60d489750f2e1e641938e88842f0c3410b41a981aa25cc4ac894108f610dc734894c81ff0cc45bd8d3281ab20e421280ff071225044ac87970f3206a424a849d12ee1a5430081910fda03541f341a99072109407f8389034a25041d0895909861b7439281a907dd10964a083a1107225641a3835f12ee1274676873d0dc21ccc2618975034a0c9c76143ef864e25d21f3c21f1c1d0efe73c8b2c874311e44ac439d92b210dc1ce873d1c5225ac28c89631d1a24c21cec95908f232a21abc357151d0e0e2ea8abd05820dac5ac43819c4e17721bec5cf19b50d5e5b584e286ab132427c40f981f231fa183c29d17050c061808a690ab629ba180c54f0aaa299a17aca6d14e6153453842f3884616620eec1bb0492030c02081dc85e3133c2ad84fa85df132459f828d0f690bb62a3854105cb0a042c3428f9916163a141c555013909e603b8d4484ef014c1d942758456096e1418204849f066c1b9424586360b542d785e682eb1b2c36d8175098508fe0e98bc484670d7c10bc21719c1088e0da82a90715087622385bd19e1085e1c383851c7217f2109c345067e238a002c415000908461cf83be841b174c2ff42078826387a0fec0791cc907ee18f835c81e703cc0c88166839b0e7c1e1417b93760cec4af416b89321b620b1cd63127505862a383f904b5053e5048a508087010c060816b1c3605820a4c23704b504f62b485fc8273159c18941358ada15aa093c1e71d5104860ce8e8481ff0a941c240f995ba0f5c57340e79796083c1c2409d89920e0a04dc54d0b1d019e0d184b480c308dc2a340138322382c75f400f8b6616ac180400d819a03e2005c1730c9d002607582e30ce100161c88e1c8007054c2c384290a8d00060908afd0002098c1128afa8003018400080031ec2388a001c0011e66002403080e700062c140028f3e8007019c5778f33082a104c00140098016000404d806715de018405e80a71e6629d40a780e505ca2c1c586840d00122c2c57b8afd1ebe3dfa005c0010136019c5778061017a3ccc53a82dd0016342c57b400b800a2c0c0048d73160d00260028b03081a103c5858b0d0a22369a002c06715de0184799840b0832105c5838e2300072c340078b0a80030014000800315ee3d0c03080bd1e663dbc53a400380023d0c001800580c2019c577817f15e6388c0c68b0b1e6629d41eb8b011e9e367c581400380122bec0338aef00c202f40548f3314ea01643198d07000619b400281fb07763dda004c0011e86019c577806101c22bcc0bf80e5160e02f40548f3314ea0164683803d16020f447bc400180ce2bbc03080bd1e6629d457f818b00263dcc03080bd1e6629d40338aef15fe062c0098f3314ea1a8c0338aef15fe062c7998a7500b2018405e8d0715fe019c57780010016002457a800d0c2e344c07e8f3b15ed003603080bd1e6601ac53a400980f22c1457f806100122bcc7ab8f3e8013) (q (ReplayFast.packedGroup 6 0xda447c431180ea15b20fec2f90a21077613181dc81cf0c44073400980ba00220c3c05f03f903be0778dc482bf061c0af44a78312129a3f6c0cd1e611f8e6a087ec8e0b171c38245518b42258c2a844418882120423d88688aa31544376c5d91b4515462d0831705763ba465b8ebf19ea15440e981050bb61c8c35d87e3192e1bb23f1c86f140a3c8c1a288f68ddb1aec44086ed068a39e447946ed91fa0d1445245a18b42085c4d445a1842e0c7415d8cb71d7e1f8c0e981051042217472a8c970dda16842de85b90b7e1b0443384550706261246cc841068a2362109c21310b5237e470834510ad0b6626582d8910321cc791888085b3111c77982d890c3237c1a2885490432084473834510c1208619e833f10411d567938c1286df110c202436d86de0db43aa467d863a1e7433e48db86be236a437c8f1068a21ba38cce531c023644247467d8cfa00b438c40f182b203c47b54117863a045c75f4a7183da390a106c35f041920b666388828d1f1a3c1a2882d090220ca536c343110528164378f2310f926c64ad8481126526be2a78a5690bf2da41a1885e81e3056c078815892e725cc4d84959927a0cec4d7464b940a192a4a6c1a1033e17fa334c4890cd11e5e4a6895882cb00bc00d87ed0f2e08d40b280ba94d30d0c4b84a6792ae23ae1a1889890cf219c19f8a6690cf219c1a288ea94cf0cf4413424f857632dc533824f1989299e15d8cb71bca0cca528c343174123061a288c094730d0440848d38d0e233a0e8c5fd033a07420a3c143028e0e1a2b9c0a905590dc61b885731d1d1a4e0f78cb68d0f0d041a1881e8b4f169c46983451075169e1a0869285a3177c39186bb0d0e169c16845858b0a024a220c48310d910fe220843f017528c605480b7036d217642e881d867e0cf440e4a2f834a1d9a4ddc33b12e126ae1ac8bb88c97192c517414d829a04dc182436786ce0da405d48e58b721264667485d90ba0d144724977834602ea4bac9ab126525ce19d894292d7253442e4129858a04a24b1c359061a2e6a4accbb710b9253619f8343123525260d283470ecd225e44b834312a90e061c08c648bd7074c2f549418a9e1d02498c5770af202ea47cc2c1033a0cd2386c569027a36242d785ab0e1a0cd247ac5cd064a08ca471c35f0fb1236e71285fc919b174c119429f8512050214bc297053e02ea41cc0a7194120de2ff8d3b0bf9195e19288348bef0d7c6938ce085530d7c2fb8319002634c214dc2a90535074629d81670592074200bc0170cad08ce00b82328b33005c2cc44ab802e12aa41ac0171d1103fe00b80fe826b005c09a41ff802e07fa411c0171a3d200600b8e108043005c01042c3802e0b0a26cc01709b10a6e00b829a86c7005c1b147ef802e39ca3f6c0171b6119f600b867c8f8b005c3f647b5802e3b721adc01706b51e7600b88f88f33005c6994797802e359a3b5c0171cf91d8600b8e188eab005c715474f802e1daa3a5c0171b991d1600b8db286c3005c6da40bb802e02ea019c01700650d762b486fd046e16cc2d58dbd067204842fd421785760c741ae41758baa085a0b6c49702ea394c40086b902da3a8a0bac17102ea38c210bc01706c2085a3a0c6111e0a1642399c13f07151cbe11b8c3900c1045e08b87188e3b15d41894719802e3aaa386c1210a811c1e2ba8e828e0b133c54947038c221bec2c746d9892a3aca36bc7f9070d1b565528ad5097a2b421abc3ab09920d5a353c6bf09923942352cefb17291a8e2648d5e8d2b2e745e388cc8d27208c1a188d284670d7c6a082328aa316f42df88db068a2112111c323044510d62a884350b1d1a3e4658481118919466b586511291027e207809e8d1b1a3459380d116351a3606180c518591a0e207841b082a321a2b6c07300f22c4a153c0eb054d12d603a84b4870331b42c68c2e865b06540db42a783163c7a0f1c5bb1bad035e06b81e309b60cb454585690d05078e06b8813046e1bf477e85750701035e40982370e9e1d2c153806101ae3c9c164856d054205041f581e28adb204c11b82a70dfa15b4349800281af204c15386fd0ada035c11b837306660cdc16481668adb15e42b68381865a2a2a153c0d7102608dc2d984db06663c9c196837315160a1c14c854506f60fd42ce40d7902608dc3a7874b05822df41998367054e05040a480d7017614e426d832d151604d41c085448a73018421486fc854f204c11b82c106660d9c5be874b0a72018437e84291c560a9c3468002854f204c3a7874b054e1a3a29cc1d3102608dc1608333068e1fac26a84db106a20dc2e085390a8a152c69c85ee8a73136c1968a8b0a721a0e293883712460cb45458813046e1d3c3a585451dfe1bf441a85b31e4e08fc1c0c14107d20a9a196c837102608dc3a7874b0b160cb42d984d506663c9c41a868312460e042a585550a8a1fac1b68bc503a605040a480d707d202ea1c0c923102616ec1c08bc505123c92341c58b065a204c11b85b31e4e0ccc41b874b0d06152c2aa85450fd636841b68e2b053e1a3e044837a8d07204c11b85b306660d1c26a88351e4e131c41b874f0d061644144814103a63c1c3e187eb0dca31dc37788290b9213e441b83bb105d1a0e1a38813046e1d2c38587090dce324c3e18e3d03a61fac0a0836d053e02ec6d0857b0a890cb6415881300c2) (ReplayFast.packedGroup 6 0x27c05a824f03be13742a5804d0b5a16dc1d183a505a6116435f86b90dd6324c43385ed09d2192a026cdff022e085c07882bb1d7e01346848405090e149c32a40f19bfe045c017821705760b5404f8119049e02d40ac40138026065407842d583da3902169c3f710c10afe05c8572814b02d405282ac82b3059c704401385760cd46ed801302b109162568244857b0bd4646429587d6151a13ac54d135d0916635814f9412053c2878497145907be1f58da4814301ec04080a1015a0dba0f3cb93188a0b8c60341b587ae0f4461a41b386fa0b520c4ccb31c6637da0a6c2d31561027e18b8cb704ea027a08cc08107d619f2079c7570489027e18b809f196d030e3da8546813f046404f8ec10366088c5388dff0cfa04d40ef409f83de29c418b81190436027c294838b036a06cc6ff867d1262077a04fc3170436082c0f381ef14e2046420e8521057a05341118385036637fc046867d005e3dac16d8cdb057e027c3898cb101e60df42a88189052a2a8c5738a7b158e2a6c57580c304c612d214ac3d118b5062661f8ae9174631fc5de8c8904c62c7c25a409f89ba02341ba8295061232cc6d38e330a920cbc188831900ba0c6c1ed83d5153e2b8456f8ac10312027a18dcad107b2313a18cc319156e0f64608431987b60f5455943098b5a13741d183ed06b50a563878e3307020a5216dc21b0cee0af216acc5b16fe2b4a169cc0307a2301a001c0030a850af618d838a84eb0c6436c8ebe82330c6408c827504420b6c09f8df084eb0c6408c8ec10556147c293848703660afc169830905aa0af413a42d382323b0407982d303ce331215fcce9057d154655c8c1507a2305a0a3cc49172e0b8c6054119862e32dc1ba82cb023207bc0a342bf857e055a0a3c551028d20161d58e3e8e1f316c63283c918a1046618c8cb703de04642a8c5d90aa214a208cc37502311c26267854d1ae10ae62018258829b339415c85d102991a4e56083c9158510762908ba514e21c2440285e7015a10742d685ab0cfa0ff41d1427584ea0e1233bc14319bd19062a7828e87430e8433b8ea515a116166348c610a5a307a1bec37d15a20f3c566437d87a62cea157c1bb03ba3c4a154cda71c662ed2122c64118a107c62e18bba82330c6408c82450552368c0f889e71426111c5d7851b148107c60f884871b4610dc632858518da153c28d8a03145a0abc53141f1949a22ec51589ff055e297c0f8834512090abe2238e62848b0c642438da305520aba08cc3190e1e336c1228ca506fa16bc0a982d70db204645278c6d15ae0f641e98c551d9e317a08cc3190e1e091466d85af05ae1b64652837d02a616dc08c8245194a10dc349847f08f2273c4eb854d13963342349c69307fa319208cc319048a336c2d782d70db2046418c88150446079c10d820b011a0a5240ac47f08f2274a14acc6d15a630bc6048b2904e2032414a8dba9023153469548058602363c1c547d5893a22f2389c0551a311c3e18c870999be32dc0a1870e8cef3ae41e48aca8b431c4c2c94147828e03522a9c27b0b050abe17a8676828f154c0a382af08fe11d450742af900a278a0a3c147116e085c2d04147828e0aba349cc510d262a8236cc13f1c9d1a4e1108ba50c832b4c1e68c5a855f0c6466d85af05ae0464122822303f6086c105822103ca02346178d4b18122b4c5948d1718e230820a3ce3519be0c6429081050286051c1c583470512086c16a8dc3055e19044cf8a2714ca29644fc85cb09920eac2238d048c83190450789e3148a0d5c51e4679875638fc5474641886e164c38587090d76324c32087b319da0aa44fe464193a239ec50c45a1868a240a2b2cb450db23a322a9c9c7057607ec410452f96822aaa28bc3bb0ac90ebe14285fc83e31f5473381f11c060b5408c83ae8163145c05882171021145e05888148883121c60440b1888202c44104441842e02c43a84435922e0b861a1885885b301fc03d8f2104b102c605882d9067e110216cc0b105c2059410b881d0b7e17743908723067a0cfc1fb82d9102d0cc66f1852f1baa09b433c42e1866236e40588435066216fc17044358a4602c428b833b086a24f423b892c886b16fc2ee87230dee132c5fe84351931145e058833b123e16fc2ee87230dee132c6128c97086b378c02485bf0bba1c8c35d8721067e202c3a4882f088e0ea479186410c150cc619d80b085c32a2c4378437066237ea0b2c31d0d2502c62d080b10aa616fc4d685db0e521bd4170851b02c90b862df89ad0bb61c8434482b105d626b42ed872b0dc21ca430883431502215c3a9843510c502c64d685530b7e176c39086c30e521bd4058891512260b8428b891c81630ac428b80b08aa716fc4d685db0e46154c452891b19ae244a058c80b10be0d0c5c680b0914b229460d45538d7625ac26588d90aa6246246cc2b106861c5c5c6880a914b1b9c1678e5490ab0d0c42a479d86723c9c70543af875e1e722a9c9130f66245221ac435086e33cc2c78593098a127c2a98d0c90df0cfc5c548119022236240ac86f156a241a04dc437013509060e182408cef054c63642e1888e16fc17043f7867e0cf440a42e1899e02c41dd84fd05c20fda120c2410ced204619f833d102121be19d856d867e20a2288c34310ad059648a891d0e0a248208bc2bb022d009e013816486d3))))) (q (q (q (ReplayFast.packedGroup 6 0x11d471d4331888e11d45d74309886e06a215bc2b701350bb623f85c10776127458742b79c2a1c12106c5d5041903c60ac80f084ab0b041b58dee804f0d9c0134247886e0a0a11fc1691aa504f62b48e4d027a17ec0d1843e841b0dac32f414980fe095208cc3eb0065032606880c915a101961a38f068093004c02480b100ca204c38e8119047e217a08cc2370292022c044829500f61e643f18f2706da046409cc3e90a89019602480b100ca04e43f585bf0bba1ca43088813166208dc14a81db192a16441a382891bde03fc19b41db9026152c2aa831310bd04e609c834300920cec4204139809215b44834065809202c4032835d009201940588139133a1774391872b0dc208343f58049133a17743908c93067602c417081db093239c41cf87bc841b1b2c35d8049076202c423b89191226245c25a882a83b70d0c42d41d5846e1d52032c8130093004c02488e300c904561a1884280cb019408a829909960b6c2df82b106860d041d78816822b0a64032811503aa230208ac06503aa20a2024c065009207ec08a8b37047a132c02482170b7e0d0c3ba87770a2a32642ee8bfd17ca076c0eb87230e520ea4224844b053a1bdc30383311d2e14c20eac5bf19ad019603281d5048e012459982b70686226c439884d116a12042df85e10e461ca435d861105da0d7c10685d3092a17f45ba854b034a1aac2c842b780922ccc1af856f056e1c8c35d834305db22b478c8880856f2f542f0424782e2012410b85bf0bba1c8c1a188771cf6228210bc34310a5075603280d5022a05c61af8388822b01243c2893712be17742408b4a80cb012403281fb11a20d041a18299103612042f087230d761b2c17684490a7e123478c83e10a7a207a032c065101e231446584810bc21c8c35d88c90a7e05c41f640658d1e012403280d503f6178439187290d761b2c30883450576169c14c874d10521d246fe85bf1062112429f848d07c214f446784c9178a1c5c0ea8247056e164c08a86af1e990196024806517ee0124169841c80cb0354169893712be12041df404980260c2410b8d490e52250402487230dce39540e9845900ca0d0c4994065861216e466b40498b72352439083090996085c39489410e461b9c72a81d308b2213c41d82b10c16075c3b68bfd00921bdc6f1823d0e561b8436586bb113a21d424083a908f6019422586071d2a0cc222cc2a51c1e14c42a584011bcd0c26009830901aa0d0c22c447b8b721204224848f0a7e2c4438c80a30c1603b408683910ca61334303445986123524391889b09d221ca10bc013042d0c2600984591a921c8c35d85d908f60d0c2548dc70a1e39e4184892a88f71aec2dc84fb0a1a11ec24c8cf310e9116610b82a51a921c8464987230d7616e428b834309f6143473884990a9611642f845179a921c8464987230d7617646e3850f07463b941d5892a8a1f39e4494450d88f621b227dc88910d613a62428e7886df39c41b78e7485db2fcc17644dd846e37bc29c835b85460d6a25ac4810a7e123c0b48e008953253c23d8932894308dc18985790ea911ee1d581ec88ef0dd406bc33f01ad0b0e26d82c288b30d1c77641e589c60794707441d86821072212c8c7068a20ba20ec343104d10161a188bc82fb0b8c0be429589ba0a52004c045001106a62e181a882fb09bc21240ff80fa03fa021c17d00850fde1768341068620620fdc1fb068220fa0fdc1fb104d084e10980b2871308dc33286b283cb0d7c11a83891dce1d2c2b881e51bcd0fb646588c71bb223221d7c47710190e8e7388ba911c90e7e1a3854b1dd9085e6a48723042e39e414c438384ce12a21c0c8031c010df6241861286df152c77c43658026202a18fc30d06b2377a18ec3d115a50c6e11681e286170d0446e4193832626b2184c43711c90bb6464834510610b6e1a18a3885a70d7c38642bb842620ca14cca5117b5085e2428c2904270d141a188ca83f70d0c46b4193867636e20b0c23702c102fe05f8dba82b7056c0ab8193025907b624180a283cb108c2108600824f04843fe41198afa15ec05d4117853209fc12c84010b3902362e985750a7a1c1c2fe842706ca12ba009c09f0426023400981270a420b6a046c217063e32dc0f282bb03f63afc184821700260c2c2e88527063e32dc0f682bb03f63afc6ff8117023213740ef871f05da0564211808d0809004e10b831f1d7e32dc15d81fb002637a41698de50f390b4e10b831f1d7e004c6528471196e38d42e6810503a60aec0fd8dff013e045c26e85b5088a2174169880508a906d656281b50d250c5e21b851686170c2c1c14217842e0c5a18cc9d5077627d212dc20504b60eba18bc213013e0b6a109c2170425087626484fa8427027c18e8ebf020a084c19e833f1036087440b42139d7e027c109810511be087623d821d05a5019637984a100c90c266398e0b016a08ec79342db85b60cf41844311984e1642184c865068a23a2009c31d00250bd605c820485b7209419f88e885ab28c46c7427b825a0542127c6ad0cb9059605c8b76809b01344f989f082b3029c054858681e309ec1564013813e085c6ff811700260aec1cf80f1016a093c0ef850d1c6501365008a9513f9004e6ff8117196e027c078804d0442004a078c02f05760562026cebf08e203c40828cb703a637fc08b8165042e) (q (ReplayFast.packedGroup 6 0x2c306809903062ffc1498c0b0e8a043a042cab1017a2d2460380c5007e3492039cc0700e6302404283cf1966300a042c0731812021c60380c5017a2d2401f8c05010a189c316863f0d6e04441ed8ab1079e11fc6018cab044e023c5fd810f8b1a3032039cc07018a02f45a4803f00e63494558407388e2021c1d28c07017a2d240a58bc302762e2415e8c03081601cc602810f02fe018a087c081180e031425e8c0b084e04845d5805b017a2d2401f8037010a1c9c0af825f12ee2ffa039c40b00b6031401f80730726021419086270c4618fc32486070d2e043c77582b307ca119423484d11cbd0af6043814b178604ec5c4817f180e02f45a48d9f181612f40314087980e02f45a4803f18020f5c3c08ab10c4e18fc1ea8c09010e088408782cf17c1021e05e8b4901d6021a0d7c0bd169203ac0b9803f1dd6191c65c863d09ba043a021c3e107e20fd40d78c011632189c314862500e60304324866100862eac7ae82bc808702f45a48471086203b4237804316e610cc04342bd857a06747a342bd9806017c05e8b49006e302c1f98183048618c475d825f17120664411424b817a15ac5a441af817a2d241fa8747163106ae06681aa808302f45a4800b06ee2c640d783f90082196a121c45d08ce021c604423587aa30220e4c3cb1811053e1eb8ab081eb30341338bfa81a7162c2cd859517f630341338d2c817b03d40a281c901a6300405e8e6d029e301c28e8ba48393121c07a414f81ea034c6008037017a39b464f8c0681eb30246d18c090a4e034c60083cb180603d407bc3d9156103d60698c011b2e0f5460340d3874a03d4601814f1812368c65280d3181611741e983cf156204fc5e185210a4a149c25d8a0b01ee28341418a1481a7053c6048da301ea300c01b80d30a4e328a0a7c3fd028a053407ac0531a32053c76784d301ea173c6d18440829f004c79440dd88be367460540d3879e301a05ec3d7028a2ac2041cbff06562fe2020cc0500f21fb201bc037180e02a40208c0907aa0f3c6008d99180501060208101008202a460680831b323002041c14f181600dc603840f017a0f5c55880dd01a6036c5fd8b191786163404184bd1a9d053e01b8c07081e010405e8d9f1966300460283d700f22ac40a580dd01a604ec5e18bfb16322e24041826700b605fc6974041806e301c05e814d1806037406980db00be102c1e48bfb16322f0c6008073010618940208c0d04ce18c4071c17f010d010606e8bfb00be00dc603840b01b62f0c0698b1900e6020c31187ed17fe01042ae8c0a810f04ec5c4404181ba2fec0698b19006e301c06d8bc3010618b435b840b017a12f40c1843d0b160102041c60f04422f82020c037180e102c02f80e3180a012c0698b1900e6036c5e180dd17f602f41108be1008209240418623010d020e05e87ed0c5e2ffc1308bf90afe0cac27f808281c7012c0698b1900e6036c5e180dd17f600dc603840b00be02f405480a7072608845f080410c1e092431187310d2e1fb413083e517fe2fe429587e70b060cac2fa80838a3636a201bc0d901be2c645588dbb029e303406f80e31786036458c80e517f602f430c862501062d245588037020239b4029860f010e2f8411e824309da07245fc422987b20f4c600808f180506ce6008d9f1805020e30c86250496020a0a7c14f1976302a0a7c0e517f6099c06f8ab101b22c6401b807301c62f0c05e841b03063572094c32f17f1040e1e98c0881f3148c28d8525036616ac26a80f902060c1c11a88db0251052623a8ec48253053c6d18487095a0af2081c0f90a4a004c49140f98a4a121c28d81b309ae0f0c27580f9044e089407940f983d609740f581490a3606cc26a84d7078613ac2d585b30b62022c26c8103080203e2081c229042a04a40588ddf09960c1c197813f0266040a0d9c1eb09de06cc201825c836707ac277851b07fa3b3c11282270a4a121c0d942a38026150c4b740ff9bde08dc776872f0cca0a542d78337054610a41b184b101fd0c466f5873b0c222a2474883110c81150e1a188b0850b054c14281cb000514fe2e485c1134914f6428810b131514c61a188928a0f127475785068a2f0cec00980d489bb18a41a08082894f16ec3518bac894303b424484a6861f0c341ac8385169a0d645ab820f061d0e7e00981f3873e30ca0f7c4d503e608dc37e806103de1f8c3cc8d551bf2137479384a104fa0b0a28ac3471e15058626a81610155143e0588c8103c5075612a81d48a1b08dc5c0428b81d60a2a20cc4f708323a7227dc05f00f2104431944e984c61f72266cacf15aa122454e41c98392004c0fa44cb86461962260c54d0e81075626a8567046e07cc14a87e30f320a1c6fc8f2703aa09f46db44b58686227a1b7c7230e421b2c649836e895306540cb87f4893332ec651448f80b2017c566448d8836106462e447b85e61fba23bcda71c6617ea22ccaa5017e2c52225c4230b0d0b161628cd2883b00b400d81f487e7300c20b8c0a84f301740e1826904f10fb624c8a2e87d710dc750428d893a0a321f4c4971d410efe11084ee851b170c5f8828d17750ec624e84c10dfe2cfa1d4c8ab075225a21d7c55514b90ea608589ee873f0fcc5d343898e1618820ecc1d90769039e160835901cd0af60a982bc85db0eac176436d8b8e3a043d58bba86cf) (ReplayFast.packedGroup 6 0x1a6400bc60d0c8a002e7818c0b01a63652003c0051786001c09b800b1562040c601400b800a2f0c0998007980600145e18b89000e002c230814b1811002e0038b8900863014601800b0c8e1ab42818017181612245d58005178606440c680bd169203ac0218c05082201e40a58c0907960f3c6008c07044e0ffc04c8bfb0ac22c6200bcc03008630141c98411171200841de800b0c8e1ab41f284cf0a56140c326869109e200145e18037032e009400b8bf9005200fc5ff80411756303c0b3404186ea152c0218c0509160d442e482df1add00fe21785f90b1100966018043180a0e4c2088b8900420ef400586470d5a0f94267852b0a0619343488007017a2d24075805f00f23034735855f09ea15342ad822117c2011430281b9037e00945d58185091600a438b868b000a2f0c01b803f068e1dac13f835905ce108411d835f1bce268a01fc37506a62ffa014c0051786065c01b81b6804b00145e18197006e0cbc5ff818b036e0dd41a9400b808630146018b890726104400380bd169203ac02f8079009e10cc76b8c0b17562ffc1108be1008a002c1f286af0c0e06f4094400b806e01f43a280430015008605e8b4901d6010c6028393082200dc34e86a10d5a32e41f2804f08663b5c6058bab17fe01f43a2800b865e39aa003ce6d07fa0532002c00700162c640028403180100160038005180e12f40678043180a104c0c1807907ae2ac41ea83c91812300c09d822717122fec02d83830041001e0038041000a060c0218c05017a2d240128401163203043a380630c4e188c24b864900523bac02c803f171100960218c05004a300405e8b49000a104c06283910e8e3a7c1f14007808630140128c01000a02f45a48c0900e62eac5ab800680e703b40b484891ad21d0c25b4041804a30040028043180a02f45a4803704be01040398ab100fe300c20f8c9b078a00ac05d80831812001c290845103322eac24489c913b9020e0398ab1008200dc03f8c031936097c20f802b0176020c5d5819b17fe0994139809317f5020e0398ab1000a04ec5c48091008630140128c01072202f45a4816901de1ac4103407f84860012039c069004a39b420f83c50a021414606821104e609b40414041804a01045c480731cda097c01b841f19360f140158dbf17fe14041398c0c80e701045c4807317f601fc5fc826d01270bcc606407f80822e240398bfb04be0094600807f05e630341398bff033e1c4460183cb02763022039c03704ca09841338bff17f2303403f8d928083025c12f8043180a00946008391017a2d2402380050826060c03c80eb1dd6182432386ad00e62ac40d78b1901c62fec020809281c706e40218c0504322f840de8bf904a208ec29583e4812700dc1338093181901ce65c861d049501062cd859501e900960128b89000a01040d781208083119c0394025808630140028413030601e405e8b49004a2ac401c80c700822eac0cc8d5d013301f401b825f0176108c606827304da04a45ff4041956202f45a48043180a19a40024025804a010c6028005082602f45a4813b181212ec04c804109422eaa020c07d00e6001409d8c09097600940218c050826060c03c803700be08841138be117f603340208d0f17fe099c6c98c0c81331174039403f82762ac2012c0bd169205cc090400580863014002841118061054010c1011819001e05e81a502a900160038c0d004a30241148ab1004200145ff8181181606940218c0500f202f401b803f180205540d08d9f002e300c5fc826b00be18dc3068221044e2f842c08bfa807f001c606802518120f2c0808c028043302c01281a5017a033c06080cd180e2c645fd807b004206840aa400781322c6405e8b4902e6001c01f8c008133001c6008025181602641ff8c06800f009460480bd16921144071800706422c640128c0907aa100460340e38086301403c8025181200145ff818104e602f45a483d5180e100458c80c11e2218c2002c0251812043c60080f7017a2d240128c09021e30042288c0b006e0014606837f0e8a2c6403e832101da2eaa002c0bd1692043c60080471816068c01b80e308421d845fc81a504da00141b0807d00f62eac0b78b190e7e1c9a002c043180a2fe42968c0117f608845f082310cf61ad4002412187fe2c62087c0bd1692038c1ff8b1902e600fa071cc0b180e009404ccc0907aa0f3c0d940259816010c6028079017a2d2404c8c0300be10441c9810f180e002c0a680cf07922c640718c01044e088409d8bfb17c22e2402280eb02422ffc1bf8c0d04ce163434280251a22172c1dd8465056a07042d28e568243033c0218c0500f2010421b81118e361fb433f410f9816010c60280991806104402f8079017a2d2401b842108860ff473680e30b3616545fd8c0d019a099c31886250e8e03162008b18801702f45a48173001502666d380878a42121a042c51d090d010e65983fb163202645e180bd169205cc0058087010a010c7364099810e02140a58cb31cd9021e04280bd16920fe458c8cb307e2002c0b98bc302960532042c08507f62c62042ccb3010e30041f88084810f07246014085817a2d240bb800a80e73704601403f87fa002e0428221010a2f8405e8b4900e603b45d5807d01d62e2460380c5007e00dc1138bfb027604cc1248d4d18122f0c31584bf0fae))) (q (ReplayFast.packedGroup 6 0x329453080430a420f0c71981df147e0a3452c410589920eac1b340dd8a4e041407780430bce16ac2908ca519ca268c4c689890a4a266406e847507560db463d899f1a6e38cc2a041058a4e041407780430bce148465285251d9e286c1dd810f0ce632c4641410f943611e451f410581de33940828527061603bc0828ce50a4e263465289a3008613241d285e70b6e16ac290810f03a6037427386e50dde07c41aa8f1b133d043e2018a8c820b0e941588043099203bc2f385b7194a0d0c6828ec70dca324c3448105068e0ba408785271179043e1a380ef0bce16dc2f884630a4e220a082c0ef0596149c6ef85a681df0414021855501de0e942f385b70a4a04541138221070a0d1c2f787370dce3b1c201825d173904160828ca5021e285423a8014821f04142c582cb0086329423c847f021d0416082811581de0b2c672852519f23ca40ad410580e63c5c09f8b6481df03bc16580730a4203cc1e18ba50a262cba018c3c3078a00c417a40ef80e6089c08a810501dd04560398101071604fc5af8b6507962d82082c0430aaa1494652834310ee22ac1ab888681df1ccc5b340438a4a03bc2908ca50a4e0d040218a2514ae29244808a6b08f2196421b81a5098a1b6c73d89f6808714842f385b701de149c1a088eb020a010c47d8a171bbe0d1c08a4105944623fc24e84790cb225246ef40438a4203bc47585e70b6e16ac2908375020a377c1a38043086e0a3c2a581150dfa288208ac4790611041607785210d0d03be0098521125e148407780f5802624fa077c01300e6148465289710da201f2039c0ef0bce16bc08282d70a4201cc49780f50a4a2584198867901aa17ac467407381de14840398ca50a4203bc08a88b3021627da039c0731131045607a8ca5093a04542398dac822b14840778b8681eb03bc29080f5139d044e1a1887e81eb179c2d7810505ae1484077893f021621fa077c52701de03d42f385af020a0b5c652810f924e275c29289d3139a01fc1a38ddf03b223b2077c0f5020a149c07785e70b5e0b5c65289371266040e069808281df149429380f501de329415880f7802a03dc4f784c90ac6277a07bc0d313d613242b189da81eb03d407b810b02063294443410381ea179c2d7810505ae32942928357075103de07a85e70b5e041416b8ca5128e14941ab896881eb179c2d7810505ae03d4081807d0a4e14944a180f71279040e07a810b0a4e149443d887d110603de1d5824681eb03d407b810b0a4e149444e82ed114d03de2f385af020a0b5c03e849d08e6111c07785e7020a16dc07b8cbd08da0d1c36286dd0dad03de08e815502ae06943b382e3042a302207ac4470bce16bc08282d70aaa03d403e8473093a38a475e873d023a1b843fc815481eb3294085837501a602ca077cce501de149c07a80f70206042c422884f01a62122081c0f519ca045207bc0f50a4233944c3810b109503d667285e70b5e041416b890919ca14842f385af05ae243c48583570a4a2432077cca50bce16bc08282d719ca085c48840ed8e9e1662071c4250682187a06ec99b07762632069c47901750316009892e818708fc72e407f80fe2a0a05ec1ef02e2075205dc437076102660c081aa812f0e641d94093805225e2047ccf90185023601d8d5c810f0a1c08b40858892396c22b408380fa257453f806112b6148c4aa89ab009101f6030852712b5018603089570a420212030c07d12aa01844ae80830091018653f82bb00c21cec3c883251e160d1c541883512bd01f603e852512b901f6030872917590186030895d0106012403e8954810b257404180490a362552041c08301aa29fc40482ba80c31844042808712ae020c06a84db05760c4c030854b07f61644144837a810f162c4af808301aa29fc15d879109e2155407f81ef068e255478381d3053e1642042c0850106035400a86eb075629fc763808d12ad020e53f82bb01062554043895d0a360c1c18d8956810f020c042c52512a9020e49d8331002901fe26485550e6e1ce439d86e70dd208e203ec0f9057501ce085801480c73b1c373870b0dca324c2aa8a8305062cfc3d68f08809f0c3c0244047858235d2021c54f062101061a180b2807f004c485403783d60582014c95b129e24cc4d8883b02da250a012c44906dd00862a7843a803f00c400f81f4802f3bd456b4015802629f4495400b86ea27844f487bb0f7e27942aa801511de002c4f38c9516b6352465784a7031e1ca41318702802b004c730400b93c215541ba85c11e160c9414e8347076a074c188814113c5001e2dd853e800b005c6038007002a0f140058c01000a2ac401b83d918120214221401780163004002814e802b002c60080051562001c20f83d7180d002e1fe8c07000e00145588ecf07b6021c6044005802a30240038017072a00145e1803702662e2406e80bd169203ac0218c050016301c2048079011e08841138c0d17c22fec13380d10b1a346c333818d03162fe46058bff08561daa00bcc010016301c11a8015800a052c5e1400b800a2f0c0a580071b8200145e1800b02662e22005cc09180208845f080c5017a2d24075805b008630141c88047000a2f0c03c8017002a181430686470015005e0218c05072202f45a48451008e00841d680eb000a2f0c0eb81130c76005c3214021817a2d240028bc30d36) (q (ReplayFast.packedGroup 6 0x174c151812702e6061424381890a4628ac51b8a4d077616ac24b810f07c201dc641418582e6173406185d3054617540c28a4d134228ac52f8197146d06160cc85cd1186030c2e982a3024e17542db85ab0ad23bf4243854103960f8469b81850776067c60a8c85132a06745204185931e061450e419f8776043c66e8c15146626440cec4f307560ac472f4199818617342e982a30baa00544ea898b13ba27b40cbc2b1033105ce2e680c30ba60a8c09385d502e600544ea898b13ba0ac40cb89ed033313242b14197802a27544ee84970b16121c18c8189086e320c24c8c7e82e71734061817314f1061615884c917821e5435c82cf08a905ce2e681270ba60a8c06181730a6205e624b83ea82e7173425a80c38b9a049c0098083126a05e40498185073e17342e982a3002625144b387a102e61afc06187b282e71bac26087c301aa074c0b940c3802620f436786df018625420c8c6a7198d061600985cd02f2024c49a89450106174c15185ab030a07ac27783a5062d06162e6839e82f3004c2e681f30b9a004c49a89450a46259c0bc833101a905e62d585690df905ce2d585af028208dc7938539052d049e2e68da281bb037407c835f024e20dc75b412781ba05e478e85230b5e330c0938df70af605ca0bcc1790a4603720bcc6ed0ba616dc00985db0e521bd42d388d301c61c14468417799ee17fa06ec1770ba605e411280dd0bed05e646681778bb214a40bb830d043e012400981e50d2905de2ec852905563bba0b9c32302e63b9c698417386460a6c7774147831a051a089c72119261c8c37b885f0fd633343a840f5822603d2090c437002904460098855122502660c082650132198409040578252015a038c071022105c60388f2c82d301c420c408d80e202320b0c07107dd057e03887ec801b01c4006400980e200220adc0711ab9055e0388d10829f01c437d414d80e212ca0a4c0710f61051e0388d1a825301c4302412180e218d208ec0710c5d04660388632822f01c431b410580e21cb2081c07119f9019e0b2806681cf17a429380e681ef066c0ce87f481df138416c40e781ce0cec0738013067e20c2073c0ef01ce26ca077c0ef01ce0b82077c0790b9a004c49485650105039e47a807881bb3b9c75640bd867610d203cc01312a60d0c44a40778be6150203ac8bb116e153c45f406380c601c6038833d01ba01d439185dd0b7a1dec03c807704aa037403a87230bba16f46a487da80f302f4038801300f102f603a872316de037203cc33b0f0501d607386cb00ea01e46e98013017a0d0c3ae40e780e20cec082407780ee037407780e71bc503be28b807080ef01c41ba807700261d4203bc0dd00ee039e37c8725022901de06e80e701de05e403b859f0bba1c8c365851b00ea01e43ff87e10ec61f4a03bc07900ee14d2077c07900ee03da073c0dd00e20dd4058836b01ce05e408b87230dee03ba07bc4cf0a6903be06e807106ea02c40098e8f0a961d4403c80770231039e08b872300e2004c07780e701ba01c41ba80b1058237b422286cb002601d403c80f7092a124c08140f781ba01c41ba8b850161039e06e807106ea0dac058407181ba01c42ee80dd0b7a16fc3d180dd0b7605e44b180e680e3039c038811d02421c8c36580dd00ea01e44d5804901ee1f82090c0dd009e1fea08ec0130a461e6c1a1876e8233133c29b40bd80ea01e408e407181ce046406e804900e21d9400983430f2501c609087230252162c0388013028e02f406a414782421c8c094869f0b1601c405e41298dee01e403b85330a6a36146ee85a302f2152c30a86cb00ea01e424887e48243048439186cb00ea01e43be8dd30ef104861a08013068a1d3208ec7891ba61e3a08cc30f01cd045e06e81158dda1782087c497192211342e383bb08f22f6206ec10f01ba004c5bc410f868603745a8410580261e22073c7530686039a081c33b0f1d03de6e987c081df0cec3c940e780261e1a06ec0dd01ce004c3cf83430ee1039e0098071064e03bc41a800b0f721f3419387e5095a1274285873d19da0d1c0738385070e1e9409b820f028d03be07b80ef06861d62077c071064e002c07788350d961b6c238807502061f241c08be28207125c226800b01de1b3436286bd08e20d0c0818ceb02f1040e28c8bf50ec903de07786cd0d8a1af43c68789089a125c5fa81490f2614640bc40ef80ea01e46e98c910f6d03763f987df00e2195c3fb80e70f521f442e2800b08e201d403c844d094a1d8c36686bd0d8a11ac00a83bb151e05e428c87e8818b0cec062409b899e1c5404d40d3924601243cb40a781020462042cc2b18860ddc5e7407d8682020a039c0a71ab1002e192800a808713b4716400b8a4e004c039800b00fa01840058ca519ca244402180d3121501f600580730086179c2d7852119ca021406e80ef068e0ccc19a81cb1bb601f450886a481df01fc292893c81bb021403980430016040a042c043001632944a383bb00e6148403e843708f219442568c83174a3222039c013010a002c0398ca512f601f43688932810b002c00989428017149c07785e700e6010c06e800b13a6149450d83ab09920ac42db8085140d002e29380ef0a42329429280f7021e11d423c800a81ef149c29280dd0562010c65280f700860eec06e82b1020a316c07785270a4a) (ReplayFast.packedGroup 6 0xf2c26240d5854a0dd42c5823d045a070c13484e304b208bc11084031a6a06d43408290810f1f6426581951cb2021c21f40ab864639640ba8da3090e02aa061c34b0351000e00180e280eb000c03a40bd80060a8a055c0030489028e00181f2813f000c491409b80061dca04cc00312890246001889e8113000c45d4061800624d202bc003117d0126001883c808f000c44240298006004c5a380d4804b17541b58b8506d215bc16083350a4614ec16281668043049c0ae401b858216d2001c01b01f2000c009804880371764014847d004a011c16e801b00422e7a014c34100350096241804705ba006c15885bf0186004c1a0833b0bbe1c8434482eb004a07ec46880bd01ba169a012c0470b7e177c00d82dd0052030c012802117b9009626a8013006e009458e802186460082023c061008e04543908c930e461bdc061801310260b044b180e6808f00a403f81150e461aec02b80ab074a011a02bc07f022a1c8c35d848300ae0e94051803680af006c03f80890b7200a40e9848305a20434084811509aa1c842ec83bf1996087c105800500ae121c628405780ba113c1d381c50252015c30c809104c601ac55f40898186004c0fd407f80260a62030c2db003500a600d80031739006e0098003003600a434a40498092027a014c01b000600a418f80608053004c0018796803703e4009802901aa135414c801b0106120404d8ce2805300a400d80dd0026204c1ba85a700fe146c467407f9a921ca43088df31c5e034437a82f10482078a014c0130051006e061801303f6030c001819700fe004c00d404f819a0262024c30f0f2d011e0f6803680530c3c4094027905a21d2001c049022a1c8c00180270dda26ac014402780060b2c08a8723004e064c014ce7911a9009e02484e10bb2258c294401b863e1faa001c049022a004c001804f006e030c16087eb0226175c1018047068e2aec53f40038092000c07982a10026013c00d8029046e308c5be837b170202240138135027100a61b885d50279006e07780f2800701247718013009e012401481150e52184439186e701e608dc1608c2316fa0ce412a82950a1a09f400d82c30006131c27281d304ae0a242c881db0fd503ce02780131025038e0098967068622a2058c0130a222452010c021044202c404f802109da03cc5698e37083e037422180d916520d0405f40b18bb2121a04dc083004a00da03fc1eb0043027c00980dd0042030c05583a51e3a07bc14c837d01c5008604f851b0136037401081150e521844026801300fe04842c7407f8bb22d3c0494021813e0374009809b0a36267424185db0e461bdc05885d90042024c2d38343060e22d445788bd045a372a010c09b0a36267424185db0e5218440588375004208f4183822d020603541a188b90ed201fc44d4103890618e4081854f14d22042081c58f086e299a010c3750041039e0fd88d1199a234a06ec523013d00860fd88d1042610dc010409f80920186030809f031225fa04fc0131d4e0624030c09f00921a5404f80610dda039c06e8049166a16e414e8323070a0e2c01b834707d9039e024889680c3012404f890d0b7e039c4b280dd12d20184129803681cf027c06e804912d235243908c9301060aac6dc80dd12d20e8c01b40bd9a921c8464987290c2216e46f58e2f1be638141a7834d029d01fe2dc8d490e42324c2ab872b0dc2121421b8ca719e637ec262855909460334081407980ee08ca01bc013006e0d0c1fb807901f2252a03cc037068601e44a8807f01ce253c49480830ca23a3203fc037068601e4293895080f313840cc403787ee20c405e80371126149444580790a42223203cc0e700f2149c7858891068e01fa01bc19d07ee0124445819f006e223a0cfc3f7033a01244458523112220c405e80dd00f2211c2df833b0eb608f4717854f150a32542ee818f069a1ca4308814f1be50676418830f017906660cc88311116013c05e419986860cfc4a5804f122d065e009896883130b7402480130f2d037e06f8ca2812b037c04a4185847a02fa0b9c0e1036d049e093855b0a9a29820aeca5304ea2952093c3af14b1043e65984ab09b60e72061c0c3021e049c08a87230dce03740098e810ea1049e06e8364821f0374009879701ba148c0098b310186043c06e80130ea2143c42f40c38bb2037406180dd002600dc409410f8a360374009879701ba004c40581150e461bb473c40c38026034c12a881281370374058407780ee03741b285d500ee037402480130f2e004c2db812700ee177c39186bb01360e940518cc712720d0c43c409b8b5613bc2ea807701ba02c42e985cd0b56121c0c483bf043e03ca03bc5cd0186174c15181270baa01dc04d817302ba043c00a8a410662292a0aec8c313aa263c5e086b908aa042c442410f8b9a174c1518077013605cc06185d50b5e043c4c58991030a0b343d986b90d92354c0ae8cc3130506162e685d3054601dc04d8173021e17544c588c3018616dc2d486c10a7a1eca0b9c4c9099e296a087c0c30562026c2e688c30ba60a8c70986c10ac627745478a32813701dc2e680c30ba60a8c09385d50b6e026c291810e8137230c04d8a13132a292c1dd82b10e11026e4618173131e28a4158809a82e710dc15b89fb07d228d2087ca6f149a26845158a37099e0ac42b140778b9a)))) (q (q (ReplayFast.packedGroup 6 0xcc5e880e1095206da019cad118c231641c98411018e01ac30b8d130d2e02bc28183e518d214ac2a980b7085e027a014c00317d6006c0dd81f7010232cc01485cd0a4a36840198ad104560e8407683f9072e2f44593827700462d8a019c0030a42012c6598c59010204ec0a2814b00de089c5c98b6317a230b4075817f019a098c0b48c690afe307c3d38c450e8a319c20b8467028d00a60258cb318b22fac00d81bb03ee015c0148c2d045604ec0a58b9317a205fc066816918d2054c6aa857f0a5631143388c1e8053002c6598c59044e2b441d083f9164e02fc6dd823d0c2e03c468980af18d1006e002821500062fac0258ad100b2178c10785210a4a30b40648ed90c2e186434b8625009a31641d08cf9003a183c593807b00a20fe4019809718c20e341cd841107ca006c014828503961612026ce33196600c40e68c6918c2080407482f704ce373c5c9818b1889012e00185210006012c6528527009a01c46348ecf189e1494027802080e310b42c3404f83be0f0a026c0b90789008601083ab0099012e0018c6518b20f4c1e58ad1189e089c616807f0a4a085411083f9000a2fac630804b009e13a40598c45050e09fc6348c1f0b0a13dc380404f8006316463283d315a2149410a822117d60f2c62783f918c2012c05a8393000a06ec67c8227185a0b740278bd1025a03340028b9303ce05fc143816918d1013e00281bb00be04cc09f8b9303ce2d8c0758287008a04a4634866b015d012e001800b18ca0f4c5688ca500960b7402781330126079a027c0030016012c16e841118ca0f4c56883cb044e30b40028263194a2f44066804f1726079c2308e4906e6066c5d9404f8016033420881bb04c6017c09781c716c63114022815f014e0604038804f030e198c78a80af013a041c0f0404b8016000c63283d315a20f2c6278227185a00140258ca509d219bc65c80b3188a02f45e88f2f1726071c2e880e3858236a205ec133027e2e4c5b18461024502ce1c98263014e03345e88133027e2e4c0048b62814f340c336841109f605840c08b9302662f4203fc00318ca0f4c5688ca50a4e089c3468b27185a017c1108beb017a0854002826303760abc0ee87dd015e0ee463481530a5601fc1408287183e311413c83490ce901fe00582dd000a098c2c38e0702ca319c62281e7031e04cc39a837717a1008e063802280f3000c23885e5010e14bc1e68bcc8083004c005817a806f000c15483bb010d009e4d3800b80060c94053800b002a0d0c079400b8006149402480a7006e29b4001803700fe009c0d28049014e002c23884470082127426186db0d76331c54883ab114d0106001830f00ae029c0058471016628fc4c98a4708aa3c3435c403780f2029c1ba803701f2038c020403781de000c03f805701ea15540728027034a002c238816b006d03e6001807f004e069402b800b08e203fc51d80f90a2a1dfa07fc00300fe002c23880bb01dd01fe001800b00f211c406b807f0206042407f83ab148604360bc8036821301e450a80e3143d03fe66380ff0d7d040e02b80791492038c52b40ff8d521bac7638c8f086e290a03fc04900f2101405340278006009c03f83ab0cb2149407ccb9d014d01fe32c807e804f19640098027053103ce001804900ae01e4005847110ea21dc43880bb10d1009e07780a70686000c292804900ae01e4005847101f222bc079802681f3000c292805700f2002c238843701c6228c45583b110f903ce35f86b90dd61aa436180f3088e171c1dd83dd08d610dc3ea40f39d8e21f2077c0a700f20dd402040e787560642059c079014e0dd400a810b016503962e085c301e9029e0018521000623d40248003014e002c23880130106035c49e896512c202ec4b440d78a4a000a053c0030a4e000c00983270106029c07180030026249c21b800b08e223d449b849d0352093406b40e3800610dc0058471075637f436d8388814f000c29080030026020c49983ab001611c44a1844708a61afc37a86a90dd625b42e383bb09922c3c1ee83df09f213f4273849b093e10e401d827102b5028e54383d116c1027e0b380a6813711ec0014093832a0dca045c01d0741022632a82d504f5015e29080028093149c001404784ca034427d4007816a339a001c00300260122001c09f01c60d0c0448057000e011c11b809b053a000c12c83130aee0d6c0454089813e0c8c03c40078026027c044800701450226009809306860222069c4af02ee12b2055c52f15520f3c55340a7815613341e88c5d1762122462b4099858213b402a85d11b51024618080e501720614156407581a62d7a023c09f000e01d402b8091008e10dc04c408b846e0ccc16382c90e5e022c05340e38026028a06ecc4f15a20f3462c40d7886e1682055c0ab18c103567378c5481a72a1c1e68b60817b2c9c616824917d502ae63384891765026623c850680cb004c4dd40618676035a024c03700c2020c04c8dc702da0122001c29d0282074c11b83070006162c05e806501fd0096012801310260b4c0128cd506be01dc0e88ce0813f004c04f402586ba148c00980250a4e001c0694087979e17945ef4029839e096a003c0f90006396415287d90996088c28f81a5032a02f405580870b3a152c0ff81350f8a00a40038ef10db61bc41aa821d01aa1b8c1d583c9002a) (q (ReplayFast.packedGroup 6 0x15c0138029014a00f4096830119f20e82016c057001600c401480d7005a04b405a865501160812016c0d7006200a40168cf9040a01cc1d0402f8026035c20e822a8053002c09d8008804f0f0c1e2802f016e04b2005c0d70026015c01480270092002c04e80f501d603b419d833d075600fc3c58062801700a4024802700ae0394009803710de00dc0048471093a002c05d83bb161e3bdc1d586c713321cf463a400b801211c40058a55132e10dc061400b801211c400983ab009e0cec0054037801211c4021803700be01fc1d5804e806f127405d83bb006e025a021c0a700da024a01bc3ab161d009e0248029002a015c004801308e2009c02680bb01d100a60098029008a00940218057006e006c32a80731e8e02e421180610b0500de01280130676058a014c04500ae03bc01483bb004a010c00484710026019401b806700e2054402980a1013601ba038c02501be025405c406780520eec022805701de00242388065006e010c033822700df0de461540678026054402983a080cb00240a5804500ae03bc01483bb159a03cc03b8025002603e406e80e101fe0e843a5801d164a096c05f822b047a1b4a022c043067600a40048471002625a449b80e7128d00a60218057008a009419d800908e2004c041896d12c2002c49783ab1bfa1b6c01484c4808b010c02b80648087027402b800908e2004c033806f0086020402282b1099202641d58e3a80df015c0098033004a0024238809900da024c086809680db002423880e680cf11c4038806f01ce0262027cdf5198d01360628098801302c4004402988fe0eac6fe83791ced00260638049001202f4014801b01e2110a025cc5f00423132004c04b00da0024009804f0b5e0cd46ed87f102a9012e00480290036012432a859680830104041801500960cec04f8093009a0eac1a080628097012c1a5899280bf01ec21b80a6800f001c70340298162002406b80570092031c00980d11d9e024402f83cf07b612fc5668227042a30ac002805d005202140338c5d030601f40788d7b18bd01f603e814c805300a404e405f8012015c0688ecf0122033c058843101ae01240638c5b00be102c0558227044208546178bed034e00140dd8cf901b635ec1728c4713b230840c0875e81b7031c05b842f01e204b46358c47172a119c07e40d18162002402b80c701a231445e983c918b60f146d3842d01e231ac58b84bd008103460588057018e0f541e78c4d078a03c4068400981c20022068c3cf189a10b42158c531dc212e402040ab879e0c72005c083086e25b2004c0491b1e015c00d8107026604fc1138221042a00246178b6501a20f145ca801b00ae012406381a718b635ec172840b188e1a941538c208013006c1e78057020e0854002813f0266012406380091af60b9400580ab183a2e443d38b608017015c1e24009879e0f5402b8107042a00141108227027e04cc03680db01ae002c0818d19078e2d7c6208b8f17ce0e340044103815609bc0558b9118be2d8461582e30316103c0814107820e2b4c1eb83d118a20f0462d410787aa0f6c1e78acb07822b32081c0d102e102ae62183cf188d02465e983cf179d000e05583db07a2000a029c05319f2046a005c00b065902260058088810f002c0484003810e000a055c0ab000503fe005817280c3002c03040f781ee000a033c00b00cd03e600582d481e712a400140a580160292078c00b02c903be154800281db002c4ac40eb801625ca074c00b12e903860058a3081bb002c41c40c7994a000a05ec00b1da902e65da800281671fd400140b1862a000a057ccd9000502b62f180028153174400140a7801626da04fc00b0f5d027600580b08133002c0884097801626fa049c00b13690206005892480ff002c4de407b8016270a038c00b130101be005897e809f179c001404d801625f2025c00b1371011600589c08087002c4e2403d80160afa01dc329000500ce005885e8053002c23c8083137226d4020897d136e0bbc2e285550562132422d8d708037000c00d8043006600a404c80dc8053000c01480430ba2012c09d8ec88067006c019822115a100ce0018045185a00cc014800504c6006c29081e9078a369c627840718ce00f40ad804b031a060c01d40438036088400180450086006c0098ad10a4214941e283a1003a1b4c11e80bf0361011610d801a8087002c00184070036004c6168045188a05942e685250a42088423b83a1003a3304021832b057101160198029000a098c02e804b008a047408c861702fa2e4c09d8131026e2b445b1856b17a10116025818b030200ee5c9813717a100ce02580c9019a052c5e840298416006e0018527000601342908525003604041e28ecf18d202b4054804e8037000c005801b03ee0114292852100962fac568803b045600a463081bb18b20e841c98cf900662f4409b814301c22e4c5b1832d00123112022c2270089013e05b8c4f021e0082022c003009604ec5c9814516c603ac5f5804502962f440bf802918c2006c0dd805d185a098c0668521030e31647198da7078631a4341838d02ad0136001802918c22fac00d81bb00961734290847718b2013409d81450296089c5c98b6317a230b40bf804501d603341318186809b000c00585cd0a4211dc292802917d6006c0dd81f715a208ac1d0803b19f2) (ReplayFast.packedGroup 5 0xcbc60e4013803601a4009803500720ecc28980a2802b006c20780cb07a2002c17f8c43041609cc0468be8801b002c03480a900660e82002c003001e01245d280730caa327422583fd01aa00342008004801b123402c80690012021c6dd86170c36191407c8079002a2e4462e8c2b031a003200ac00b05ba0f346298b8f08ce1422002cb23079a2c92001c00307fa000c0058049001201cc225812b193a2e9409b8131001e01a406b807900ea15ac30b86190d2e18943a38005002a012c6268b250a560fd47a08c56802b0f342008b22800b101c246844301b22caa001c009026e04c40078069001602a400d83d70196000c1d08b5f179a0f140e68da70ad6101c17d81fd18a6186c00281491881000e007800900360f4409b8131001601a406b80a91d9e000c0518023164a0144071400f895a002c0248009002e05640a98e330a5600a456a80d7004204c409b8a87003e0054221858705ca12c41d08201045600740078055011d005656a8aa503062b3420b8013084610a400d86d5159e033c04180150726042c1f2824f0359007e00481371c66002c0548d7b03fa108c1d08da900a2007a010ce3300162b3420b804902a614ac16e8a97031a119c09280f50c8e19241db86ad004235541f28ace8043002c0248ac905fe0804107844b0b0e2afc00d8429008e2b3a00bc00b015200240168017027608247644017805a2b5456b80d70416086c55f80210016001413180a915ae2b5420d800905ba04dc55280cd030604140198016805b002c00482dd005e089c5568ad515ae083c20d800500ba06ec13881f90cda00b409b8aa50306046406780c10f8e006a017c00b00120b740178ad7186231bc5f7813b028a2e645b3828b0c9a340c2748215000900be06b8009001602a416e802915aa08ac55f841b04ce008409b82fb05fa2a940e68ac9019a060c2478377022e1a441f34021801602a40248a97005e2b2c010852b006200ce16081cc8063002c565818d00b6106c16e83a1159a0e3c23381250c8e192435687cb07ca29dc1fa8ace805f063402d82670836002c16e8ecf159a119c09286490f96046453b83ff019100b600580a91d9100a6004813b001602a416082150609009e10a82fe803f006c001801f07a22b5436a8f0f14ed007e62e8b25097a3c3a005c049001202b40058057005204c46ed80d7003e009c32a80891d0e03ec2da8df909bd009e02b80130066002c06b800900ae009c014801b074233e409680b7016a04dc3e78f6b0166161c001802d000a004c6258807097a010200fc0d70062035c0058057004e00b40148013005e08ac096801f0caa2b8c1d040318016))) (q (ReplayFast.packedGroup 3 0x46001800b041e0832007c00b00060dac00580a905820c0a006c003000a33e407b8166800300040068ac900462c82006c00f0c060034556400f957e008c58d400d8c06193c53b400196ba2d0c0008b3d0c9e2d52003c005003200ac06b83b2800b000c005836b0012000c00580af020200141d0813b004d001600180b3004a1262001c05700160b74024800f01ae000c002801b07a2032c0068ecf1722005462f800702a63174009852b081a0634035815b0c2e097c32286970b0e047c214801107ca315a00ac00f01ae000c002800d1d9e12b400d840f00160f445c880cb05ba31740c68015002634040ad8bb104da) (q (ReplayFast.packedGroup 1 0x4c4006800b0152004411582fb05fa36a4028813702de00045df8b1508b209245e440038006002c054800f129a001467c801d000e200417c80d30165) (ReplayFast.packedGroup 0 0x1d80d7000600a40028009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22524 : (runProg 6 (evenMask 217) (s22524,get4 s22524 0) p22524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s22524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4695,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z948 84),(R Z5787 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z7589 u28 28),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5025 u78 78) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z6734,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z7824,Z2254,Z2254⟩,Z3546⟩,⟨⟨(R u65 Z431 65),Z5306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z6893,Z1389,Z1389⟩,(R u116 Z2645 116),Z3818⟩,⟨⟨(R u7 Z713 7),Z5438,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z7166,Z1640,Z1640⟩,Z2873,Z4246⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4933 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5807 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2012 71),(R Z7648 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R (R Z5041 u78 78) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),Z6772,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2409,Z3647⟩,⟨⟨(R Z515 u12 12),Z5349,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1436 76),(R Z6992 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u116 (R u84 Z2701 84) 116),Z3858⟩,⟨⟨(R u71 Z749 71),Z5506,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z7274,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2940 57),Z4308⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4953 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1078 30),(R Z5841 u112 112),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u102 Z2072 102),(R Z7733 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3417⟩,⟨⟨(R u7 Z336 7),Z5193,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6831,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2475 u46 46) u64 64),Z3713⟩,⟨⟨(R u76 Z584 76),(R Z5386 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7077,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2766 u118 118) u125 125),Z3915⟩,⟨⟨(R u1 Z821 1),Z5642,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1814 u100 100),Z7404,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3029 57),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4987 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z5861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z7754 u28 28),Z2198,Z2198⟩,Z3472⟩,⟨⟨(R u71 Z368 71),(R Z5238 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,Z6862,Z1355,Z1355⟩,Z2560,Z3762⟩,⟨⟨Z621,Z5403,Z621,Z621⟩,⟨Z1586,(R Z7130 u28 28),Z1586,Z1586⟩,Z2847,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R Z888 u20 20),(R (R Z5769 u106 106) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R Z7491 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z999 84),(R (R Z5794 u107 107) u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R Z7593 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323⟩,⟨⟨(R u102 Z289 102),(R (R (R Z5029 u78 78) u109 109) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1182,Z6740,Z1182,Z1182⟩,⟨Z2310,Z7843,Z2310,Z2310⟩,Z3572⟩,⟨⟨Z450,(R Z5317 u106 106),Z450,Z450⟩,⟨Z1421,Z6897,Z1421,Z1421⟩,Z2652,Z3826⟩,⟨⟨(R u7 Z720 7),(R Z5470 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7217 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2877,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4937 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5812 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2019 71),(R Z7689 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R Z5045 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z6788,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2426,Z3656⟩,⟨⟨(R u76 Z522 76),(R (R Z5374 u106 106) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6997 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u116 (R Z2713 u100 100) 116),Z3862⟩,⟨⟨Z774,(R (R Z5610 u106 106) u112 112),Z774,Z774⟩,⟨Z1720,Z7313,Z1720,Z1720⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4959 u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z5846 u112 112),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z7738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R Z5200 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6839 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨(R u76 Z589 76),(R (R Z5390 u109 109) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1559,(R Z7097 u28 28),Z1559,Z1559⟩,(R Z2771 u125 125),(R Z4057 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),(R Z7434 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z3033 57),(R Z4587 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5012 u78 78) u106 106) u107 107),Z141,Z141⟩,⟨(R u7 Z1141 7),Z5866,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,(R Z7762 u28 28),Z2209,Z2209⟩,Z3498⟩,⟨⟨Z387,Z5245,Z387,Z387⟩,⟨(R Z1364 u28 28),Z6874,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3778⟩,⟨⟨Z653,Z5407,Z653,Z653⟩,⟨(R u93 Z1591 93),Z7140,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2853,(R Z4105 u78 78)⟩,⟨⟨(R u84 Z902 84),(R (R Z5773 u106 106) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1900 102),(R Z7524 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3211,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4922 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R (R Z5799 u107 107) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),Z7607,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335⟩,⟨⟨(R u7 Z305 7),(R (R Z5033 u78 78) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1204 u20 20),Z6744,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3611⟩,⟨⟨(R Z462 u12 12),Z5326,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,Z6925,Z1427,Z1427⟩,Z2658,Z3830⟩,⟨⟨(R u71 Z733 71),(R Z5486 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z7250 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4944 u78 78) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R (R Z5821 u109 109) u112 112),Z1046,Z1046⟩,⟨Z2030,(R Z7696 u28 28),Z2030,Z2030⟩,Z3384⟩,⟨⟨(R u71 Z328 71),(R Z5049 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z6808 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3666⟩,⟨⟨(R u76 Z576 76),(R Z5378 u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1490 93),Z7018,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2741 u54 54) u61 61),Z3875⟩,⟨⟨(R Z784 u12 12),(R Z5622 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u102 Z1757 102),(R Z7355 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2961 121),(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4964 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5852 u112 112),Z1105,Z1105⟩,⟨Z2151,(R Z7744 u28 28),Z2151,Z2151⟩,Z3443⟩,⟨⟨(R u7 Z344 7),Z5204,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6843 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z2525 57),Z3739⟩,⟨⟨(R u76 Z593 76),(R Z5395 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1574 u29 29),Z7106,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2828,(R Z4070 u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z5757 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1825 36),(R Z7448 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z3048 121),(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5016 u78 78) u106 106),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5871,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7769,Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5271 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z6885,Z1373,Z1373⟩,Z2613,Z3786⟩,⟨⟨(R u30 Z658 30),Z5411,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1597,Z7151,Z1597,Z1597⟩,Z2859,(R Z4115 u78 78)⟩,⟨⟨Z908,(R Z5779 u106 106),Z908,Z908⟩,⟨(R u102 Z1951 102),Z7532,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3234 u61 61) u64 64),(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4929 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),(R Z5803 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),Z7636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u7 Z314 7),(R (R Z5037 u78 78) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,Z6757,Z1212,Z1212⟩,Z2404,Z3632⟩,⟨⟨(R u76 Z480 76),(R Z5345 u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1432 76),(R Z6961 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u116 Z2694 116),Z3837⟩,⟨⟨(R u71 Z742 71),Z5496,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z7256 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2914,Z4300⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4948 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1064 93),(R Z5837 u109 109),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u36 Z2048 36),Z7708,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3390⟩,⟨⟨(R u71 Z332 71),(R Z5053 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z6814,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2459,Z3707⟩,⟨⟨(R u76 Z580 76),(R (R Z5382 u107 107) u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7058 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2757,Z3883⟩,⟨⟨Z811,(R Z5635 u112 112),Z811,Z811⟩,⟨(R u36 Z1771 36),Z7378,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u57 Z3019 57),(R (R Z4559 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4983 u78 78) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5857,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7749 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u71 Z364 71),Z5209,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6856,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2542 121),Z3758⟩,⟨⟨(R u76 Z597 76),(R Z5399 u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1580 93),Z7121,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2834,(R (R Z4087 u78 78) u107 107)⟩,⟨⟨Z882,(R (R (R Z5761 u106 106) u109 109) u112 112),Z882,Z882⟩,⟨(R u36 Z1833 36),Z7463,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3071,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z6724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2247 36),Z7798,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R Z5296 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z6889,Z1379,Z1379⟩,(R Z2634 u52 52),Z3805⟩,⟨⟨(R Z674 u46 46),Z5415,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u30 Z1620 30),Z7157,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2864,(R Z4215 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5783 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1957 102),(R Z7568 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3257,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4699,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z5788 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z7590 u28 28),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z3317⟩,⟨⟨Z268,(R (R Z5026 u78 78) u107 107),Z268,Z268⟩,⟨(R u71 Z1172 71),Z6735,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2256 36),Z7827,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3547⟩,⟨⟨Z436,Z5308,Z436,Z436⟩,⟨Z1390,Z6894,Z1390,Z1390⟩,(R u116 Z2646 116),Z3823⟩,⟨⟨(R u7 Z714 7),Z5441,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),Z7181,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2874,Z4255⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4934 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R Z5808 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2013 71),Z7668,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R Z5042 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z6775,Z1222,Z1222⟩,Z2411,Z3649⟩,⟨⟨(R Z517 u12 12),Z5350,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6993 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u116 (R u84 Z2705 84) 116),Z3859⟩,⟨⟨(R u71 Z751 71),Z5507,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z7283,Z1706,Z1706⟩,(R u57 Z2945 57),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4956 u78 78) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5842 u112 112),Z1079,Z1079⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7734 u28 28),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3418⟩,⟨⟨(R u7 Z337 7),Z5195,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z6832,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2477 u46 46) u64 64),Z3716⟩,⟨⟨(R u76 Z585 76),(R Z5387 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7085 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2767 u118 118) u125 125),(R Z3939 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5644,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7413 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3030 57),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4988 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R Z7755 u28 28),Z2202,Z2202⟩,Z3488⟩,⟨⟨(R u71 Z369 71),(R Z5240 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,Z6863,Z1358,Z1358⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3763⟩,⟨⟨(R Z625 u29 29),Z5404,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1588,(R Z7132 u28 28),Z1588,Z1588⟩,Z2848,(R Z4098 u78 78)⟩,⟨⟨(R u84 Z891 84),(R (R Z5770 u106 106) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u38 38),Z7505,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u116 Z3105 116),(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4714,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5796 u107 107) u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1984 7),(R Z7594 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3325⟩,⟨⟨(R u102 Z292 102),(R (R Z5030 u78 78) u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1197,Z6741,Z1197,Z1197⟩,⟨Z2313,Z7845,Z2313,Z2313⟩,Z3574⟩,⟨⟨Z459,(R Z5318 u107 107),Z459,Z459⟩,⟨(R u84 Z1422 84),Z6898,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2655,Z3827⟩,⟨⟨(R u7 Z722 7),(R Z5471 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7220,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2878,(R Z4277 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4939 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),(R Z5814 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2021 71),(R Z7690 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R Z5046 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1226 84),Z6789,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2427,Z3661⟩,⟨⟨(R u76 Z525 76),(R (R Z5375 u106 106) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),(R Z7000 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2719,Z3863⟩,⟨⟨(R Z779 u12 12),(R Z5614 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1726 36),(R Z7322 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2955 121),Z4351⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4961 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1090 30),(R Z5848 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2093 57),(R Z7740 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3427⟩,⟨⟨(R u7 Z341 7),(R Z5201 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z6840 u28 28),Z1288,Z1288⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨(R u76 Z590 76),(R Z5391 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1560,Z7099,Z1560,Z1560⟩,Z2825,(R Z4058 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),Z7437,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z3034 57),(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5013 u78 78) u106 106) u109 109),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z5867,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,(R Z7763 u28 28),Z2210,Z2210⟩,Z3500⟩,⟨⟨(R u1 Z389 1),Z5246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z6878,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2589 116),Z3780⟩,⟨⟨Z654,Z5408,Z654,Z654⟩,⟨(R u93 Z1592 93),Z7145,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2854,(R Z4107 u78 78)⟩,⟨⟨(R u84 Z903 84),(R Z5776 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1903 102),(R Z7526 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3231,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4924 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5800 u107 107) u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1992 7),Z7613,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337⟩,⟨⟨(R u7 Z306 7),(R (R Z5034 u78 78) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z6745,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2321 u61 61),Z3613⟩,⟨⟨(R Z464 u12 12),(R Z5342 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6926,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2659,Z3831⟩,⟨⟨(R u71 Z736 71),(R Z5491 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z7252 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4291⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4945 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R Z5826 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2035 36),Z7698,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),(R Z5050 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),Z6810,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2451 u109 109) u112 112),Z3668⟩,⟨⟨(R u76 Z577 76),(R Z5379 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7045,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z3880⟩,⟨⟨(R u76 Z790 76),(R Z5629 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7357 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2962 121),Z4451⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4965 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5853,Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7745 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),Z5205,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z6844 u28 28),Z1322,Z1322⟩,(R u121 Z2535 121),Z3752⟩,⟨⟨(R u76 Z594 76),(R Z5396 u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1577 u29 29),Z7110,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2829,(R Z4071 u78 78)⟩,⟨⟨Z864,(R (R Z5758 u106 106) u107 107),Z864,Z864⟩,⟨(R u36 Z1827 36),(R Z7449 u28 28),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z3055 121),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5017 u78 78) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5872,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z7777,Z2243,Z2243⟩,Z3506⟩,⟨⟨(R u65 Z418 65),(R Z5273 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z6886,Z1375,Z1375⟩,Z2626,Z3787⟩,⟨⟨Z663,Z5412,Z663,Z663⟩,⟨Z1604,Z7152,Z1604,Z1604⟩,Z2860,(R Z4116 u78 78)⟩,⟨⟨Z909,(R Z5780 u106 106),Z909,Z909⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7547,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z3254,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4930 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5804 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1997 7),(R Z7644 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R (R Z5038 u78 78) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),Z6760,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2406,Z3639⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5346,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1433,(R Z6982 u28 28),Z1433,Z1433⟩,(R u116 (R u84 Z2696 84) 116),Z3839⟩,⟨⟨(R u71 Z745 71),Z5500,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z7265,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2923 116),Z4303⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4949 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5838 u112 112),Z1072,Z1072⟩,⟨(R u36 Z2049 36),Z7713,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3412⟩,⟨⟨(R u71 Z333 71),(R Z5054 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6819 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2461,Z3708⟩,⟨⟨(R u76 Z581 76),(R (R Z5383 u107 107) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7060,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2758,Z3884⟩,⟨⟨(R u1 Z814 1),(R Z5637 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1773 36),Z7379,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z3020 57),(R (R Z4561 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4984 u78 78) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5858,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2190,(R Z7750 u28 28),Z2190,Z2190⟩,Z3469⟩,⟨⟨(R u71 Z365 71),(R Z5213 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6858,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u121 Z2544 121),Z3759⟩,⟨⟨(R u76 Z598 76),(R Z5400 u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1581 93),Z7123,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2836,(R (R Z4089 u78 78) u109 109)⟩,⟨⟨Z884,(R (R Z5765 u106 106) u109 109),Z884,Z884⟩,⟨(R u36 Z1836 36),Z7468,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z6727,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z7799,Z2248,Z2248⟩,Z3525⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z6890,Z1381,Z1381⟩,(R Z2635 u52 52),Z3806⟩,⟨⟨Z705,Z5416,Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),Z7158,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2865,(R Z4219 u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5784 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7578 u28 28),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R (R Z3258 u125 125) u128 128),Z4683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4702,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R (R Z5790 u107 107) u109 109),Z969,Z969⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z7591 u28 28),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3319⟩,⟨⟨(R Z269 u38 38),(R (R Z5027 u78 78) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1174 71),Z6737,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),Z7829,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3550⟩,⟨⟨Z440,Z5310,Z440,Z440⟩,⟨Z1391,Z6895,Z1391,Z1391⟩,(R u116 Z2647 116),Z3824⟩,⟨⟨(R u7 Z716 7),(R (R Z5464 u106 106) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7195,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2875,Z4262⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4935 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5810 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2016 71),Z7669,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z5043 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,(R Z6783 u28 28),Z1223,Z1223⟩,Z2413,Z3651⟩,⟨⟨(R Z518 u12 12),Z5351,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1438 84),(R Z6994 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 (R u84 Z2707 84) 116),Z3860⟩,⟨⟨Z758,Z5508,Z758,Z758⟩,⟨Z1712,(R Z7297 u28 28),Z1712,Z1712⟩,(R u57 Z2946 57),(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4957 u78 78) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5843 u112 112),Z1082,Z1082⟩,⟨Z2083,(R Z7736 u28 28),Z2083,Z2083⟩,Z3422⟩,⟨⟨(R u7 Z338 7),(R Z5198 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6834,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2480 u46 46) u64 64),Z3719⟩,⟨⟨(R u76 Z587 76),(R Z5388 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7088,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2769 u118 118) u125 125),(R Z3947 u112 112)⟩,⟨⟨(R u1 Z825 1),Z5646,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7416,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z3031 57),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4989 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5863,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z7759 u28 28),Z2204,Z2204⟩,Z3489⟩,⟨⟨(R u71 Z370 71),Z5241,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,Z6864,Z1361,Z1361⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3775⟩,⟨⟨(R u93 Z637 93),Z5405,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1589,(R Z7133 u28 28),Z1589,Z1589⟩,Z2850,(R Z4099 u78 78)⟩,⟨⟨(R u84 Z892 84),(R (R Z5771 u106 106) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u38 38),Z7515,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u116 Z3117 116),(R Z4647 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),(R (R Z5797 u107 107) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1986 7),(R Z7596 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R Z294 u78 78),(R (R Z5031 u78 78) u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1198,Z6742,Z1198,Z1198⟩,⟨(R (R Z2316 u46 46) u61 61),Z7850,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3606⟩,⟨⟨Z460,Z5321,Z460,Z460⟩,⟨(R u84 Z1425 84),Z6900,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2656,Z3828⟩,⟨⟨(R u7 Z723 7),(R Z5478 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z7241,Z1659,Z1659⟩,Z2888,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4942 u78 78) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5816 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z7692 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3380⟩,⟨⟨(R u71 Z326 71),(R Z5047 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R Z6796 u28 28),Z1232,Z1232⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3663⟩,⟨⟨(R Z545 u107 107),(R Z5376 u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1485 93),Z7009,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2735,Z3866⟩,⟨⟨(R Z780 u12 12),(R (R Z5618 u107 107) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1737 u38 38),Z7325,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2956 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4962 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1099 u54 54),(R Z5850 u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2095 57),(R Z7741 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428⟩,⟨⟨(R u7 Z342 7),Z5202,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1294 30),(R Z6841 u28 28),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u57 Z2516 57),Z3737⟩,⟨⟨(R u76 Z591 76),(R Z5393 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1571,Z7100,Z1571,Z1571⟩,Z2826,(R Z4059 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5755 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1822 36),(R Z7445 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z3045 121),(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1145 7),Z5868,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R Z7765 u28 28),Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z6880,Z1370,Z1370⟩,(R u116 Z2602 116),Z3782⟩,⟨⟨(R u30 Z655 30),Z5409,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1594 93),Z7146,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2855,(R Z4109 u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z5777 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,(R Z7527 u28 28),Z1909,Z1909⟩,(R (R Z3232 u61 61) u64 64),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4927 u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5801 u107 107) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1993 7),Z7614,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341⟩,⟨⟨(R u7 Z309 7),(R (R Z5035 u78 78) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),Z6747,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2401,Z3616⟩,⟨⟨Z465,(R Z5343 u107 107),Z465,Z465⟩,⟨(R u84 Z1429 84),(R Z6936 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2665,Z3833⟩,⟨⟨(R u71 Z739 71),(R Z5492 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z7253 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2910 116),Z4295⟩⟩,⟨⟨⟨Z35,(R Z4946 u78 78),Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z5833 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u36 Z2036 36),Z7705,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3386⟩,⟨⟨(R u71 Z330 71),(R Z5051 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z6811,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2452 u107 107) u112 112),Z3670⟩,⟨⟨(R u76 Z578 76),(R Z5380 u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7046,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),Z3881⟩,⟨⟨(R u76 Z801 76),(R Z5632 u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,Z7370,Z1765,Z1765⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4981 u78 78) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z5854,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7747 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),Z5206,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6845 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨(R u76 Z595 76),(R Z5397 u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1578,(R Z7118 u28 28),Z1578,Z1578⟩,Z2830,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z871,(R (R Z5759 u106 106) u107 107),Z871,Z871⟩,⟨(R u36 Z1829 36),Z7454,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u121 Z3057 121),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5018 u78 78) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z6713,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2244 36),Z7778,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),(R Z5275 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z6887,Z1377,Z1377⟩,Z2630,Z3789⟩,⟨⟨(R u30 Z664 30),Z5413,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1606,Z7153,Z1606,Z1606⟩,Z2862,(R Z4117 u78 78)⟩,⟨⟨Z915,(R Z5781 u106 106),Z915,Z915⟩,⟨(R u102 Z1954 102),Z7548,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3255,(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4931 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),(R Z5805 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2007 71),(R Z7645 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R (R Z5039 u78 78) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z6769 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2407,Z3644⟩,⟨⟨Z493,Z5347,Z493,Z493⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6985,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u116 Z2697 116),Z3840⟩,⟨⟨(R u71 Z746 71),Z5502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z7268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2928 u118 118) u128 128),Z4306⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4950 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5839 u112 112),Z1076,Z1076⟩,⟨(R Z2054 u38 38),Z7714,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3413⟩,⟨⟨Z334,(R Z5055 u78 78),Z334,Z334⟩,⟨(R u121 Z1270 121),Z6822,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3710⟩,⟨⟨(R u76 Z582 76),(R Z5384 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7072 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2761,Z3885⟩,⟨⟨(R u1 Z817 1),Z5638,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z7388,Z1791,Z1791⟩,(R u57 Z3021 57),(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4985 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5859,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,(R Z7751 u28 28),Z2194,Z2194⟩,Z3470⟩,⟨⟨(R u71 Z366 71),Z5219,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z6859,Z1341,Z1341⟩,(R u121 Z2550 121),Z3760⟩,⟨⟨Z599,(R Z5401 u112 112),Z599,Z599⟩,⟨(R u93 Z1582 93),(R Z7128 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2837,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R Z885 u20 20),(R (R Z5766 u106 106) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u36 Z1839 36) u52 52),Z7469,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5023 u78 78) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z6731,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2250 36),Z7808,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3528⟩,⟨⟨(R u65 Z428 65),Z5299,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z6891 u28 28),Z1384,Z1384⟩,(R Z2637 u52 52),Z3808⟩,⟨⟨(R u7 Z707 7),(R Z5436 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z7163,Z1637,Z1637⟩,Z2866,(R Z4223 u109 109)⟩,⟨⟨(R Z942 u20 20),(R Z5785 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7581,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R (R Z3259 u125 125) u128 128),Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z998 84),(R (R Z5793 u107 107) u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,(R Z7592 u28 28),Z1977,Z1977⟩,Z3321⟩,⟨⟨(R Z270 u38 38),(R (R Z5028 u78 78) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1175 71),(R Z6738 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112),Z7834,(R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112),(R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112)⟩,Z3564⟩,⟨⟨Z446,Z5314,Z446,Z446⟩,⟨Z1392,Z6896,Z1392,Z1392⟩,(R u116 Z2649 116),Z3825⟩,⟨⟨(R u7 Z719 7),(R Z5468 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7208,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2876,Z4263⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4936 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5811 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2018 71),(R Z7688 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R Z5044 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z6786,Z1224,Z1224⟩,Z2423,Z3653⟩,⟨⟨Z519,(R (R Z5373 u106 106) u107 107),Z519,Z519⟩,⟨(R u76 Z1439 76),(R Z6996 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 (R u84 Z2710 84) 116),Z3861⟩,⟨⟨Z768,(R (R Z5608 u106 106) u107 107),Z768,Z768⟩,⟨(R u36 Z1714 36),Z7300,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u57 Z2947 57),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4958 u78 78) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1087 30),(R Z5844 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2086 57),(R Z7737 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R u7 Z339 7),(R Z5199 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6835,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2507,Z3722⟩,⟨⟨(R u76 Z588 76),(R Z5389 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,Z7090,Z1553,Z1553⟩,(R (R Z2770 u118 118) u125 125),Z3967⟩,⟨⟨(R u1 Z827 1),Z5648,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z7427,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3032 57),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4990 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5864,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z7760 u28 28),Z2207,Z2207⟩,Z3491⟩,⟨⟨Z386,Z5243,Z386,Z386⟩,⟨(R Z1363 u28 28),Z6865,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2584 u52 52) u58 58),Z3776⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5406,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u93 Z1590 93),(R Z7136 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2852,(R Z4103 u78 78)⟩,⟨⟨(R u84 Z901 84),(R (R Z5772 u106 106) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,(R Z7523 u28 28),Z1897,Z1897⟩,(R (R Z3120 u122 122) u128 128),(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4921 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5798 u107 107) u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1987 7),Z7605,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨(R u7 Z304 7),(R (R Z5032 u78 78) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),Z6743,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2318 u46 46) u61 61),Z3609⟩,⟨⟨(R Z461 u12 12),Z5322,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),(R Z6922 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2657,Z3829⟩,⟨⟨(R u7 Z725 7),(R Z5479 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7249 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4943 u78 78) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R (R Z5817 u109 109) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),(R Z7693 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382⟩,⟨⟨(R u71 Z327 71),(R Z5048 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z6802,Z1235,Z1235⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3665⟩,⟨⟨(R u76 Z574 76),(R Z5377 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1487 93),Z7017,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2740 u54 54) u61 61),Z3868⟩,⟨⟨(R Z783 u12 12),(R Z5619 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1744 102),Z7346,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2957 121),(R Z4441 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4963 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5851 u112 112),Z1103,Z1103⟩,⟨Z2145,(R Z7743 u28 28),Z2145,Z2145⟩,Z3441⟩,⟨⟨(R u7 Z343 7),Z5203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1305 30),(R Z6842 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 Z2518 57),Z3738⟩,⟨⟨(R u76 Z592 76),(R Z5394 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1572,Z7102,Z1572,Z1572⟩,Z2827,(R Z4060 u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z5756 u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1823 36),(R Z7446 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z3046 121),(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5015 u78 78) u106 106),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1146 7),Z5869,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,(R Z7767 u28 28),Z2213,Z2213⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R (R Z5270 u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z6884,Z1372,Z1372⟩,(R (R Z2611 u118 118) u122 122),Z3784⟩,⟨⟨Z657,Z5410,Z657,Z657⟩,⟨(R u93 Z1595 93),Z7148,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2856,(R Z4111 u78 78)⟩,⟨⟨(R u84 Z905 84),(R Z5778 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1923 u109 109),(R Z7530 u28 28),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R Z3233 u61 61) u64 64),(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4928 u78 78) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),(R Z5802 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),Z7623,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u7 Z312 7),(R (R Z5036 u78 78) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1209 84),(R Z6754 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2402,Z3620⟩,⟨⟨(R u76 Z469 76),(R Z5344 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1431 84),Z6939,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 Z2693 116),Z3835⟩,⟨⟨(R u71 Z740 71),Z5494,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z7254 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2911 116),Z4298⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4947 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1058 93),(R Z5835 u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u36 Z2047 36),Z7707,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z5052 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z6813,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2453 u107 107) u109 109),Z3696⟩,⟨⟨(R u76 Z579 76),(R Z5381 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7048,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2745 u61 61),Z3882⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5633 u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u36 Z1768 36),Z7377,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z3018,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4982 u78 78) u107 107),Z88,Z88⟩,⟨(R (R Z1124 u94 94) u118 118),Z5856,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7748 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3449⟩,⟨⟨(R u71 Z363 71),Z5207,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6847 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u121 Z2541 121),Z3757⟩,⟨⟨(R u76 Z596 76),(R Z5398 u112 112),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1579 u29 29),Z7120,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2833,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨Z873,(R (R Z5760 u106 106) u107 107),Z873,Z873⟩,⟨(R u36 Z1831 36),Z7461,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z3059 121),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5020 u78 78) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6721 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z7787,Z2245,Z2245⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R Z5279 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z6888,Z1378,Z1378⟩,Z2632,Z3803⟩,⟨⟨(R u30 Z669 30),Z5414,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1614,Z7154,Z1614,Z1614⟩,Z2863,(R Z4119 u78 78)⟩,⟨⟨Z917,(R Z5782 u106 106),Z917,Z917⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7557,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3256,(R Z4671 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4932 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5806 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2010 71),(R Z7647 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R (R Z5040 u78 78) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z6771,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2408,Z3645⟩,⟨⟨(R Z514 u12 12),Z5348,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1435 84),Z6987,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 (R u84 Z2699 84) 116),Z3854⟩,⟨⟨(R u71 Z748 71),Z5503,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z7273,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2939 57),Z4307⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4951 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5840 u112 112),Z1077,Z1077⟩,⟨(R u102 Z2059 102),Z7723,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R Z5056 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z6829 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2472,Z3712⟩,⟨⟨(R u76 Z583 76),(R Z5385 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7075,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2764,(R Z3898 u78 78)⟩,⟨⟨(R u1 Z819 1),Z5640,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7401 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z3022 57),(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4986 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5860,Z1129,Z1129⟩,⟨Z2196,(R Z7753 u28 28),Z2196,Z2196⟩,Z3471⟩,⟨⟨(R u71 Z367 71),(R Z5237 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1353,Z6860,Z1353,Z1353⟩,Z2556,Z3761⟩,⟨⟨(R Z620 u29 29),(R Z5402 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1583 93),(R Z7129 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2838,(R (R Z4093 u78 78) u112 112)⟩,⟨⟨(R Z887 u20 20),(R (R Z5767 u106 106) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u36 Z1842 36) u52 52),Z7470,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4623 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5024 u78 78) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z6733,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2253 36),Z7823,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3545⟩,⟨⟨(R u65 Z430 65),Z5304,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z6892,Z1388,Z1388⟩,(R u116 Z2644 116),Z3809⟩,⟨⟨(R u7 Z710 7),Z5437,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z7164,Z1638,Z1638⟩,Z2872,Z4235⟩,⟨⟨Z943,(R Z5786 u106 106),Z943,Z943⟩,⟨(R u102 Z1963 102),(R Z7588 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z3260 u125 125) u128 128),Z4691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22524 ok22524)
