import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s32263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837768490630152203) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 8633995055385167888428) (lf 6375596055) (lf 6375596055)) (node (lf 11880144581317376917571) (lf 6051198663690790535176) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 131407344877774) (lf 972891879727824932) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81000833945388945089052676) (lf 126452897726560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 8412670159695316156468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 7674755336560062316552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 954846691940007960) (lf 10403111059) (lf 10403111059)) (node (lf 3288702989) (lf 100064014827574) (lf 3288702989) (lf 3288702989)) (node (lf 12618104422856248672278) (lf 8559964871516177481748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260747)) (node (node (lf 119307280507029) (lf 8412634117704157593628) (lf 119307280507029) (lf 119307280507029)) (node (lf 1396180759362191382) (lf 981901275455766612) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1603338648727339044) (lf 7674755344256643710998) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3219847))) (node (node (node (lf 1597573) (lf 837769590141796359) (lf 1597573) (lf 1597573)) (node (lf 53328528744465) (lf 963864886713696300) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 828744803935240200) (lf 1630279) (lf 1630279)) (node (lf 203417570787410) (lf 7674737338654227218470) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 253969) (lf 128650914381835) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 981883682867068980) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 7305577262904345001996) (lf 6375989319) (lf 6375989319)) (node (lf 3244315) (lf 1071975471858434118) (lf 3244315) (lf 3244315))) (node (node (lf 86321931657349) (lf 1026904286380720152) (lf 86321931657349) (lf 86321931657349)) (node (lf 3154468903) (lf 8634040099078023069754) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 7674611227969055965204) (lf 1794139) (lf 1794139)) (lf 3359067)) (node (node (lf 7969822190145161576596) (lf 981870489130188828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 981902374564741206) (lf 12416622745) (lf 12416622745)) (node (lf 128108608413863) (lf 936849887898239002) (lf 128108608413863) (lf 128108608413863)) (lf 810731499300257799))) (node (node (node (lf 11074084997) (lf 981886979388424203) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 1053936878858616876) (lf 2886000675) (lf 2886000675)) (node (lf 7047094343) (lf 7674566185375712411656) (lf 7047094343) (lf 7047094343)) (node (lf 1720444884563640414) (lf 7674737340853250474026) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695919) (lf 7822194189957278826520) (lf 1695919) (lf 1695919)) (node (lf 828759099600830600) (lf 7527109351664846848054) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 663631) (lf 7305631306099873546252) (lf 663631) (lf 663631)) (lf 3195179)) (node (node (lf 1237015) (lf 774704905868115996) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 1035930177333149754) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825498701915) (lf 7674755343157132083220) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 837756402579759250) (lf 7527082324569524437036) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 434205) (lf 119855223930970) (lf 434205) (lf 434205)) (node (lf 8121032805) (lf 828759099197227040) (lf 8121032805) (lf 8121032805)) (lf 918820090991050763))) (node (node (node (lf 1630343) (lf 112158239719435) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 837768493180338228) (lf 15369281699) (lf 15369281699)) (node (lf 129206509478091) (lf 972874285662470152) (lf 129206509478091) (lf 129206509478091)) (node (lf 3383707) (lf 999917876343980080) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 7527109335172172431384) (lf 14026940557) (lf 14026940557)) (node (lf 129205167055019) (lf 8486466144289054965814) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839151171) (lf 8560081960708442816524) (lf 5839151171) (lf 5839151171)) (lf 3277119)) (node (node (lf 118209782210711) (lf 819740900531290140) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499299) (lf 1026932871938179148) (lf 1499299) (lf 1499299)) (node (lf 53332689952801) (lf 7305676347593705472022) (lf 53332689952801) (lf 53332689952801)) (lf 3482023)) (node (node (lf 86322065875085) (lf 8633895976193365557292) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 1035953266674679908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130857655943338) (lf 1044953871544025120) (lf 130857655943338) (lf 130857655943338)) (lf 954857684640038923)))) (node (node (node (node (lf 548869) (lf 963869282075574283) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 8043735273822407524396) (lf 12819112095) (lf 12819112095)) (node (lf 14295867587) (lf 7010429355525432049672) (lf 14295867587) (lf 14295867587)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 9060679776) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811120685952352403462) (lf 954862085505450036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 999917873659625480) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227925) (lf 1071984267011932264) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465171) (lf 963853891194765336) (lf 29139004465171) (lf 29139004465171)) (node (lf 95119232770189) (lf 8412634134196832010298) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060287959238) (lf 828750302298767380) (lf 122060287959238) (lf 122060287959238)) (lf 3440973)) (node (node (lf 119307280507017) (lf 918820094346887196) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 116556689047636) (lf 105015777091751) (lf 105015777091751)) (node (lf 15571132580) (lf 8781587010278994346006) (lf 15571132580) (lf 15571132580)) (lf 3408255))) (node (node (node (lf 1335443) (lf 963870384875814966) (lf 1335443) (lf 1335443)) (node (lf 10625756950164750401552) (lf 981879284820557868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6912860231) (lf 972859992011096072) (lf 6912860231) (lf 6912860231)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 6715317487938654404632) (lf 647199) (lf 647199)) (node (lf 15637880999) (lf 1053941275965521972) (lf 15637880999) (lf 15637880999)) (node (lf 14027448519) (lf 8191020978444014092300) (lf 14027448519) (lf 14027448519)) (node (lf 3211553) (lf 8560226109981379395658) (lf 3211553) (lf 3211553))) (node (node (lf 117108257235077) (lf 83571340410904) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468967) (lf 8412697184591615311930) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 891813891221798932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490139)) (node (node (lf 1269787) (lf 85769960816668) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 117655798022230) (lf 4228341787) (lf 4228341787)) (node (lf 127558852591782) (lf 1071957876719599642) (lf 127558852591782) (lf 127558852591782)) (lf 963853892201398296))) (node (node (node (lf 1155205) (lf 102263642062906) (lf 1155205) (lf 1155205)) (node (lf 11476983971) (lf 7527091336166825705524) (lf 11476983971) (lf 11476983971)) (node (lf 180326886932550) (lf 7674584199774221926408) (lf 180326886932550) (lf 180326886932550)) (node (lf 3162371) (lf 891813893100847152) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 774702706844860440) (lf 2214731789) (lf 2214731789)) (node (lf 1044936280432230536) (lf 8633913996089433210934) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 794705) (lf 828753600296828940) (lf 794705) (lf 794705)) (lf 3211569)) (node (node (lf 47832447000599) (lf 7822230220953321111580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 8412670172889455689804) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825498701855) (lf 7305604289999667413014) (lf 69825498701855) (lf 69825498701855)) (lf 3457383)) (node (node (lf 981886983952621714) (lf 8412526040109193527340) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216705583) (lf 1026940570264436826) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925227) (lf 909828290536620064) (lf 1925227) (lf 1925227)) (lf 1026906483658555403))) (node (node (node (lf 9739988966106397196292) (lf 1035944469373550603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 837768494790950964) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 936849886690279432) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260681) (lf 999903583229689918) (lf 3260681) (lf 3260681))) (node (node (lf 11879587985) (lf 8412553050711841521688) (lf 11879587985) (lf 11879587985)) (node (lf 1053944579064430763) (lf 8634058111277509328950) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 186922681647124) (lf 1044936278015803404) (lf 186922681647124) (lf 186922681647124)) (lf 3162439)) (node (node (lf 7896026205551489900678) (lf 819740902544556060) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 837769598329962642) (lf 1026932873280389196) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 1585320401457250336) (lf 909828289865531414) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424627)) (node (node (lf 87971467575436) (lf 7822257251347178405932) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819243169) (lf 125352782266468) (lf 12819243169) (lf 12819243169)) (node (lf 7449960527) (lf 8560054952304818077732) (lf 7449960527) (lf 7449960527)) (lf 94567060471852)))) (node (node (node (node (lf 548875) (lf 98962489376779) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 8634031084182186917932) (lf 14966579355) (lf 14966579355)) (node (lf 14295867525) (lf 972858892499451912) (lf 14295867525) (lf 14295867525)) (node (lf 7047094321) (lf 909828290939273254) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552835717) (lf 1035953265466703883) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282355879) (lf 8486466143189543338036) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 3227927) (lf 8560181067388035842110) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 981868289704280088) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 918836587021303866) (lf 96768634470540) (lf 96768634470540)) (node (lf 122060220711062) (lf 8560009907512451268628) (lf 122060220711062) (lf 122060220711062)) (lf 3391829)) (node (node (lf 119307817394325) (lf 8486457122796149047324) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819292311) (lf 8634112170965712289876) (lf 12819292311) (lf 12819292311)) (node (lf 57731273252903) (lf 7674566195271317061658) (lf 57731273252903) (lf 57731273252903)) (lf 83571943604235))) (node (node (node (lf 872488965) (lf 1053942375476805639) (lf 872488965) (lf 872488965)) (node (lf 88521223381137) (lf 1053936877919010860) (lf 88521223381137) (lf 88521223381137)) (node (lf 127007486173379) (lf 7305604282303086018568) (lf 127007486173379) (lf 127007486173379)) (node (lf 7986798679) (lf 972874287944171562) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 8412417942723020161048) (lf 1302673) (lf 1302673)) (node (lf 15637815461) (lf 1026919679140855860) (lf 15637815461) (lf 15637815461)) (node (lf 14966972619) (lf 7305586270103599759372) (lf 14966972619) (lf 14966972619)) (node (lf 3227941) (lf 8560289163674697580624) (lf 3227941) (lf 3227941))) (node (node (lf 117110136348821) (lf 7527046286976412385308) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 1035930175722487866) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 1044936278552674324) (lf 122610245001371) (lf 122610245001371)) (lf 3408225)) (node (node (lf 85232590957989897410068490) (lf 1026906485403975708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 1035945570495938646) (lf 12819325083) (lf 12819325083)) (node (lf 7047274597) (lf 8560226083593100328986) (lf 7047274597) (lf 7047274597)) (lf 83570936971271))) (node (node (node (lf 1105927) (lf 112156629106695) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 8412535051706494795828) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (node (lf 3260675) (lf 1044936280431722544) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 8043591147639215128600) (lf 3288473609) (lf 3288473609)) (node (lf 90067113590792198824411146) (lf 8633995060882726027318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 828755799320117260) (lf 114912791199888) (lf 114912791199888)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 8486313007608072929308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 963882476886474828) (lf 11879686289) (lf 11879686289)) (node (lf 105785658228184424395685918) (lf 972865490508840982) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457387)) (node (node (lf 2214830107) (lf 810742499382820908) (lf 2214830107) (lf 2214830107)) (node (lf 11732412989545260630046) (lf 119855224127578) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1630363545429098538) (lf 1044936279357980704) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85770362912775))) (node (node (node (lf 106507) (lf 117656804655190) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 918833286473154612) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 7305766411889671651336) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3195149) (lf 118760544862278) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 837753102030815256) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 100063611977782) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497259668) (lf 8560181039900245147660) (lf 14497259668) (lf 14497259668)) (lf 3293511)) (node (node (lf 13745439023113) (lf 8043618171436002656284) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148056213) (lf 1053954471044661324) (lf 12148056213) (lf 12148056213)) (node (lf 6778806339) (lf 1044936278686892054) (lf 6778806339) (lf 6778806339)) (lf 3375481)) (node (node (lf 2214846491) (lf 8412553061706957799468) (lf 2214846491) (lf 2214846491)) (node (lf 1515697) (lf 5460866824533992112136) (lf 1515697) (lf 1515697)) (node (lf 8523735087) (lf 936849888569327652) (lf 8523735087) (lf 8523735087)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107179572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 963864884700430380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561924341892) (lf 5903633718300100444168) (lf 116561924341892) (lf 116561924341892)) (node (lf 202317119488048) (lf 1044936279760633894) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 918828891648401540) (lf 125352782102539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637157) (lf 981883681256456244) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 6272559594774731063308) (lf 7449747535) (lf 7449747535)) (node (lf 3408153) (lf 972891882009526342) (lf 3408153) (lf 3408153))) (node (node (lf 117108257235091) (lf 83570937561112) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 8634031091878768312378) (lf 3288719403) (lf 3288719403)) (node (lf 119311374647448) (lf 7305658332095684329492) (lf 119311374647448) (lf 119311374647448)) (lf 3359063)) (node (node (lf 119309428072601) (lf 981870487116922908) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515703) (lf 116556689244244) (lf 1515703) (lf 1515703)) (node (lf 108203214782563847118798918) (lf 828759098794573850) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 9060483083))) (node (node (node (lf 2483134469) (lf 100064014286859) (lf 2483134469) (lf 2483134469)) (node (lf 725166411895472272) (lf 1026915281094344748) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1035941177349128326) (lf 6493974564656153624584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307161192) (lf 118759605223466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433735) (lf 702645113209454616) (lf 1433735) (lf 1433735)) (node (lf 12416589961) (lf 1035926878798266420) (lf 12416589961) (lf 12416589961)) (node (lf 16040845519) (lf 7305604284502109274124) (lf 16040845519) (lf 16040845519)) (lf 3260711)) (node (node (lf 7822230220957885309074) (lf 774704904257503260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452267) (lf 8634103149472806371386) (lf 16040452267) (lf 16040452267)) (node (lf 14698496154) (lf 7453376399873705295892) (lf 14698496154) (lf 14698496154)) (lf 3514795)) (node (node (lf 120407060603027) (lf 1053928083168247836) (lf 120407060603027) (lf 120407060603027)) (node (lf 483381) (lf 1026940568519573594) (lf 483381) (lf 483381)) (node (lf 860263) (lf 828753601639006240) (lf 860263) (lf 860263)) (lf 774704900767711243))) (node (node (node (lf 581639) (lf 1026932871938015243) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 819754096684089396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 828755799051681800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3350935) (lf 972886382974910512) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 8633886957998994522136) (lf 5436219409) (lf 5436219409)) (node (lf 102815948431523) (lf 8634031089679745056822) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 8560054939110678544396) (lf 5839167571) (lf 5839167571)) (lf 3391803)) (node (node (lf 118208171548823) (lf 6863008536317934354460) (lf 118208171548823) (lf 118208171548823)) (node (lf 1532085) (lf 8412697194487219961932) (lf 1532085) (lf 1532085)) (node (lf 1004422578034032798) (lf 828753600967917590) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375473)) (node (node (lf 2214830101) (lf 7896026213243641315372) (lf 2214830101) (lf 2214830101)) (node (lf 12819325103) (lf 126451891093600) (lf 12819325103) (lf 12819325103)) (node (lf 15973834954) (lf 972886381901168672) (lf 15973834954) (lf 15973834954)) (lf 837764092583575559))) (node (node (node (lf 1155085) (lf 119854821228555) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 918833288083767348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 972886380290555912) (lf 1679437) (lf 1679437)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 918817894920978456) (lf 5570224147) (lf 5570224147)) (node (lf 24741897609229) (lf 1035927977907241014) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 828744804740546580) (lf 52232641372183) (lf 52232641372183)) (lf 3457353)) (node (node (lf 1261025489527685128) (lf 8633913981795782049820) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 65424633159703) (lf 963886874932985940) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181459491) (lf 972886381230080022) (lf 7181459491) (lf 7181459491)) (lf 3473785)) (node (node (lf 2080595991) (lf 837764097147093036) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 972854494452875272) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 7305766427282834440228) (lf 69826438324271) (lf 69826438324271)) (lf 94566053412875))))) (node (node (node (node (node (lf 90117) (lf 918833285130780679) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 918828890037256236) (lf 6375858207) (lf 6375858207)) (node (lf 1630403) (lf 6124985639985762959368) (lf 1630403) (lf 1630403)) (node (lf 131407344877742) (lf 8560226089090658467876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017446539126980612) (lf 126450683084811) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10846928735012479320070) (lf 8486457135990288580660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 182524098199564) (lf 972891877848776712) (lf 182524098199564) (lf 182524098199564)) (node (lf 3326223) (lf 122060287705182) (lf 3326223) (lf 3326223))) (node (node (lf 1237139) (lf 954846692342661144) (lf 1237139) (lf 1237139)) (node (lf 3020201997) (lf 7822338323837052616762) (lf 3020201997) (lf 3020201997)) (node (lf 122610110881991) (lf 828747003763834900) (lf 122610110881991) (lf 122610110881991)) (lf 3342667)) (node (node (lf 88520954929289) (lf 8486421093999130017820) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819308727) (lf 1026937269984690260) (lf 12819308727) (lf 12819308727)) (node (lf 195719848542244) (lf 972891878788300822) (lf 195719848542244) (lf 195719848542244)) (lf 3416479))) (node (node (node (lf 1204359) (lf 837769595309211702) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 981879283209945132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5839052867) (lf 7010438362724686807048) (lf 5839052867) (lf 5839052867)) (node (lf 8523817079) (lf 972886382303821862) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 8456699915) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 981883683269722164) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)) (node (lf 3277083) (lf 8560289158177139441734) (lf 3277083) (lf 3277083))) (node (node (lf 99516339658901) (lf 1035911485232824344) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 963872582892437562) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905995) (lf 828759098391920660) (lf 52232909905995) (lf 52232909905995)) (lf 3391835)) (node (node (lf 7969822186296669536392) (lf 1026906483659112476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 981902374967394390) (lf 12416622745) (lf 12416622745)) (node (lf 131407143297191) (lf 118759605092378) (lf 131407143297191) (lf 131407143297191)) (lf 819738704125280280))) (node (node (node (lf 1122437) (lf 1026922976333217799) (lf 1122437) (lf 1122437)) (node (lf 11208532131) (lf 1053936879261270060) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 972865489569316872) (lf 5436399625) (lf 5436399625)) (node (lf 1720444884563640382) (lf 8560181056392919564330) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 927837191354318982) (lf 774702705234247704) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1044936280432230564) (lf 7822257256844736544822) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6510223437) (lf 7674566187574735667212) (lf 6510223437) (lf 6510223437)) (lf 3244331)) (node (node (lf 30238247673875) (lf 774704906270769180) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 1053944575440011322) (lf 1450033) (lf 1450033)) (node (lf 53332690034719) (lf 972891878654083092) (lf 53332690034719) (lf 53332690034719)) (lf 3506533)) (node (node (lf 981871590655615122) (lf 7822230229749414133804) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 368669) (lf 8486529214475047567450) (lf 368669) (lf 368669)) (node (lf 991337) (lf 7305703374689027883040) (lf 991337) (lf 991337)) (lf 981870486713761799))) (node (node (node (lf 1122313) (lf 112158642372615) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 8412553066105004310580) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 855785093397463048) (lf 120410282221763) (lf 120410282221763)) (node (lf 3178761) (lf 891817192172601406) (lf 3178761) (lf 3178761))) (node (node (lf 10805715081) (lf 7822257240352062128152) (lf 10805715081) (lf 10805715081)) (node (lf 129205167022243) (lf 963870383869182006) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839151123) (lf 891813890684928012) (lf 5839151123) (lf 5839151123)) (lf 3309887)) (node (node (lf 6715326495144419672198) (lf 8412535038512355262492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499283) (lf 1053954470105055308) (lf 1499283) (lf 1499283)) (node (lf 193520556818512) (lf 7305703369191469744150) (lf 193520556818512) (lf 193520556818512)) (lf 3506545)) (node (node (lf 88521223348365) (lf 819749698234925100) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819308721) (lf 1035953267077333092) (lf 12819308721) (lf 12819308721)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 981879282806915079)))) (node (node (node (node (lf 548871) (lf 981883680853491723) (lf 548871) (lf 548871)) (node (lf 14966595743) (lf 954857685445673004) (lf 14966595743) (lf 14966595743)) (node (lf 15369609411) (lf 7305577260705321746440) (lf 15369609411) (lf 15369609411)) (node (lf 7449944145) (lf 7305703377987562766374) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552868493) (lf 8053850123) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745419427) (lf 8043744285419708792884) (lf 11745419427) (lf 11745419427)) (node (lf 13758980237) (lf 1044953869933412360) (lf 13758980237) (lf 13758980237)) (node (lf 3277077) (lf 7453376422963449479230) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 963853891597418520) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 8486421110491804434490) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060287959190) (lf 7305631310497920057364) (lf 122060287959190) (lf 122060287959190)) (lf 3457357)) (node (node (lf 119309428007063) (lf 8043735265026314502172) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 8634103163766457532500) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892455) (lf 1044953870872936470) (lf 1892455) (lf 1892455)) (lf 3441023))) (node (node (node (lf 1597587) (lf 981884780365135879) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 981879285223211052) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912925767) (lf 8559964864919107715080) (lf 6912925767) (lf 6912925767)) (node (lf 8523800679) (lf 8781587019075087368230) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 6862891440528599253016) (lf 647215) (lf 647215)) (node (lf 15637733513) (lf 98964100350004) (lf 15637733513) (lf 15637733513)) (node (lf 14966989007) (lf 8559955859918876213260) (lf 14966989007) (lf 14966989007)) (node (lf 3244321) (lf 999917878491463760) (lf 3244321) (lf 3244321))) (node (node (lf 117110136316053) (lf 6641602571436743295004) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 981886981401952314) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 909828289731313684) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3318163)) (node (node (lf 50031738724379) (lf 85770363469852) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 117656200675414) (lf 34638576050203) (lf 34638576050203)) (node (lf 1071984270166769830) (lf 7453376403172240179226) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 83571944194072))) (node (node (node (lf 11074183301) (lf 102262634921995) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 7822239241346715402292) (lf 1400995) (lf 1400995)) (node (lf 180326886850568) (lf 972867688592605192) (lf 180326886850568) (lf 180326886850568)) (node (lf 3195139) (lf 936849889374634032) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 774702707247513624) (lf 3288473613) (lf 3288473613)) (node (lf 1044936280432214152) (lf 837769594705231926) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6510223377) (lf 7305658327697637818380) (lf 6510223377) (lf 6510223377)) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 8043591149838238384156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 8634031101774372962380) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451415) (lf 828750302432985110) (lf 69825364451415) (lf 69825364451415)) (lf 3359083)) (node (node (lf 1286173) (lf 8486313016404165951532) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 1035947769116541018) (lf 69823216705567) (lf 69823216705567)) (node (lf 61030076801099) (lf 936849888300892192) (lf 61030076801099) (lf 61030076801099)) (lf 1053928081825431559))) (node (node (node (lf 10268778629) (lf 116556286296075) (lf 10268778629) (lf 10268778629)) (node (lf 15369347237) (lf 837768495193604148) (lf 15369347237) (lf 15369347237)) (node (lf 129206509461699) (lf 118759604944904) (lf 129206509461699) (lf 129206509461699)) (node (lf 3293449) (lf 1044939579503476798) (lf 3293449) (lf 3293449))) (node (node (lf 14027071633) (lf 8486340027006813945880) (lf 14027071633) (lf 14027071633)) (node (lf 1053944578930204834) (lf 981884782781349942) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 186922681647124) (lf 7305766414088694906892) (lf 186922681647124) (lf 186922681647124)) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 7527109337371195686940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 1026932873683042380) (lf 1482805) (lf 1482805)) (node (lf 193520556703776) (lf 936849887629803542) (lf 193520556703776) (lf 193520556703776)) (lf 3473779)) (node (node (lf 86321998758028) (lf 7896044227642150830124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564849) (lf 1053968764695822438) (lf 1564849) (lf 1564849)) (node (lf 7449960495) (lf 972874287541518372) (lf 7449960495) (lf 7449960495)) (lf 94564442800139)))) (node (node (node (node (lf 286739) (lf 1026919677798285319) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 954857687056285740) (lf 12819095703) (lf 12819095703)) (node (lf 15369609349) (lf 8191020976244990836744) (lf 15369609349) (lf 15369609349)) (node (lf 202317522337872) (lf 936849888703545382) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112711552966797) (lf 1053967664244621323) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 8634040095779488186420) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 5903624713299868942348) (lf 5436465227) (lf 5436465227)) (node (lf 3277079) (lf 8560226103384309628990) (lf 3277079) (lf 3277079))) (node (node (lf 83417800140907063963435012) (lf 981868290106933272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 7896161328929044070458) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441764505) (lf 7305649324896429572116) (lf 119311441764505) (lf 119311441764505)) (lf 3424597)) (node (node (lf 119307280490633) (lf 954848890963263516) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282290327) (lf 1035944470984310868) (lf 12282290327) (lf 12282290327)) (node (lf 56631493189671) (lf 828753601236353050) (lf 56631493189671) (lf 56631493189671)) (lf 100064618266635))) (node (node (node (lf 1409359877) (lf 1053942375476805643) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 94566053838892) (lf 10805813401) (lf 10805813401)) (node (lf 127008023044291) (lf 7674539163777948139528) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986798647) (lf 8560081977201117233194) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 8486204919017992585240) (lf 1433745) (lf 1433745)) (node (lf 12416491657) (lf 1026919679543509044) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 7674521151578461880332) (lf 16040714443) (lf 16040714443)) (node (lf 3162407) (lf 8781650092559614853200) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283269) (lf 7822194192156302082076) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 1053944574500405306) (lf 16040468655) (lf 16040468655)) (node (lf 14899962058) (lf 1071957876316946452) (lf 14899962058) (lf 14899962058)) (lf 3440993)) (node (node (lf 102815008792731) (lf 1035913684256079900) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1053959968602800214) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500755045) (lf 828752502127362080) (lf 66527500755045) (lf 66527500755045)) (lf 83571944390680))) (node (node (node (lf 73735) (lf 112159246516300) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8486322028001467220020) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829174317131) (lf 972868788104249352) (lf 58829174317131) (lf 58829174317131)) (node (lf 3285391) (lf 1071957878195994672) (lf 3285391) (lf 3285391))) (node (node (lf 5435957257) (lf 810731502253277208) (lf 5435957257) (lf 5435957257)) (node (lf 90068884478223274941366282) (lf 918834387595395126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791199888) (lf 7305676342096147333132) (lf 114912791199888) (lf 114912791199888)) (lf 3359031)) (node (node (lf 100615582834835) (lf 8633886960198017777692) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 963882478497087564) (lf 11879686289) (lf 11879686289)) (node (lf 122610245099727) (lf 8560009908611962896406) (lf 122610245099727) (lf 122610245099727)) (lf 3506539)) (node (node (lf 15944730714125) (lf 6863008545114027376684) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832476190) (lf 1053967664244621408) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1630363545428901930) (lf 1071957877122252832) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85770362912779))) (node (node (node (lf 221195) (lf 117655797940235) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 8412634130898297126964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576194228418) (lf 972881982243979272) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 3244301) (lf 999907981276201030) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 8043699234030272217112) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 100064014630966) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 972891878117212172) (lf 1761367) (lf 1761367)) (lf 3342663)) (node (node (lf 18143619768329) (lf 837755299040804892) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217803412) (lf 1053954471447314508) (lf 101167217803412) (lf 101167217803412)) (node (lf 7181492323) (lf 7305766419586253045782) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 2214846487) (lf 8486340038001930223660) (lf 2214846487) (lf 2214846487)) (node (lf 1515681) (lf 5903588682303826657288) (lf 1515681) (lf 1515681)) (node (lf 69826438324327) (lf 118759605174308) (lf 69826438324327) (lf 69826438324327)) (lf 1053936879865249836)))) (node (node (node (node (lf 1106053) (lf 98964099989515) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 8412679162496524402732) (lf 1318945) (lf 1318945)) (node (lf 125358017364100) (lf 6051207670890045292552) (lf 125358017364100) (lf 125358017364100)) (node (lf 974947) (lf 1071957877524906022) (lf 974947) (lf 974947))) (node (node (lf 918828892453707908) (lf 1053968763756265483) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416508069) (lf 8412697181293080428596) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727)) (node (lf 3490073) (lf 8560226107782356140102) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 83571340214296) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 954865383637680186) (lf 3288719399) (lf 3288719399)) (node (lf 119311374647448) (lf 7674593213570546450452) (lf 119311374647448) (lf 119311374647448)) (lf 3408215)) (node (node (lf 119309428007049) (lf 8412697168098940895260) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 981902372954128470) (lf 12416639129) (lf 12416639129)) (node (lf 108203214782563847118798886) (lf 7305703371390492999706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 702645106632753159))) (node (node (node (lf 2483200005) (lf 918836583665713163) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 1026915281496997932) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 828750301493461000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 25233924214) (lf 999900283755282474) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695879) (lf 6641602569237720039448) (lf 1695879) (lf 1695879)) (node (lf 15637881009) (lf 1053941276905127988) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 7674539165976971395084) (lf 1712209) (lf 1712209)) (lf 3309863)) (node (node (lf 7822230218758660702340) (lf 8412490002516081475612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 1026922977675739194) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 7674737328758622568468) (lf 1826911) (lf 1826911)) (lf 3375461)) (node (node (lf 120409073885339) (lf 85770363666460) (lf 120409073885339) (lf 120409073885339)) (node (lf 483373) (lf 1035947767908532314) (lf 483373) (lf 483373)) (node (lf 8121032807) (lf 7305658338692754096160) (lf 8121032807) (lf 8121032807)) (lf 810733698323546123))) (node (node (node (lf 1122439) (lf 1035940071326973959) (lf 1122439) (lf 1122439)) (node (lf 10773348927598900822020) (lf 7527109350565335220276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 7305676339897124077576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3482023) (lf 8560181059691454447664) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 810731503863889944) (lf 9731940489) (lf 9731940489)) (node (lf 129204227498147) (lf 954863185017077814) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 828759097855049740) (lf 6107603027) (lf 6107603027)) (lf 3473723)) (node (node (lf 118209782161559) (lf 7822239228152575868956) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482915) (lf 8486484170782192386124) (lf 1482915) (lf 1482915)) (node (lf 122610177982622) (lf 7305658333195195957270) (lf 122610177982622) (lf 122610177982622)) (lf 3408241)) (node (node (lf 2214830093) (lf 8043600165833586163756) (lf 2214830093) (lf 2214830093)) (node (lf 12819325087) (lf 128650914381920) (lf 12819325087) (lf 12819325087)) (node (lf 15973834922) (lf 8560181050895361425440) (lf 15973834922) (lf 15973834922)) (lf 837764092583575563))) (node (node (node (lf 42334217707533) (lf 125351037239303) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368103) (lf 918833288486420532) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8191246156226359771144) (lf 44535388921869) (lf 44535388921869)) (node (lf 3211535) (lf 118761215950928) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 3020251149) (lf 1035927978309894198) (lf 3020251149) (lf 3020251149)) (node (lf 65427317907479) (lf 7305586274501646270484) (lf 65427317907479) (lf 65427317907479)) (lf 3490121)) (node (node (lf 88520954929301) (lf 837755300651417628) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396149973036613654) (lf 963886876543598676) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1876069) (lf 8191246163922941165590) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 5534689829625983565832) (lf 5033746499) (lf 5033746499)) (node (lf 110621361574202983892762670) (lf 7674737337554715590692) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 94566456066055))))) (node (node (node (node (node (lf 155653) (lf 918833285130780683) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 918828890439909420) (lf 10805829787) (lf 10805829787)) (node (lf 1663171) (lf 6493920521460625080328) (lf 1663171) (lf 1663171)) (node (lf 1076488969238724782) (lf 999917875538673700) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95117487743109) (lf 128649974775815) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 8634031088580233429044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182524299550732) (lf 8191291192222633558024) (lf 182524299550732) (lf 182524299550732)) (node (lf 3178773) (lf 127557845844072) (lf 3178773) (lf 3178773))) (node (node (lf 1269907) (lf 8043744270026546003992) (lf 1269907) (lf 1269907)) (node (lf 97318390292645) (lf 8043699252721969889338) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 7305604288900155785236) (lf 122610110881943) (lf 122610110881943)) (lf 3375437)) (node (node (lf 101715631349911) (lf 8633995046589074866204) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639143) (lf 1035944469373648980) (lf 12416639143) (lf 12416639143)) (node (lf 195720049893412) (lf 8191291199919214952470) (lf 195720049893412) (lf 195720049893412)) (lf 3359103))) (node (node (node (lf 1335431) (lf 837769590141796363) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 8412697176895033917484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6912794691) (lf 7305586267904576503816) (lf 6912794691) (lf 6912794691)) (node (lf 8121147495) (lf 8560181054193896308774) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 6346382606463792283672) (lf 385035) (lf 385035)) (node (lf 15637815463) (lf 1026919677798645812) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 7674512144379207122956) (lf 7449862223) (lf 7449862223)) (node (lf 3293467) (lf 8781695123058330501190) (lf 3293467) (lf 3293467))) (node (node (lf 117108525703317) (lf 1035911485635477528) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 963872583295090746) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 7305703368091958116372) (lf 52232909840411) (lf 52232909840411)) (lf 3440987)) (node (node (lf 7969822190145161576584) (lf 1035913683048071196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515673) (lf 1026938369496318038) (lf 1515673) (lf 1515673)) (node (lf 130857454854342) (lf 999900282681540634) (lf 130857454854342) (lf 130857454854342)) (lf 837753097467133959))) (node (node (node (lf 10000375941) (lf 1026922976333217803) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 94566456688684) (lf 11476967587) (lf 11476967587)) (node (lf 7047012361) (lf 8560009900915381501960) (lf 7047012361) (lf 7047012361)) (node (lf 1720444884563509310) (lf 8781541985277836836906) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187857) (lf 8412490000317058220056) (lf 1187857) (lf 1187857)) (node (lf 1044931881714614408) (lf 837769592691966006) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 663629) (lf 972867688861040652) (lf 663629) (lf 663629)) (lf 3309867)) (node (node (lf 30238650343447) (lf 6862999529118679597084) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719405) (lf 102263038083130) (lf 3288719405) (lf 3288719405)) (node (lf 69825498701911) (lf 8560226080294565445652) (lf 69825498701911) (lf 69825498701911)) (lf 3359079)) (node (node (lf 981886983952629915) (lf 8043591158634331406380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 8634103167064992415834) (lf 1564735) (lf 1564735)) (node (lf 15638257893) (lf 972874287273082912) (lf 15638257893) (lf 15638257893)) (lf 85768349646855))) (node (node (node (lf 1677795333) (lf 112158642372619) (lf 1677795333) (lf 1677795333)) (node (lf 125906229436579) (lf 8486340042399976734772) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 891813890416492552) (lf 129206375243971) (lf 129206375243971)) (node (lf 3211529) (lf 936853188446388286) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 8043618169236979400728) (lf 11879456905) (lf 11879456905)) (node (lf 837765199746654370) (lf 963870384271835190) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1744981) (lf 936849886958714892) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 8633895967397272535068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532067) (lf 112158239883340) (lf 1532067) (lf 1532067)) (node (lf 193520556818464) (lf 7674638250666331865110) (lf 193520556818464) (lf 193520556818464)) (lf 3359091)) (node (node (lf 720662262378037388) (lf 819749698637578284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819308705) (lf 1053967665184194660) (lf 12819308705) (lf 12819308705)) (node (lf 7449960551) (lf 7305658340891777351716) (lf 7449960551) (lf 7449960551)) (lf 981879282806915083)))) (node (node (node (node (lf 155659) (lf 98962489376775) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 15369674947) (lf 7453151213295266594824) (lf 15369674947) (lf 15369674947)) (node (lf 7449944113) (lf 855785095410728998) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293049477) (lf 9060728928) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282290339) (lf 963869282746941492) (lf 12282290339) (lf 12282290339)) (node (lf 14027432077) (lf 8781695088973470040072) (lf 14027432077) (lf 14027432077)) (node (lf 3162391) (lf 7674737351848366751806) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 981868288093667352) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 8633995063081749282874) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761685827734) (lf 7674566191972782178324) (lf 118761685827734) (lf 118761685827734)) (lf 3490125)) (node (node (lf 88520954912905) (lf 954848889352650780) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 1026937271326900308) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029942616135) (lf 828750302701420570) (lf 61029942616135) (lf 61029942616135)) (lf 3473791))) (node (node (node (lf 1597603) (lf 100064618610742) (lf 1597603) (lf 1597603)) (node (lf 10805829789) (lf 1026915279752134700) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768159698950) (lf 8781325793804024987656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800663) (lf 8781695105466144456742) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 7526974227183351070744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 98964503003188) (lf 12416589989) (lf 12416589989)) (node (lf 16040730831) (lf 8781316788803793485836) (lf 16040730831) (lf 16040730831)) (node (lf 3277089) (lf 1044953874765250640) (lf 3277089) (lf 3277089))) (node (node (lf 99516339626117) (lf 6715389547731715719196) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 981886981804605498) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 936849887495585812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 8634103132980131954716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 1026938370838528086) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 130857387475110) (lf 7674737332057157451802) (lf 130857387475110) (lf 130857387475110)) (lf 1026904284635267079))) (node (node (node (lf 1220741) (lf 102263037575175) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 8043600170231632674868) (lf 1351717) (lf 1351717)) (node (lf 1477237857751449608) (lf 828753600028393480) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 3219847) (lf 118759605272624) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 6862999526919656341528) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 663569) (lf 7453232280287582666764) (lf 663569) (lf 663569)) (lf 3260721)) (node (node (lf 84023517438318590189256710) (lf 810733701276532764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450159) (lf 954875279242330188) (lf 1450159) (lf 1450159)) (node (lf 69825364451407) (lf 7305631311597431685142) (lf 69825364451407) (lf 69825364451407)) (lf 3391851)) (node (node (lf 18143888236565) (lf 8633886968994110799916) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 1053962167626055770) (lf 69823216672815) (lf 69823216672815)) (node (lf 61030076604459) (lf 118759605141536) (lf 61030076604459) (lf 61030076604459)) (lf 1053928081825431563))) (node (node (node (lf 10268844169) (lf 116556688949255) (lf 10268844169) (lf 10268844169)) (node (lf 12148056197) (lf 7822338320538517733428) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 1044936277747367944) (lf 129207314800843) (lf 129207314800843)) (node (lf 3326217) (lf 909835988728627270) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 8633913979596758794264) (lf 14027202705) (lf 14027202705)) (node (lf 1053944579064422562) (lf 1026920777310273590) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 22817710100) (lf 7674737324360576057356) (lf 22817710100) (lf 22817710100)) (lf 3227975)) (node (node (lf 1253401) (lf 7822257242551085383708) (lf 1253401) (lf 1253401)) (node (lf 3557072917) (lf 1035940072535146572) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 118759605059606) (lf 6913040483) (lf 6913040483)) (lf 3506547)) (node (node (lf 87971467526284) (lf 8043618180232095678508) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564833) (lf 126452293894246) (lf 1564833) (lf 1564833)) (node (lf 8523735143) (lf 8560081973902582349860) (lf 8523735143) (lf 8523735143)) (lf 1026915279751708679)))) (node (node (node (node (lf 548883) (lf 1026919677798285323) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 954857687458938924) (lf 14966579351) (lf 14966579351)) (node (lf 15369674885) (lf 8559955857719852957704) (lf 15369674885) (lf 15369674885)) (node (lf 202317522337840) (lf 118759605190694) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 774704907479523460) (lf 125353386246244) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503646887) (lf 963869284357554228) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 6051198665889813790732) (lf 5436465223) (lf 5436465223)) (node (lf 3293463) (lf 8781587032269226901566) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 1026904284635856920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634421388) (lf 954865382027067450) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564376788) (lf 7674584206371291693076) (lf 14564376788) (lf 14564376788)) (lf 3473749)) (node (node (lf 119309428007061) (lf 954848891365916700) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 1053958869091172436) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 7305658335394219212826) (lf 61029808136231) (lf 61029808136231)) (lf 112159246352395))) (node (node (node (lf 2483101701) (lf 100063611633675) (lf 2483101701) (lf 2483101701)) (node (lf 10805813393) (lf 94566456492076) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 6051252706886319079432) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986667575) (lf 891813892698193962) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 8633778871607937433624) (lf 1695889) (lf 1695889)) (node (lf 15637880997) (lf 8634112153373526245428) (lf 15637880997) (lf 15637880997)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (node (lf 3211559) (lf 8781695128555888640080) (lf 3211559) (lf 3211559))) (node (node (lf 6641530511650192507012) (lf 7895981168451274506268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 102262635233338) (lf 11745452199) (lf 11745452199)) (node (lf 14899962010) (lf 7305766418486741418004) (lf 14899962010) (lf 14899962010)) (lf 3473761)) (node (node (lf 120407194837147) (lf 1035913684658733084) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550758555) (lf 1053959969005453398) (lf 12550758555) (lf 12550758555)) (node (lf 7047274597) (lf 7305649331493499338784) (lf 7047274597) (lf 7047274597)) (lf 83570936971275))) (node (node (node (lf 188423) (lf 112156629106699) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 8633895980591412068404) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 8560036922513145774088) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293443) (lf 7305766433879904206896) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 8412526029114077249560) (lf 3288604689) (lf 3288604689)) (node (lf 102816082665643) (lf 918834387998048310) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027440272) (lf 972870987395973132) (lf 14027440272) (lf 14027440272)) (lf 3424567)) (node (node (lf 118207768879251) (lf 810733702887145500) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450129) (lf 963882478899740748) (lf 1450129) (lf 1450129)) (node (lf 122610245099679) (lf 7305649325995941199894) (lf 122610245099679) (lf 122610245099679)) (lf 3285391)) (node (node (lf 1946378253) (lf 7527091331768779194412) (lf 1946378253) (lf 1946378253)) (node (lf 11732696719070564040734) (lf 125352379449440) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1630361895557480490) (lf 7305766425083811184672) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810742494416699399))) (node (node (node (lf 352267) (lf 1026940568519524359) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 8486421107193269551156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173263995074) (lf 8560145008904202862600) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3260685) (lf 1044943977549987910) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 918817893310365720) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 1026920778652483638) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470535) (lf 8560226075896518934540) (lf 52232641470535) (lf 52232641470535)) (lf 3408201)) (node (node (lf 18143619751945) (lf 8412553052910864777244) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 112158642733132) (lf 1499191) (lf 1499191)) (node (lf 6913024067) (lf 7453376400973216923670) (lf 6913024067) (lf 6913024067)) (lf 3424633)) (node (node (lf 4228128799) (lf 8633913990591875072044) (lf 4228128799) (lf 4228128799)) (node (lf 1450145) (lf 828739306377019400) (lf 1450145) (lf 1450145)) (node (lf 61030076833839) (lf 1044936279626416164) (lf 61030076833839) (lf 61030076833839)) (lf 1053936877918584843)))) (node (node (node (node (lf 1204357) (lf 98964502642695) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 8634040091381441675308) (lf 53328528793625) (lf 53328528793625)) (node (lf 125358554235012) (lf 6124994647185017716744) (lf 125358554235012) (lf 125358554235012)) (node (lf 974931) (lf 7305766428382346068006) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 126451891093515) (lf 139275) (lf 139275)) (node (lf 11208532105) (lf 8486484157588052852788) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (node (lf 3162395) (lf 999917877820375110) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670547) (lf 8634103130781108699160) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 954865384040333370) (lf 4228259887) (lf 4228259887)) (node (lf 14564376728) (lf 828755799856988180) (lf 14564376728) (lf 14564376728)) (lf 3424599)) (node (node (lf 6789122479188201341064) (lf 8634058096983858167836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 8412697199984778100822) (lf 12416639129) (lf 12416639129)) (node (lf 131407277777095) (lf 891813891624452122) (lf 131407277777095) (lf 131407277777095)) (lf 702645113813434392))) (node (node (node (lf 9463472261) (lf 954865381221548043) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 1035922480349102124) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442438) (lf 7305631303900850290696) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 25233924200) (lf 1044936280029069354) (lf 25233924200) (lf 25233924200))) (node (node (lf 1433759) (lf 6715389545532692463640) (lf 1433759) (lf 1433759)) (node (lf 15637815433) (lf 1053941277307781172) (lf 15637815433) (lf 15637815433)) (node (lf 5436465229) (lf 8781343810401557757964) (lf 5436465229) (lf 5436465229)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 8486276978811053899804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 1026922978078392378) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034775) (lf 972886381095862292) (lf 53332690034775) (lf 53332690034775)) (lf 3391845)) (node (node (lf 120409073901723) (lf 6715425585324827770924) (lf 120409073901723) (lf 120409073901723)) (node (lf 483357) (lf 1053962166686449754) (lf 483357) (lf 483357)) (node (lf 8121032805) (lf 828755800662294560) (lf 8121032805) (lf 8121032805)) (lf 837755296490422283))) (node (node (node (lf 1237127) (lf 1035940071326973963) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 7822257255745224917044) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 828759097586614280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3514795) (lf 972891880533131312) (lf 3514795) (lf 3514795))) (node (node (lf 10805715085) (lf 810731504266543128) (lf 10805715085) (lf 10805715085)) (node (lf 129205167038635) (lf 8043744286519220420662) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933395) (lf 7305703363693911605260) (lf 5704933395) (lf 5704933395)) (lf 3162431)) (node (node (lf 118208171532435) (lf 7896026204447548293148) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482899) (lf 8634058123372137234508) (lf 1482899) (lf 1482899)) (node (lf 122610177917086) (lf 7674593214670058078230) (lf 122610177917086) (lf 122610177917086)) (lf 3441009)) (node (node (lf 88521223397525) (lf 819749696624312364) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292335) (lf 128651317035104) (lf 12819292335) (lf 12819292335)) (node (lf 130857655943338) (lf 972891879459389472) (lf 130857655943338) (lf 130857655943338)) (lf 918828891043889196))) (node (node (node (lf 42334217805837) (lf 125353386082400) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239724199971) (lf 8043735278220454035508) (lf 30239724199971) (lf 30239724199971)) (node (lf 182524299550794) (lf 8560181037701221892104) (lf 182524299550794) (lf 182524299550794)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 8412670144302153367576) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 1053942376416755766) (lf 3288703013) (lf 3288703013)) (node (lf 65426780905495) (lf 7674521155976508391444) (lf 65426780905495) (lf 65426780905495)) (lf 3162443)) (node (node (lf 84122774184073) (lf 837755301054070812) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396180759832092710) (lf 963886876946251860) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 195720049893474) (lf 8560181045397803286550) (lf 195720049893474) (lf 195720049893474)) (lf 3539321)) (node (node (lf 6375596059) (lf 8043699245025388494892) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 5682263782215928414216) (lf 5570617411) (lf 5570617411)) (node (lf 131407411994831) (lf 972886382169604132) (lf 131407411994831) (lf 131407411994831)) (lf 94566456066059))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 7896161321232462676012) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 828743704423596040) (lf 13624729795) (lf 13624729795)) (node (lf 131407344681134) (lf 828755801064947750) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 95118293082253) (lf 128649974775819) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144912193109417990) (lf 954862085102796852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027432139) (lf 8560226073697495678984) (lf 14027432139) (lf 14027432139)) (node (lf 3195157) (lf 130856380727406) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 963853889584152600) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 918836585008037946) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 7674539170375017906196) (lf 119311441649815) (lf 119311441649815)) (lf 3391821)) (node (node (lf 119307817394327) (lf 918820093944234012) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416639127) (lf 116556286394452) (lf 12416639127) (lf 12416639127)) (node (lf 15638241445) (lf 8560226081394077073430) (lf 15638241445) (lf 15638241445)) (lf 3383707))) (node (node (node (lf 1597575) (lf 918834384642424839) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884619280) (lf 8634058105779951190060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5839118407) (lf 7674521149379438624776) (lf 5839118407) (lf 5839118407)) (node (lf 8121147479) (lf 972891879862042662) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 6641530511643681980440) (lf 385055) (lf 385055)) (node (lf 12416508041) (lf 1035926877187604532) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 972858892767887372) (lf 14027448523) (lf 14027448523)) (node (lf 3178785) (lf 8191291228506517274698) (lf 3178785) (lf 3178785))) (node (node (lf 99516071190661) (lf 1053925883742339096) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243495) (lf 981886979791339578) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 7674638249566820237332) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473755)) (node (node (lf 7969822190145161560200) (lf 1053928081825988636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 1053959967663194198) (lf 1531963) (lf 1531963)) (node (lf 130857454854310) (lf 1044936278955327514) (lf 130857454854310) (lf 130857454854310)) (lf 918817895927611416))) (node (node (node (lf 11074117765) (lf 1053944574500093963) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 6863008549512073887796) (lf 1351843) (lf 1351843)) (node (lf 7047094281) (lf 828752500516749320) (lf 7047094281) (lf 7047094281)) (node (lf 1720444884026638398) (lf 972891880130478122) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1140957193) (lf 8633850929201975492632) (lf 1140957193) (lf 1140957193)) (node (lf 1044936279761125512) (lf 8412553067204515938358) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6510223437) (lf 8560027917512914272268) (lf 6510223437) (lf 6510223437)) (lf 3178801)) (node (node (lf 47830836387863) (lf 7527082315773431414812) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288702993) (lf 954875277631717452) (lf 3288702993) (lf 3288702993)) (node (lf 69825498701903) (lf 1044953870738718740) (lf 69825498701903) (lf 69825498701903)) (lf 3408231)) (node (node (lf 981886983818403986) (lf 810742497369554988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 69823216705591) (lf 1026940569861783642) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638249700) (lf 891813892027105312) (lf 15638249700) (lf 15638249700)) (lf 85768349646859))) (node (node (node (lf 1677860873) (lf 116557293027412) (lf 1677860873) (lf 1677860873)) (node (lf 12148121765) (lf 8633913994989921583156) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 909828288926007304) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227913) (lf 118760007991358) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 837753100017549336) (lf 14026940553) (lf 14026940553)) (node (lf 1053937981860438178) (lf 8412697182392592056374) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 22817710162) (lf 118759604977676) (lf 22817710162) (lf 22817710162)) (lf 3457347)) (node (node (lf 7896026202252887867526) (lf 819740902141902876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1532051) (lf 112158642536524) (lf 1532051) (lf 1532051)) (node (lf 1585320401457250336) (lf 891813891356016662) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391859)) (node (node (lf 87971467575444) (lf 7527109346167288709164) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564857) (lf 1053967665586847844) (lf 1564857) (lf 1564857)) (node (lf 8523735147) (lf 972870989006585892) (lf 8523735147) (lf 8523735147)) (lf 94564442800135)))) (node (node (node (node (lf 286731) (lf 98965106982964) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 15369674957) (lf 7674512142180183867400) (lf 15369674957) (lf 15369674957)) (node (lf 7449747505) (lf 891813892429758502) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479093893) (lf 8456503307) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503515811) (lf 8412679166894570913844) (lf 15503515811) (lf 15503515811)) (node (lf 114362968260748) (lf 5534689831825006821388) (lf 114362968260748) (lf 114362968260748)) (node (lf 3211543) (lf 972886383914434622) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 8486484142194890063896) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634470564) (lf 918836586618650682) (lf 96768634470564) (lf 96768634470564)) (node (lf 999917878962077846) (lf 972865490374623252) (lf 999917878962077846) (lf 999917878962077846)) (lf 3375445)) (node (node (lf 101715631349909) (lf 8412670146501176623132) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819292327) (lf 1026937271729553492) (lf 12819292327) (lf 12819292327)) (node (lf 61029942616103) (lf 7305631313796454940698) (lf 61029942616103) (lf 61029942616103)) (lf 3506559))) (node (node (node (lf 873787397950718084) (lf 1026920777309929483) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10805829785) (lf 1035922479141093420) (lf 10805829785) (lf 10805829785)) (node (lf 118211393151171) (lf 828747002958528520) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523800631) (lf 7305703380186586021930) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 8043483061248158040088) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 8634103146174271488052) (lf 11879620745) (lf 11879620745)) (node (lf 13893198023) (lf 828744804203675660) (lf 13893198023) (lf 13893198023)) (node (lf 3195173) (lf 1071975472529522768) (lf 3195173) (lf 3195173))) (node (node (lf 117108525670533) (lf 6862963500321660567580) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702695) (lf 1026922976333529146) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 118759605043220) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375457)) (node (node (lf 85232590831888008332066826) (lf 1026906485001322524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325099) (lf 1026938371241181270) (lf 12819325099) (lf 12819325099)) (node (lf 1908841) (lf 8560181047596826542106) (lf 1908841) (lf 1908841)) (lf 1035911486239457304))) (node (node (node (lf 1351813) (lf 102263037575179) (lf 1351813) (lf 1351813)) (node (lf 29140078338083) (lf 819754094670823476) (lf 29140078338083) (lf 29140078338083)) (node (lf 180326886932488) (lf 7010510420318724866056) (lf 180326886932488) (lf 180326886932488)) (node (lf 3227907) (lf 999900284157935664) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 7527082313574408159256) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 7896125297933001785398) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027440332) (lf 8560036924712169029644) (lf 14027440332) (lf 14027440332)) (lf 3309873)) (node (node (lf 84023517546408279848181766) (lf 8412526031313100505116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450157) (lf 954875279644983372) (lf 1450157) (lf 1450157)) (node (lf 105784551419033653416149022) (lf 7674566193072293806102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3441003)) (node (node (lf 18143888236557) (lf 810742498980167724) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 1053962168028708954) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545429098570) (lf 999900283084193824) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85769960259595))) (node (node (node (lf 684626317392527492) (lf 116556688949259) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369412773) (lf 8043699249423435006004) (lf 15369412773) (lf 15369412773)) (node (lf 129207314768067) (lf 1071957875511640072) (lf 129207314768067) (lf 129207314768067)) (node (lf 3178765) (lf 936857586492899398) (lf 3178765) (lf 3178765))) (node (node (lf 7674638256168252833928) (lf 837753101628162072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 1053942375477149750) (lf 1417261) (lf 1417261)) (node (lf 14564368533) (lf 972886380558991372) (lf 14564368533) (lf 14564368533)) (lf 3260743)) (node (node (lf 18143619768341) (lf 7896044218846057807900) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 1035940072937799756) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181475939) (lf 999900282413105174) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 1302559) (lf 837764095133827116) (lf 1302559) (lf 1302559)) (node (lf 12416589985) (lf 128651317149802) (lf 12416589985) (lf 12416589985)) (node (lf 8523735119) (lf 891813892295540772) (lf 8523735119) (lf 8523735119)) (lf 1026915282100977708)))) (node (node (node (node (lf 548899) (lf 1053941277911760948) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 8043744281021662281772) (lf 14966841503) (lf 14966841503)) (node (lf 125358554316994) (lf 8781316786604770230280) (lf 125358554316994) (lf 125358554316994)) (node (lf 202317522141232) (lf 999900283486847014) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 918820095555379332) (lf 125352782102535) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486322024707295297670) (lf 963869284760207412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 6124985642184786214924) (lf 6376005711) (lf 6376005711)) (node (lf 3326231) (lf 8560199086184591867974) (lf 3326231) (lf 3326231))) (node (node (lf 86321931657363) (lf 1035911484024815640) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 8412670162993851039802) (lf 1433647) (lf 1433647)) (node (lf 119311374647448) (lf 828753600833699860) (lf 119311374647448) (lf 119311374647448)) (lf 3490133)) (node (node (lf 119307817394313) (lf 963856090218020892) (lf 119307817394313) (lf 119307817394313)) (node (lf 855785096552431766) (lf 1053958869493825620) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427854647335) (lf 828755800259641370) (lf 65427854647335) (lf 65427854647335)) (lf 117656804573195))) (node (node (node (lf 1409392645) (lf 100064014286855) (lf 1409392645) (lf 1409392645)) (node (lf 10805780625) (lf 8634103141776224976940) (lf 10805780625) (lf 10805780625)) (node (lf 963883583311200390) (lf 6125039683181291503624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 206716307161192) (lf 936849888971980842) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302663) (lf 702645112806801432) (lf 1302663) (lf 1302663)) (node (lf 15637717129) (lf 1035926878395613236) (lf 15637717129) (lf 15637717129)) (node (lf 16040714439) (lf 828747003226963980) (lf 16040714439) (lf 16040714439)) (node (lf 3227943) (lf 1044957173837004894) (lf 3227943) (lf 3227943))) (node (node (lf 7822122132367603810436) (lf 8043555121041219354652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 102263037886522) (lf 12819226795) (lf 12819226795)) (node (lf 122060489179290) (lf 7674701299961603538964) (lf 122060489179290) (lf 122060489179290)) (lf 3490145)) (node (node (lf 102814874558611) (lf 1053928082765594652) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 117656200872022) (lf 104466155389082) (lf 104466155389082)) (node (lf 8121032807) (lf 7674584212968361459744) (lf 8121032807) (lf 8121032807)) (lf 774704900767711239))) (node (node (node (lf 319495) (lf 1026932871938015239) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 819754096281436212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 8781397851398063046664) (lf 58829174300739) (lf 58829174300739)) (node (lf 3318163) (lf 7674737344151785357360) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 8486313005409049673752) (lf 5436088337) (lf 5436088337)) (node (lf 129204361732267) (lf 954863183003811894) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027423888) (lf 8191120057635816423436) (lf 14027423888) (lf 14027423888)) (lf 3522871)) (node (node (lf 100615985504407) (lf 810733703289798684) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499317) (lf 981896875395989580) (lf 1499317) (lf 1499317)) (node (lf 122610177982670) (lf 7674584207470803320854) (lf 122610177982670) (lf 122610177982670)) (lf 3309935)) (node (node (lf 18143888187405) (lf 7822239236948668891180) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 125352782102624) (lf 12819325111) (lf 12819325111)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419)) (lf 810742494416699403))) (node (node (node (lf 614411) (lf 1035947767908483083) (lf 614411) (lf 614411)) (node (lf 125906229436549) (lf 8633995059783214399540) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053962173398212802) (lf 7674737322161552801800) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 3293453) (lf 1071965575314260038) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 8412634115505134338072) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 1026920779055136822) (lf 3020251173) (lf 3020251173)) (node (lf 47834326425623) (lf 999917873928060940) (lf 47834326425623) (lf 47834326425623)) (lf 3424585)) (node (node (lf 1261025489527685140) (lf 8486340029205837201436) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307581975) (lf 8043744303011894837332) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181459523) (lf 7674737329858134196246) (lf 7181459523) (lf 7181459523)) (lf 3449251)) (node (node (lf 6375612447) (lf 837764096744439852) (lf 6375612447) (lf 6375612447)) (node (lf 104465954111648) (lf 7305541231908302716936) (lf 104465954111648) (lf 104465954111648)) (node (lf 69826438324303) (lf 1071957877390688292) (lf 69826438324303) (lf 69826438324303)) (lf 94567060668460)))) (node (node (node (node (lf 1335429) (lf 98964502642699) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 963864886311043116) (lf 53328528777241) (lf 53328528777241)) (node (lf 125358554316932) (lf 6493929528659879837704) (lf 125358554316932) (lf 125358554316932)) (node (lf 811091) (lf 7453376409769309945894) (lf 811091) (lf 811091))) (node (node (lf 139271) (lf 126452293746699) (lf 139271) (lf 139271)) (node (lf 15637733541) (lf 8634058110177997701172) (lf 15637733541) (lf 15637733541)) (node (lf 7449731147) (lf 7010429357724455305228) (lf 7449731147) (lf 7449731147)) (node (lf 3195163) (lf 1044953874094161990) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283283) (lf 1026904285978066968) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 8412679170193105797178) (lf 7449485359) (lf 7449485359)) (node (lf 14564360344) (lf 7305676346494193844244) (lf 14564360344) (lf 14564360344)) (lf 3490135)) (node (node (lf 7969714099905612644488) (lf 981870488727535644) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515701) (lf 8634058128869695373398) (lf 1515701) (lf 1515701)) (node (lf 131407277777063) (lf 909828290133966874) (lf 131407277777063) (lf 131407277777063)) (lf 774702707851493400))) (node (node (node (lf 10000343173) (lf 963872580610506763) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 1035922480751755308) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 7453205256490795139080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438225983) (lf 7453376411968333201450) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695903) (lf 6862963498122637312024) (lf 1695903) (lf 1695903)) (node (lf 15637880969) (lf 98964503199796) (lf 15637880969) (lf 15637880969)) (node (lf 6510223439) (lf 828750301761896460) (lf 6510223439) (lf 6510223439)) (lf 3162411)) (node (node (lf 7822230220957885309060) (lf 8633850931400998748188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 1035930176930496570) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034767) (lf 8560181044298291658772) (lf 53332690034767) (lf 53332690034767)) (lf 3424613)) (node (node (lf 120409073868947) (lf 6862999537914772619308) (lf 120409073868947) (lf 120409073868947)) (node (lf 434221) (lf 119854821277786) (lf 434221) (lf 434221)) (node (lf 860261) (lf 7305676353091263610912) (lf 860261) (lf 860261)) (lf 918820090991050759))) (node (node (node (lf 1368199) (lf 1053954470104891403) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 8043618184630142189620) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 7305703361494888349704) (lf 120410416455883) (lf 120410416455883)) (node (lf 3547567) (lf 8560226095687728234544) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 819738703118647320) (lf 11879456909) (lf 11879456909)) (node (lf 129204361715875) (lf 963870382258569270) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 972874285930905612) (lf 6107619411) (lf 6107619411)) (lf 3244351)) (node (node (lf 118209782145171) (lf 8043600157037493141532) (lf 118209782145171) (lf 118209782145171)) (node (lf 1532087) (lf 981896877006602316) (lf 1532087) (lf 1532087)) (node (lf 122609909481630) (lf 828755799991205910) (lf 122609909481630) (lf 122609909481630)) (lf 3457393)) (node (node (lf 88521223397517) (lf 8412535047308448284716) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 8456700000) (lf 12819292319) (lf 12819292319)) (node (lf 15772237994) (lf 8560226086891635212320) (lf 15772237994) (lf 15772237994)) (lf 918828887084204043))) (node (node (node (lf 80999653353768227677749252) (lf 125351037239307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540137507) (lf 954862083492184116) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 8781541966586139164680) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3260687) (lf 1044949475108126800) (lf 3260687) (lf 3260687))) (node (node (lf 1220755) (lf 8486457120597125791768) (lf 1220755) (lf 1220755)) (node (lf 26941055082509) (lf 1053942376819408950) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 972859992816402452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195211)) (node (node (lf 101715094462613) (lf 918820092333621276) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396180759832092694) (lf 981901273442500692) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1603338648727339044) (lf 8781541974282720559126) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3187075)) (node (node (lf 4228112407) (lf 918828888426643500) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 5903624711100845686792) (lf 6644359235) (lf 6644359235)) (node (lf 131407411994799) (lf 8560181053094384680996) (lf 131407411994799) (lf 131407411994799)) (lf 819754091852234763))))))
set_option maxRecDepth 524288 in
private def p32263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1547b74f0980963c2276cc0611db1401e0758ee89d9f017c767429780be0a5a21cc0610871058e02e816282d301740b4416b80ba05aa0b3c05d02cd059602e81648877018421d443d80c210f221bc061086d3bde2038ef6a00b010c7764ec380be3b0a7a9c0dd00ba3d4a0c2c05d040e06140b14fbf9f7e01a27b2c20700ba05ec7b24f9181a23e427bdc05d040e060c0b146c19ef61b0279fc03d00b63cfa7b3c587083502b605685611ecd400e1058238887f018421f4fcf81d6135236fc6910dbd3d2629c855c8dc71cac37146b7864e015c0fd8fcf1e921adc3b786de942f151450b47038dca1c0a34ec77f0d391aee03880cb05fe00e403f46558032195435d500181e605bc0a54fff84223fd276ec0431db90a1602b82849ffb038c037c05b00dd02b606c8497015919fe33f80ac9ff7015c1bb8f729ff303b47fbc4a901853fd60768ff38956030a7f8cf8701053fbe1a680c28d171d543454fd580ea3e523a3c7670e8d3ed67da8226979f0fec7ea4b9f979e2ef42a28b9e9ee73dcc0564fed86423d22375c6eb0dff1e0437f4feb865a030a7f4c0e904713dd60568f7502993f9e1ca83e09fcb2c3458885f316153f8e02f832f01853f7e0fd80731fbd3f861bb8f629fbf03dc7eec3771f293f6e01880828d87199c36146838d0602b27ecc4ef0302147a7ebc05302e605327eac5cd08b919e633c80ac9e973d2c14247678f061d9c3104fd3848a0c527e8c0d11e893f360298fcc9f9f0eac1e84fcd806a01a27e5c173019e0c6c7b14f7f80a63d7a7b1c0531efe1cac35d82830026001c7b14f7f80a619ac34a8f7e9ee73dcc14343d58c7e0f52370c7550dc13f260568f679ece089a7e3c6910d41194e00c80ad0ca6192a362c72b0d893f1602e82150a0a05927e0c1fb00e63f027e1c24506211bce37286f29f830f440d686e30e561a927c3cf87015919ee33d80ac8e030eac056870103593efe7cc82229f7b199c33942d187560b427ddc4df0a7a14a27dcc53d17ad3ede03a82d08db31e0c36c4fb58d221aaa33bc6c50e5619da7d9c6231f6315047874f8d81be0c2c7c64faf8466079a32ac72b0ca93eb628881870a113cee26d8f3a8cbb197438b4fab8c4618e27d4c7890e471e0c39147758eee1dd2340c68101591c463c187109f4f18b42a286449f4b083c1f04ed58b663b523c2c7870f0a3cca343c6870f0219927d1c4ad01853e8625c855c9f3f0174109838b02c51afe3bf86be9f3b09042ca82889f371dbc35b4f998d56199e3b786669f23015c7c84f9782e6088a7cac055015a3dd40a84f93817e0f827c8c03300d119c63c086709f1f3b1c39d4f578c423d5c39d4f8d808e02527c5c7810d813dce7b986b69f07015c7c14f8983e2073c05680811f0f19e43bf866e936b179c4da46598de602b432c86828cfb19f405646ed8ede1bb27c2c6bb0e561bc27c1c24105093e061fd84f908593bfe01f8efe9eff01a4002814a9efb01fc1a486711ef71e043644f79894e030a7bbcf7501591b3e36780ac8d231dbc3484f758d223dce3b7867c8d9f19fc77d814a8caf195c367468d8efe1a327b8c055006a033c0b98f5f80d23d0e0568f430cc51a8e3aa86a28d673d7c3594f6f83f2052a7b6c77f0d651a7e3c0869e8dd31dfc37447018d3e194e3c0867a8c9b06bc34f86a30c9a194c33d8701015a002c22c4f6b8d4e08927b4c0d5044602b47b3cf430d4d3d9607d81628d271a4c3aa86b89ec7052c0348f618d1a3d7e3bf86629ebb088c0898f5b8d523d663c086869eaf1e1c3b24f5581aa3d127a9c03d030601ba7a8c6570d753d3e3c4874d8f061d327a6c0d704453d2e35d80ad0cae1a027a4c24105053d1e08081c89e8b0d2405686c71e871dfc33c4f4181621d7e05983e08cb7196c3af4f3f81b601ba764cec90c6d3b363118ecc9e1f132436bc5c31e1d197e32f86d69e7b0ef449d4f3b89d23ce638b863b0cbb19743bd46619e5219843c24f3780da069279ac6250b7618da799c6230c891b463c186d08cc319843b8863a9e6303042af4f2f8c4618ea796c247005d3cae38984e89e5318bc32246d38f0e1b4a793c5631e4b1c443c187309e4704940f34f218a2604942784f1f82920dfa3b4c7690c411c4e3bb87128d37197434d470f8e1e1c863c387209e3b1c3c38cc7870e313c6e1db836505cd3c6611a808903d1140631a81490a013c5e19b82e49e2b0cd41734f138c82184c788c7850f0e1d62787c63709af158c3ba87770e65133e26780b509ad3c3626c84e69e17007401584189e130dc4783c0ff02693b962038ee49e0b320c2208c789e071acc3bf86c68dbb1dfc36e4f01816a02fc11c4eff80b6038c0c6806e9dfb1bbc77dc7550d253be605d802e9def018425784369deb066428f4ef38972030a778c20b0ab1159e2a085669ddf038c103818304713bb6071805b032e01ba775c1910a3d3ba625584d49dcf0ccc3044ee5895e11c276dc4051db53b8e254855b80c2100c21c45578ab602fc2ab4ee18952135276fc20b0956157276ec05b01ce01ba76dc487094e11c276cc4a9086d3b5e12482e49dab18e42bf8ed38ee61cf63c1873c9da311542964ecf8b463b0a766c6391d97190c764c7711d8f1e1c3c24ec58c5218ea761c249066a0a5a760c53d1d7f137c2934ebd89863ae275dc4c509922d9275cc42b0891) (ReplayFast.packedGroup 6 0x3dc7ba5123864e080c33e5121847a095a88fc3a1024e0dca88ec04501be0c1c04c511b841e0ecc0e051198c56190a88bc2090185445607491138416030a888c32d060a443e12282e4a21b0fbc1f28e54a21733a401b8d308f0b1e143b8510989b614a2883c5bd0b0a44167698638a1f7017487d51038ade160a880c61521ff196c3bc50fd9f5214a287dc0610a1d43e607580dd194943de018847b010119de17a8676a1eb012c09d467780fe19dc7db50f38b460a5a878cff90ce543be7de807ea1db0cdc06150eb81a201a2874c0f301ee3242873c105039143963258664a1c700cc0344f7580aa3dd2870c1f9035a3f1c0a646c38d863eda86fc2f521bb09047db50db816a02cc30350d986a6022c18846c186320d243608fb685a70c6411f82f105a5435e106810102d5435628184b5087933d62578cf49eef07cc7bb814ea1a70ecc78b50d18e521e3c393874b0bce173c30d86408bef037c04c454d8a9a17dc3204661878e1982867c09303d9433653583bf13f1432e1df89eea19315b42bf50c789b213a2862c59b0e5a1cea861c7370f1d2276389878a827f03f40e04139827e007409c485d90ba2272859c5e70c8533d62038438913f15f420fc7390e9d105e20b8021083d226e24484ce912301242458883880a1062434c5410ac9217642e87732165217643488910e9a2174848889a90bb21a444885bd0e0e227c311807700e2220c3a8863710ba1de432d85c70992184c2f185d90916121c67a50bf8e221cf42be861f09cd14be2a5852ea147136438884e690d321a4441487787420dca434c07721661dcc39180730e0e42fc434852d10ee1dc4763874d0e22227c03a84e70c3e430c42e90a3216f188c2338533216e1762861d0b30ee61c1c860c07700e2120a85fc07700e2103c846885ca17b1c1c39850bb82b61442382c7050ba542e61378372a16f178c29d86408ba7179c2e950b588ce14ca859cf2f113d1c163a28704a1631cc42b150af82b6144c28550ad837614d2855c405005d42a62a0852aa14f1dec31d4f2b80e601dc29684db1e561c92852c7730e2213b2851c5d5113542863b9863aa13f12ec2b1509d80ee01d42e9509b8eea3b1284cc2dd0bb5425e0ca81e6a12b1c2c393509380ee01c4846509180ee01d4843508f8eea1d3a846c4c70901422e39290898eea18ea843c56f0ba942161e383ac8a5b136c2964fa5866e0ecc7d246f180ae1bc43768f510cfa003c142508380ee127c33c5081880610da3a3c7470b351aa611186a900fd41fe0248096a0fb082c0758ff29dfb015427c876b1dfa054283dc68d0cdd41e60eb807ea0ef0c741e85075863a41ce34086e307a141c601e8096a0df154c299506d841a04040e0506b820a0d640e0506982fe058a833c1f51f7d41960ff83770295405e1908241202d418e0b1816b0a0a069a830c0fd040a07740e0505f8a66071232ac6550509417604981e8a0b7162c21e470180ea0c8c380505986ee03cc7f686930295415e2548438a0ab1cfc3928526a0a71b8480450518a7a08927e2c18b1f891ace11e8fcd0d660a0a827c4970cf1413620185071db1412e10a81629ed71a347b55049818e00c40345047875607ec0d6504587b6030a821c331042e3fd2820c2171de540fe07f8136a07b177c303503b81f605aa81cc22501021aa633886a88dcf12e480d440188021b9a779c33f1de540de03f8113206b1a2433950338d260a1a7cccf99044940c62018503096a10da810d021022540be23c8418a05b053477d8018a05712a4268502981ba1352813c503086d40962018418a04700b420d50179f22198c35f9016a0431a34342501f89f2054280ec6791ed5406e19f8608a033072c09e501785e60b4a80ac2ef0131404e25b855aa0230104037500f80520592806c0fb02c5402e25b80c2a003161c20e4ff98cce01a27f8c1f1039a00cc7df4fdf8b0e3f6e201841c9faf1b0c0344fcb9ec201a27cec7370ac53e2618d8f81819600e417f8f709efb05cc7b74f739f360a0a056c0d90159193603b864c9ee301c47be4f4b80e23fc25e7c0571e951e1e02b8f728f0703247c44781807e01ba3bfc1f31ee10b4603a82d08eef01dc5e7476f864e3f7a3b6c0591f391dae24e8f808ed307cc800476580c23fe23b0c1f31fad1d5e0f98fca8eab01c47ed406980a601a20d6c07303590a0e02b8282810701c404142d380ea0b4a0d7c073035d06c603981b080ff01c403f445b80ee116a216c05908590a2602b8288850f015c143415180aa05420a6c0550299053e02a814e829701540a5445980ee1162040c07101011d46263847c88bb01dc22e473f8eee1da238ec7770e391bde3bb86f68dab1ddc36a47398eee1cfa383c7830e0d193e3b7864e8d631dbc35846898ede1a2233cc77f0cf119263bf86488dfb1dfc37e47378e721cda394c7390e511c7e39c871e8e2f1ce438b470d8e721c3237dc7390df510063b084008e971d843a847498ec21d22385c7610e151be63b086f88e831d843a046518f0e19423a2c7870e951cb63c387448dcb1b94396472b8e561d5a356c7550d59192e3c0864a8d5f1e0435746218eda1882373c76b0c4119463b2862088031b9c20040198ca20062327c64f0031192e32580188c93192400c4fbf819e014c7df5009875607ec19183d09fdb015c7f64f6f81ee)) (q (ReplayFast.packedGroup 6 0x2fec60380510f321eac4449197181e46f424a84411b1e47a48f586810cae0ffc21282bb180a0ad4600879900a20e641cf8349105a203c127825302850ffe3cc83fea3d7016c06b80d917fe0fbc60251e980ba016c5fd81ff03e630241f28bfe87ff016c6038d8f00be300c02e8bfb00a20ffa6c7c05b00be300c18d82bb1809304e2ca832907ff19f4376842d002a0ffc1fe8f9506f218dc3288770912b016c6c78c128b2f02ec057805b099222542cb91e189aa303a3d7c7b31e6a18f43d785af2335475e02f805b18a647246264597817602bc44a84d50b2d1bee37d877a8b2f132402d8c8300b613248e48c688b270c6c028867b0d02464c3258f510b2e164c07c82830ca2050c3b886370f653486298855c912b475c44a91c91a411e0e03987829a4334842d784c923b247828f3c6ff0d6947961938fe0a3c3348444a91d7099202ec05784d5056a380415d8e5d23c2478e1d287b2a3c3017c713831b00ba360c05b80af02da05cc6ee82390396078c7c08cf29a4322548eb84c9017602bc0308d212392135474c4d21a3ae22548e48445017602bc26484d51d59225626480bb015e2254690844523bb13546a24d21899202ec057806109aa34ea44ad1d70992465c69091dd112a345615a8d14912b16bc8ef805f1a3600d402e831b23c247641cf8894a3c3034417783490d960fcc3338d0d234a01a28eec05f1a3615ec20785871a2a00d411e91dd05de096435886cb0576349c068831b069147762d780af0036026465291dd05fe477e15d8d26a3bb1fdc8ecc4d70c7934868cb8d4300be346c02e8cfd004e006c012851f0a2a3bd420e900102da13cc686857b1a2a033c0f980351f9a08f433186650d1a1abc15d814f0ec20964693837701ee0bbc1788d371a0e434c69051d7899202ec05791d709aa34b28ebd1d723b2471e0c891c6a3b3132405d80af23b1476e26a8e6ea3af01748eb816d238e35b40b98dcca3af132405d80af23ae476626a8e7aa3af47648eb91c6a3b313bc28a51d78992017c02e80270046006c01284f30a26475c22291971c2635ac6e58e7f019e07cc20e90010af637c401a8fcd047a198c332868d0d5e1d840a7825b01ee0dd41bb836b1b420da41d88e64a003009c00d9000a3af01848cb8e6ea06b075c81a4d8f817602dc2af4cb99972363c0e98cc09973075c0e68cb8a3ab197478650e380c201746a681711a15347e28984f0814f15ec2798061014e347c17790e300c2198c332868d0d5e0534002801301e609646894d1f80c2347c33190e39f9a438c6894d1f80c20144012868d029a053c00680f301ee0ddc33c8d051a6a0c848698d1e814f06640308023004a029c0ff81f903e637546da8d8f0d660dd41d883a106d1474e3118640a3a3119c2ec51cf86ee0c9c7bb46598cb210b28e6c23d2325472e289855ea39306548e3c4ef0a3d47161fd8458a38707e489248958fee206412a8894a06b020481a81148f2b016c03880770f2a2fd42458c66a3833dd43cb85130f2146fe264882ca37b018402d8c150882302a8ddc06100ba016c615844118493426030805b188a110461e465380ba016c6844143828a050c32951b9821e13b28dbc06100ba110c6bc81731bb10a067e68663050219e28dac06100ba14328d9c0bb015e13547554d0999f23424603805d00b646c60b78c209a13017467c805b187533e6684817302ea33e2684cd0902e2352a8d7c2890d2605428d6cc2702de303a8d5c1711ad546a63228f9d9f3a1e3a8d3c1bb03cd46960b9817519f91a1e3438068a347115424051a199fa05cc607519f80c2017402d8d6718ca05cc6e3519d80ba016c6b58c6902e6372a8cdc06100be16a28ccd1692161465e05d80af09a93c7626c91971e3a14028cbc10f218d46562eb85a4a0ef07d483b519386362f3a8c8c10501fe079a8c7c23d231b0ca4142518b896e10e28c4c5fd0b493f9e19d8fe6a30f122c352c40508e119de18f80cb0cf90b461d582f505a206b400280130ced0b4635286a30d8a19d4168800700fd461629281b08cef0c6433b518383f203dc0a8518180aa0804340517f81ba077c04a517d815e1014026802e82f705ec0b2517b86420a228bcc04d083545de0ff8150a2eb117c837498f8e961c9a47ed17511fa22c4087898e91fb042c08888fca2eb23544a7810d150145ce3b9873d0af945c62b7857ca2df14cc67a8510a2db17042be516b8a8245ac30f861d0b9e3d3c320516b8a8243448af51698b7e42fa8b3c61f0b0545960f481e7008a02628b1c70d0e85220e2c4804f11054586230848e913f179c2b7889f0b9d457e2a08526a2bb15bc39d87450b9d456e2f285730b9d45660498310a2af012404d5155868618528a9ce071c22173470d475d8e721d728a8c6d106dd453e133830ca29b099c1b9514b898a184a8a4cd671842110c6b551479d8e190a310c621228b1c5c27351438bc6190a681cd091a06073c64e5141878e3b3289fc56f0afd44f622a8526a277136c2744f1f8c6a3c7a89cc65b0c251df6314877c8cbf197c1bf477d86fe18ec32fc65f0ef919261208648a26f1c5c3bd8ec4a26b15042944cbb83ae073465d51338e7e1e2a898c049013144be30d861f09fd44b639187310ac944ae03a83190d011bae24d83fb085a1bac22e512980ae08f43245127893e0fec2ca842ca24b) (ReplayFast.packedGroup 6 0xffc5fd8bff1d3e303a1ffc05f00ba110c67e8d1b225e477a13fc18f0a3a029c29d806100ba1442032c015031e47241ff80ad014e017403284f9232e33f2032c3ff014e02b4250801500be017426684450aa2465c67e8d1b04021604652848b1a820fec15d8d2700ee0c6c068844500a2449433e816d00ca1bb42c9842d002609fc7ca4581a32e11e48ef80c70062017c68d80510b2e34522a8c0bb015e4772266c05b017602bc8f043ff814e02b42508015031e017402d844308822fec60a84f907fe103c26685611dea2ffa266c05b0b02161c60084cd0aa11606038807717e2122c606455180b6017c601823d1b1e01745fd820100a21a0c3728551179e02ec05c805b0b1617b43048c1687ff02b422180150882016c60a8d8f014e01745fd84f90402017c60184a1099a171c2c582b50de23004216823d00222f3a056c015031e029c03091970b0234ec056856107fd02b6030805b1816111c69f879700ba33ec100849701a6017c68c8051015a197433e8f9b0dd2171c2c582b5050a08f468946e98b0e344c11e877f0506342c1bb83e51a6902b6030805b1816111c69f8797092e017467d80270036304c68580ad0836161c3cc877f1a2502b6030853b015a32842458532815b018402e8cfb00b6302c0b987970402014403880ad0dd1304e290806100b6302c2238d3f0f2e017467d8201092e034c028819918261a0c372854f09e61472682c23d0505304e0578061003601c403b8073194234e468281df112b122c04b479780be018468c831b0dd30aec692465d8176018403880771942461c69c4581802a47240c744258bda1662140c6fb089100568cb818f00c2016c00a84ef04a7301c69484431a59005602d818f014e017c02e805104a612842128d2d18d235ac7098445040213e473f90011dd637c48ce8dcb006a033c03486630dd21a340a78761001a0054140842c884b029c129805b031e110c2208c071dd630ec06b856100b63bac61d805d184213e410080270036106423c87950942016c02e8c2100be3134028851f111205b4609889484a7063c05380611a5239bc7758dc70ac2016c0308c65233e094c6e343f18cba139a0c7c0a70a7643ec02f805d00b60fc48cb88531a7a063c21284a11a6e31846418c2918a6036418d84f90f2e0ad48c08c4b1ea208f4141837718e60f94750442580c2016c63c418f90a6109403084e30b02017474c8e591af2125c18d82b51bfa063c6ec85610f321dfa212c8530a7643ec02f805d0942302422284431c4e360c72e82b5040213e4068912f1c021e5c0b68065047a464c2128592a25f1284028820109f21e5c892c0d1063619e47ba8663000a01a2872d0ff1f5534f603090e51a7a110c6a150e580b630421f8c0bb015e0fc426a885380c2214c80cce711f07110c73d4d37981234da750c53b21f6017402d8c43190630a474fc56109f221c243ec343057634dc604887c9a6f018402d8f051915302622184451d5930161208bce97fb0c847c1475581a2018402f8de5199600d417f90f10ea921f603084e305763962433c1ff1fc11e163c28faa90a7016c63545bb8d5e1b222cbc31b047a0bfc7a58083085219cc7cd828484a7009c00d841d0af6033c030805f00ba008c22184471ace39d470781f3200237bc01a823d1f9a199433486af0d5a096c112836b2031050e6e584431b8d029e2cb8889028622042dd88530c4a18dc3b98711014e13bc27688668287214c0a1859711121e6405380bb015e018402f805d00b60144129887d0b5e472427791d718421454775851f09e630ec0b684d50b5a31a426685e3092a22568e78ecd111921f6129888900b647242e18c6c84a702ec0578443088a094c8e484d51cfd094e013801b09de094a429c143017602dc4298443236a157c8d94853817602dc02d8c89236a157a407d0a50c79050e2cb8889014e018402d8143101e214c277840f0b0221f42e08e9f18f239c415a8dfd057639640c791b70e31063e05b80af00c2063c11c81cb03c63e246774853897602ec05c806100b6009c00d841d10a631e473884e30b8a0aec72c860f0c123a82429c027003610743cc806100be017402d8051239214547758c65233e383c6b384f31b8e034c22381f31cea40046f78fcd0cc617143468881029e1304140480f814e465c0308e6f23923a6238cc3a50f55050e05d80af09a2009c00d841909de106c429806100b631e40a184e28b03018402f8e2289c73a642238e9e828716bc2e28881098a189431c87790cb6184c2f6888c814f165c0308143232e34ec05384c510a5029e0a1806100b6302c694805d19f6165c05387ab02e60ffe1f98d0a814f165c0a1806100b6302c8cb8d3b088e34a4444879901a6017c68c805102da029c68f840f10e20ffc43e40a782da018402d8c0b088e34fc69e80d300ba33ec02f8d19004e006c28a9001083a130405343ff8c4e18dc3b987710e7a1c6489784ff0b0213842718035047a43947e641438286165c8cb844300be017467e8d2d1a360e943d581731a1a0f941cc8d3706ee20b2129c5c50839093e7b087608287016c05d80af028646f48f041438b2e016c44a81430f3205b4279805f180601745fd8c07017202dc0288d8f232e303c24a8d1f18223bd45ff81f301ae473c7bb912518120dd45fe83b107c1050e279805b00ba))) (q (q (ReplayFast.packedGroup 6 0x358429083a7230e0b946ba82ef09263d1212dc2ff00fd042627d801504520fbc030919707fe0664019805d0aee034c03486630d1a096c0848d6301e64194886425b80c2465c1ff82b507de00cc02f8e0b00ba018402f8d5b01a606643c8805100d2198c1f28e1d063a07fc33c84bd09261e9c3aa848b1c3d04263d987910b5e00cc030805d06363e4433186650d1a3db435782b50d6618a431b87790e920f94372823d050a04246b980f3225215d4307859882133db418d823d050a1e44030805d06ee183c2cc85750ada44a412c825b01ea0bfc0848d491962077c3ce46e580c201746aa8df901e64192359c3990f4515de00a84fb045201848cb83ff03321ecc2d783ef00be388472b84490636034437c8779056a18dc6fd86290d650ffe1f783ff02e20f941ff806100be15dc7128e9b1cb63a4418d80d310cd15de030805f088e388472b8e8d0636034443343ff80c201746bb84471af90de6068806100be01746bc8e231d1e0c6c433427f855a1622114c4fb002a01841148dc704fe370c1ff83790aee018405d80af088e13446eb437980c20de42bbc2bb1bb50ffe030805d1a9a03cc08390e30066009c00d8cc1018e0ffc2bb8673010211e41568db51f9a19947ac81150d87139420c457780c23304063810721c62fea1ffc0611982031c02e8d4d00be36ec08390e30066072c65c83ff1baa115e0ff91e487ff008c05b81c1074e018488d8dbf07fe0be41568db487ff017c0308dbb04820c840638fd71f6d09fe00a806100ba08a46a680f300be36ec08384fb21c602dc0118f910636198c35f868d20ca375413f81cb07fe330465c911b038236fc1d390de87ff005427d822900c209fc0e5810721c6017c6dd8f910cd6195c18d80d1015e006c04a82ef06910de6223848d1bad09fe030805d1a9a03cc08390e300be36ec7c886630d1a41946ea86650d5e3d6433880d100660454272827f1bae0184013801b083211e42468081198109fe02f80611b7603440578027003600942238ddb2002106420e8db508f215ec11e808104b2330417782f1012a36fc86981e68453005427d806100be01740678175232e0de41ff827f03e6356c6bb8d6309923e4433486ad045109fe27d801502ea00cc030805f00ba09fc7108d771cae03cc7c886630cca1a347ac8761022a13cc27285151d3109fe27d801502ea033c01984c904fd0ffe1bc84fb019e0054019806100ba115c264857707fe359a2bbc457099213ec2238379002a033c01983ff00c2017415d8d7c89c307cc7df445786f2465c27d801500c239bc02e80611aee03cc0ba80cf006621f403486630cca1a347ac8761022a13cc272851486f3465c27d801502ea033c05b80af00c2017c02e80230036072c0eb81cd06f238846bb8ced1b5a07cc04a81c105de0e9c22b8f8d060e37ec7208fcd047a0c843614457804602dc0e083a700ba01846bb805f1c42395c6188f911fc2198c74686bf223643747204379802a075c0e584fb02ea033c03080af00be017400d844718260de46b38d5b196235f404a82ef0576358c6188f91080319ac32b834886f3008c0e580b7002a13ec2238c130382075c03080af00be006c1bc8e0f1996389404b80950576122c7058e1f00ee124c20086e90766379470e831d0efd100615d82b5061d0de60f9801501e6072c01184fb088e304c0eb8175019e00cc0308051112a338c67882bb19ba30c47c887571fc2198c332837919d61a3488d876119a601d480b86e50cf2138422b85770801225627d8015015e006c04b8095112a3e341838c03088e018462d848b0576305c6ff8e4300ee303262dc4930916305e03082bb1d2d225660b80af0036225260bcc31016e008c0f981c102ea033c0308c5b0982305a62dc07500ee38fc1d98fe11d1530c6030802306360c9c1908e55223638ba60bc1f302ea033c01980511ebd304e0e681cb02ea033c03080af00be0174028801b197236546ce8d491b5e025c0f9848b1b560aec03b84931b363e4418d8f42981b0c843bf43ff83e60ffa605c4ff0e3e429a601d19709f600540ba810700c2017402d8e6f180306745ffc4c90f552fee0198ff897ef3ef47c8479786520c8472244fb80b6018402e8c25002a319427d83f3187a07cc079816f029a1a44355919718ee035c26482250396075c5fb80d700b6018402e8c2503e603cc0b7814d1df6017c62880af00a2006c04a82ef0f2e316c18384c90982317c3cc831b0cfd1e5e06b805b00c2017461281f301e605bc0a686910d561a3c7c5805f18a202dc0118075064209047ba8fb7097e0e9c11281c1039a30c232ec1d70cb91ba6057801b06120252372c0750482192a32ec0c90101164e0eb90388b0300dc064903489f702ec05784d500b6018463b8c650b0201746128c79033230f432e856109f6164c444465d80c2016c27980bb016e157c63d45938b8618dc37d844a8b0313cc02d80610a3a31e22a8c59106360354378842d0022005c8c9454fa1fe184a266c3770ead0ffe0b9827f9f3201a20c7c66300d102b617f8082814f1de431e40658a9e1b9434b4015831e02ec0578027003602b4032841909de00540538443088a13446a240a780b6009c00d841909de02ec05791bd09a2303a00ac18f004e006c032841909de02b400a80a7017602bc02e805b04fe05b4289819909a2) (ReplayFast.packedGroup 6 0x1b9602d80db1de51b1611e832705051ace06d90708d6300fc07d817d026d04fe108813e8d5f2ac41dc8b3a8d53188c76486408cab100c76c46538b3a462a325c2491e29180e06390ef00d118062588d208b2f11942ec44bd806643aa12cc0fb070e41a2084c243052d02ee30080c10c0502e616e830e816f15b486485ed2189019e7e381b080a3012404a403b808601ba013c6250ada45cc31c401b8b2a463200ac05d00b600ec0848067002a006c1f98c18803702ec05784d5088601741f98d4e802b017401d810900ce005402f80b90066110c2228175003611e401391971aba361c65982bb0cba2fdc6b24027803602ec05784d508f205d406784450886017405d80b700be01446ae8d8709160aec6c08d6500ee126c1fd831b1f22198c37e867908b207dc290855d1b09006e0ba80cf088a110c019805d017602bc02f8027003613446ae8d87083615ec2c382bb1aae359411e8fcd0cca19c4357825b04b2405465940b980b600ec02e805f183a04240339197184e46ec15d8c1f09921e6406b8495017602e43078c2d07ce0ad46118609183607d42c591cc84b7075c12d422983be025a0cfc4db09cd00ee01d8109002a067c1148171017602bc02d83f30c9508a625e819f00761eac3d782290ef5067e2cb801502de067c25e87af0ef61cdc28e803b00c201742b1853b0a21165e00a816f097a1eaa01dc4bd002a00ec0b78bfe8b2707641124575806e164a01dc067088612f40cf80150212016c2cb83f31a122fcc15d851f1872036432a848b081e30fc03b83fb0aea019c221805b00be30dc18d81091a120054079803b0ca5195602d805f186e0c6c05780270036106c04c857b0b0e0bbc61a803b047a096435886cb0691194e02d805f186e01442e3858b056a194c61a4597802a019c08484bd006e195423c80cd08860fcc68482bb056a016c61c805f186e01e40288c35062a165a32ac0670212110c1f9801b004e106c03c805b1a12161c15d8c35062a30e417f87e909861f722cbc2ff0f3e08f418d80ad0b2e19cc0a28f728ca708f432a464b89aa31022ccc5210ab109fe15d827e8aef14c40e14575856a30d227dc1f301aa3dd225ec3a50211109e7db86c52255108e06486a887ff01c403b8ccc87e31ab411141ad8c7a136c1f8419f833e06b400a817123c604220cfc0bb015e13540cf4379843615aa0cfc015035a05c4033844508860424030805d033e143c29d91d90e31067e03381ad088634dc2228015020e009c00d819f085613e427e86370ef613c439b841d0ac61714440419f802a06b40b88067088a110c083805d00b621c43d4863d033e1dec10d82298e6e15aa0d6c1ad0452465c02d8015020e01740cf8bff190508a60848067232e005407981ad00b6320c24a805f00b6314c02883ef07ca3184639831b01b20ddc0ff86cf0f220e6c3c941ad80b600540b78c4307e6042600a810900b6019c02e81ad1842110c8cb91aa835b016c084801502e2465c634805f00b6042400a8171189a041c329805d07da0e5c6318377237d042602d8109002a017461080f3232e214c6348067092a08a410084f906f231741fa81ac86f3016c02e8c2100be3134013801b063603647ba91c1205e1e52114c10900b6019c8cb8c690882017c02e84c911120de44168397078a08a21bcc88900b60174610805f189a0ddc114c785111906b6084805b232e31a400a805d020e3002084c1ad019e03440638067088608a47258cdb02123702114c0bb015e135403081ad019e0fd40a141ad802a00cc03486630d1a019c221801500be01740d691971ad6384c079906507da39920d6c22900b60054083805d033a1e44331868d0cca019c221803300be01446e58d6b1c261da40f980f3029a108c21381ad0c9508a602d8015020e01740ce86650ce2019c2218033017602bc26887ab08f212341bc82290a76135c3d743799a961974657422980b60054083805d033a1e44331868d00ce03cc1148dcf04fb080427c814c8453005407986630d1a1994019806700be01443b0876903e6108c27c84270c96385c0d6c27d0cf1019e27d806100ce02ec05781ad1cea111c8ed41ad89f6019c030801500ba359c0b891971cde034c079805f1c1e016c0288025035a39cc100849706f208a4724831b1f22198c33c807500e201cc71a8ce31b3a0b0418490d28453019c27d801500ba01846b3817101e608a48cb8e6f01a606b47398201092e0fa41bcc05d00c2359c02f8e0f00a20e5c731832706ee1e4c36741ad80ce0184114805d1ace465c737805f1c1e13240d68379078a0ddc1cb882c86f3018472483e91cc506b627d801500ba01840338d6702e206b48cb8e6f09921eac02f80bb016e016c1a182c1239640020d6c4fb00c2019c8cb901880cf08a403083ef00ce39640338229002a13ec0d6817107ca0de20d6c06100ba35e2084c0bb2051019e00a84fb04520fbc030805d0332465c1ff82b5021205c40338d771ac635541f28d730aea32c425e81ad03be03d46a4457580ba018402f81711ab6066401980af00a201c417f8f890396042c80191211af61ac424b9122835b0174030805f1ab60c6c8cb8d770332014425e81df035a3524351807303f6130433f44bd816e02bc11c41ad80ba018402f8d5b063602ec05c8051004a072c0ef8d4900e607ec82381af035a)) (q (ReplayFast.packedGroup 6 0x181a871d06914b143865458aa30a7a2a5a545c5450a822a2a862c5c3218a43748708aa314f6274460e84c708aa1dcc383879d06021202870c5e71f561aa43bc85410cb629bc86fc4c30c25437657f8abd1f622a7a862ca7115522ab42f38fab0a9f13142a7452788aa149a85cc20903cd34ce55d8aa114f2115469950a7816a1562850ca291f76287a845c5611cb941e61b2871885cf0cb41735071859a0eda7adc6270c522b7a112c1151eb608923cfc79f1d4342b40dd853909623a82834c6291e1d418e4f184c7206b179c31790689deb179c26390349d43103c4334e5b8bce474a3d1c45518011e7e750879f1cb63bd420783bf1456281426384550b861e8c23e50598b8618f281cc53d1aea3b02750c79f20b2418c750840f077e40e2834cf9d0c81418e77990598f3e38ec2f39000a07711f485e8562a073300422a8a029c8b18741e285d10a520b3472250359f3a474a753c4c31d4d3c560928f149d1f0a542e285a69caf188c2a086d68f3f395c7478efd0f3e40be1df8a328f3f103c1df89ff0bce115426285c308fa1e7c3095029a2023eaa80cc5ed0b6e184a80bc5a90b4e405625b84369e3702f410b8f1aa00313242e18fbd8a9e3eaa2a6c2cd1f79149e26f854b21a2149a213c5e70c5e3eac76687730ef21dc41e683cf0e9a196c76385d30b9e1854309854d0af203642134d9b89be366a7fcc21b03cd3fc6392871d0a013f9e27f871d0e492bfe311862915fd3d9e18f8f449c770efc5138fb31485376e7b38ddb12a536f671b8dbd0ac238ea6cac5411b293f8615185aa9faf152c2a08ba89c7f38fc4e54fc78786255a7dec3c5076d3ede2a58ba49f331e444aa4f9189e210148bc4f8b877e24c27bbc2610b11382e2f98e0b1e9e4462504c3bf1411135e26b8faa9ee744148b84f71a2e245143a14de5878237927b3c3bf078224fa78ac23303d93c161e083c313a13bf61df8a309deb0efc5214ef3877e290276bc943077e255a76ac5f30c561902764d0890e1211f2750c3bf14513a7e1df8a389d2f1d9c8504e8f877e288a746c63b1d171dcc39e8e1e944b0efc5124e7385ee421a72dc3bf1489395e1df8a349cab0efc5154a2193ca28840a488ca9c8b06a41db4e43821a23724a4c9c3078625226eacdd50e8539062a286409c7f0f0c4a84e2f8786253a396c72d0ee138962b686251da9194631986509c4329041df8aba9c3f17048b845838906458c2c14e1d877e2502705c5730be6173a6ffc3bf126537ee3a787530e721c348818303090537e64a983bf127d37961df893a9bb70f0c4e64dd9808e025a6eac71709d931ee85f8c7a9b8f0b2c35983149b8706fc29a4dc1878226026dfc407095e11ca6ddc26b061d36d604883109b5f0f041dc87bc9b5b0ee44bd4dab89e2101408e802e9b37152c2934d958a8a2e726c7c623211136161cc83969b031d3c39c91709afb13242b54d7b805200ac17680c108ed35e611990ce9aef0ee45994d758e4642c26b9c02b004204ea6b3c029039135960498c5a9ac709346714d61821e3cea699cd331555357611580c29ab7186c31b4d57836607a26aac3bd12953526311908b1a1533062db8d2119821e2a6a0c5c30c6d34f67d88aa89a7316f430a4d378966181a69ac3c1136d34ce5508c01157d34a63a68d278eb6184a692c4c90c25316e1a78c5a9a4318ac2f686409a370f044d84d19878226e268ac2c9060a0b1a689cd330c1e34b25c8c5ed17212dde2a0854516ed22e6088810f1171342e26d915e8e330d9c01746e98e321ba2387d15f0e1e139a684d0bf0ee533f62a0878499f7013c20e4cf197b615045e64ced863a304a675c7210e5d1e663cc81a4972717945c94c278bce16f43544c1b984e306a671c34f062933762e2858899b7179c7664cd38ade1d9a666c5d30bce332e3a5878d0c8533063ba8faa997317b488c4cb3840a030a4c6c3c1131932c602a8f7698f71dcc7d5441f883e15fa63cc4c90f3931ce135858898bf1dcc31b4c5d869e0fda62dc26b062930fe2df91709873092419a82ec986f09a418a435186a20c52618cc31186b0f041dc8972986329841de894c985b30b41dc83c112d930b64a483bd14b9309e1e083b912f1308e19c86069843188c3148a58983f3eac60ecec514b1306e53383bd12a50b4618e82d08cc318bc3304c19809e3d9a60bc21520c51c060fd87009827032c7b840b78b6202da013c5b3004d096e06a825a8aeb03242ba44258c56109233bc0710ced303602b91229813080477e4c0383fe4162056c039015930062f3916a97ff07f48c24bfb8416157a5fbc0f721c12fce01b90788a5f137c297489582ea3fc23bbc49b0eed1db6192876c8ed701643b54601842218022bbc2110aed197601b865c82f7081c0bd488d84263f9a444c5b12191220619e90f290fb0e7c85c4853866a3b5a3f4c7e910a60262438c04704f1219e202847290a7007c01082e7018211ca416c1bb0a6d1fa605980b505ce00b423947dd89721ece19c80c28f5f131c2b147ab87720efc3ed47a987821f323d3c7090e721c4c27684e706da459a3d1c63d0eea1c223cfc70d0ec51e7630c90ff0c791e660b4903b034d1e5625c82170ab91e4e120917a8f230f041e189ce8ed318c4313862d17d91d562df85b90b862f8238cc4e31e091ba664584e39812138a301c0310c05) (q (ReplayFast.packedGroup 6 0x102401750e38baa438a739c56f0b7a175460f8aa314b21dcc314874d0ece451c2918e72a14327148f989d0983b03d47e0454d8a020d7c60e81bb0a721144856853b0ade0efc2a691f113c9307685681bb0a72114429d856f06be0d642a691ef183940ee61389e48a9b188c2a6863a94073b142a6c7730ee21d3476390870a9a3cca3fbc7670ee616f431b45018fee14041af83bf13c628a452285410c5e20662f384c90b7e3c4a3fbc359139e2afc2f385bf083d140628082f706be0d641b38365215a06ec29c853b0aaa154c8fc812f1032114429d83bf0fee00bc231903b14052066228856f14ae2afc40c903b14f1140617b856f06be46fc8fd89e3143e28a431a853d09be1d9c39f871b0e4a14048508faf119147ee1ac835f0ade0bdc8df83bf14ae2a5431a8aa10a7a137c3b3873f0e361c942808fbb11b63ebe0d481251f5d47e60f5848b10cd17562f385d4a3ef3c8446e51f59d8a0d7c52a51f38a82309a8f8cec523df1dcc39e916ca3db0c748f5c0d91e893a2e7458faa941328247d351e18b7a3eaa17dc2fb1451477e12f826d005d0bde03d82f720e328e41ac8dfa85ef0bdc78dca3306b2477a17bd1e105ee2914520856f06be278c78d8a2909b6478c8f54f1b948215bc52281bb237e42b429c853b1e36154c22890710fee0f141ec8f2901861e2478c82350e0e280c0f480790905478e317873e85ef47841ac835f23c60efc55d8a570ade18bc17b8aa109b61cfc8f5c7250e9e1e2c32342f7957615bc0dd91bf215a14e429d8f1b0aa6114440c82f714f1206640c8f1901860f64838d0711e9d47a6388819ea3c70efc55f4fa98a8244d47d48f28a3c3284c1ac91e09e9f179c5188f4f0ba137ee1df8ab08bab16f420f42fb877e2a82053c741014d0bde6fd85d505ee0bea20fc41f0eb61cf43a6913f05ee47026c0cd8123813b4e769863ca3c30efc54351df877e2aaa8eec3bf14fd3a5e3148e968bf317e42b251478c6e3b4e769913ea12b425423e4759877e2a922c1d1470eb10bee17d8582a3b728d41df8aaca3b31c8c29451d7811e07b28ddc1bb08c646ec83c51cf8352079a8e5c7390e6528965128a9aa25b28ec1df8ab29517285c1df8a8a9d8344b4760503b898640ea722c61d0a51191e2a0856f0bce191c7228640883f15bc30a82f305fa107c8e051c98b7e349250bc541142d24162a085451209332e66591c18ade17428dfc1bb215a14e478d9120a37b118c83c51bb8242023c0f551b78eba18628ccc4c9233146d62df8f70a36745a469351ab896215628cfc52d131e173a805c061201546760dd8538a17b42f423e518d88aa11f28c2c10709d944de29e85649fe3137c29e8ff11f7544ae285850d096a1572882c4c508f943ee0f381e9008a04ea858c0b50abd01ee1ac807a9d973b2c31d509b86020bf46625097817e1342844c7630ac5418e2f39028a06b13242b1502f89863fe6793819e9deb1c94389819e8ec71cdc3b14d8fa302275602481ea8333066484b470fa2a21e2203dc07b220a27543878aab14f2131c55d8abf215a14ec1af903514ad1c3e387807b220a2754856853b06be363c5268a7b14b2131c31486d69b1f0d7c53b8aff23091c3e387878b0eea27541af8ec5149d1c3e03d89d5155242b43878aac93ab441403d835f215a14ec4ea902f077e29045019063148928c62f3862f0c81275603d90ad0a760d7c8828a31077e28044ea86290c761dc43bd8ec70e6e396c2b184c7140927564ea8ef513c9280657f9185140135263118f0e946301ec856853b077e28d45188a4d9cb628266c7878a8f3f12c4239470f8a76396a30fd01921fe3cd22fcc1a91ff11376087913a851f0a3c2d444538a76474a211c3a5034d01ee88284230f3e0d7c387807b14f22a1c5508abb09b6352203dc423220a1e7c1af870f2112282452689c5153e2a8c53784c3101644dc27384ed1e1a187c26e909b08a618a431d87730ef61c1c3a68737090a158c2b5807b05f615242e885f90c7e1df40b78f74a13711f484d8708941344ac26d84c31412067c22a871121f642c2895ca4914f618a47d85089884644143cf835f0e1e29b453e8a851386130c22a912b0c3e42243b987070e9a120417d85d4a2572a1422a8ec9151142267628a4a9d9315046ba915e8e1f293c5558a7f0e1e2a62211c35f220a108a504c4c31411352626184551413139c23e870b0e291c3e3148f3888471e7c0e58a0922560efc2118a291482280c52284db08aa1c3a211c3bf1a92276c4fe8a2b0c52130c31d87730ef61c1c3888737090a13b42b1856b006e043c2a484229a930efc6a4918d13ca290c31484c308aa3b226a4c4db077e27545028a010c5235242a090890c761e2c3b986410b961d9a895c79f14120efc5198a351446188c79ccf39033d28268958a09077e28544fd8a13231b188c2a0918589861b5a8c0c1e703d6037404c517b898e45ce2f38612a2d7007c0168418a26b136c89a5167802a030a8a2c62f0c8544be2649018a2570efc50551298c520df2891c59523254486258855ea233104c2059078a21b017483c5105882643162058f1d802a41e2750c5451e392bee31186290c4a2bea699c3bf11951e7e1ac8ea10f3e103c699835f218943ee55e8541153d43ce7dd853d1ae943be2b985e50ba133ae2b18ceb0a5543ae2d485a50526) (ReplayFast.packedGroup 6 0x3b1c3bc865b0c26474c3a08d38a49b179c2bf524b85de188c3e387c5049a099c89f894d134e0ee44b9909906be178c4b0861323a6190c69c8203079a1d02924c9a9249217044d152498b5e1624923c26b04de49169228938a3c3478492389a91f5616f42c489a2a48f16bc7d589a8a4830ee44a651e1a48224e48f089a304de49161df894ca3c347844d4524399723e3c4445241935249048f089a2a48309ac4d48fab0b5e1622911c39b04660fda3a0c0d9092e3d122bfc56f0e821d2c911857e9a5334a42e7523f809e42aa779c1251e423bca91ed1d51e5d13ae1b684eaa4773c94273523985c20b5403d5237840a07027f9c0e700b6085c7f9523581ea07c40d742e98bb20ba280fc201203d48ce2eb8c22a36713248d9522980ba016c91452319c2a0ddc733522f88a21762916c51d09e148ae2eb8472a45308cc092819ca44f43fc31c52259c1e13e470b4c4582e205bc6225223a3820934166830e816f18ac05b425b806e096a910c16f24411b9610b86e4815b032c0564bf381922fca0bdc0fb02f51b3e02a86cea0eb07d483a4f858b2a449c7c28286a44307cc621521f8d7219a403480070509470e03991c2a43b0d4c1a580c2826f0134785813694ab2b241dc8a54a437178c3095219809a106290bc0eb1f4548561268584a22b0ccc88a52139a5e31ac0b88d6ca4230c54189834b05d9483e0438350a41b02f405f8606a417176c42985aca41339346f98ce71f123852903ceb71d3a111464452058112123a901c0db0131480677681ec85a3032c16851ff8d3e19920cac19503260b228fec5330a7241bc10880c2a363129c2684ef584c61622730c205039138c60f681e901fa43d2702c04d02752dde7eb8b77177d2ec677c802e8ed31da45d84deb94fe067c54c427784ee41c267ccef51a15301e67c8c3b2362301a6f3c42b176d359e6b382e499bf38e472682f519cd33560e481e8998b33147188cdf05f237aa662ccc505e20bfc66a4cc5998a0bd46f34cf79c0a33dc17f8e60a3f712ac2af51f9837214d28fbc32d0666176a8fac32d05c9425e0589096a3e737cc67382ff1c99422e10681649b8b422c6e251f1841a04040b14d51841e07223accba10eb22eca687c3bf077227ba67fc3bb07722742614c3b9165530466148d0f182205cc67f4c4381e60532614cc43185205d46a84c4382de05c462150a7866e0bb260ec0b1214d0c8e1918c1ca3d7448429c4c1d8756307286ed0dd148947260e481e6a37f11bc2ec4143828630ea8dece6723773a0c31f8e869df306e477c879f8f3e14e277cc5330a6a11cc0dc8ef8a33706d429a51259ada31ac7268e150eae373232fc6230cbe3cba87ecb350a8a2c8a871c40320e11c0607a8700a1bb2fbc1678b449e373c6c73e50bb8882111c63250a1833e288a838c35b06ba00ba822c3612089412e825819d02b20722825c155033941161b1802ea07712ac2684ecb8c463b2a79cc05722493cce261856a96ef15145d0490796ee241a5bec53d16f93bce2ab8ef30abd3c6e740863f1cc93bf609883729de706d411581e69d2f00bc08e84f09ce707b40f5822b0391395629d86a89c77056410c4b7f8126123a5bcc15b072d244e0918372921b147c85d8514920f2de42a58b7e920b2414486854b120d242e489853d121535760b085108dab1b543c545238c46148a693c2311ab9309e2a0902e983f021c0f44bb18c4a2ec2387c70f0c852dee16e85db183e2dec16e85df0bb612cc049841322b2119418990791dce161c8cd4c1f944e06ec29a83b7002a41025bdc2dd0bbe176c521c4b30d4928de1ec9044946b06cc1db4a27810e0d4c1884a118bce3c4a501d1f7152d2806286904b0a11263e20881bb131d180e17f8602931f46f429c47f3880610ea3f4c56f0b9d1f9e164901105851d6622a8b528c8f2bec31b454d877e2a222a1c1491ad914fe39e8d268a4718b43178ae28a0318b42a584df21fa1902213c4db09be2dea17bc98f1da101ee17b807b084e28b41ac8758884f01ec17b8427146e0d641df8aae884f148c03d8359084e0bdc280452380f60d6421382f7215a14ec526912c8a03289489685411499109e03d907105ef0d6417b84271dfa2aa2213c5010a860bdc1af83a70a7e0efc3f389dd144628d42b78e970b7a309c29184268a7f140429f85428a0314042a1c2f71e3514fe17b835f037642b429c853b08a20efc4ee8a031469140617b8359138e175455642f78a020bdc29f85431c760d7c0dd8539215a12c48fc812f0a760d9c1b283bf0fe62804231802e8a8714fc2808ef28a7f14041af8359157643741ac85011576205c17b836706ca06ec8df90ad0a72154c22891f9025e47d4017877308c61c1c3a88a7685ef0d7c17b850115fe14fc2a183bf144e3ce450845438a020bdc29f90ad0a7606ec29c835f15fe0d641b383bf14861fcc31d87710ef63b1c39b8f330aca0f1410d83b721f607a48dd87e88a7f0d642808a8505ee0d7c2de8d09183d14061af85010a9a39cc1df86471caa27943148ec50ef21dec32d87370ffa1fec2de84c91e1e47243ce856b0a8614fc4edc5eb1ea9191e32389db0a8240ea323c6230c761dcc3a690910ee23b1c3bc865b0e4616f42f38c270c8e336c81486130a8e15243f183cd23d539ce1ac85010a9a42842a6850106be0d6473990e2a3df))))) (q (q (q (ReplayFast.packedGroup 6 0x1354652534da6724d329a9c60d19554d461508c9aa69b4d349a7d2e919554d369a08cad17e202fc05e86090b464d229a5cbf1193e0c7406792eb192a10041788c991d9e4d262228ca0a6834d04150c2a119394d1e99e8f7ea68b13cc9a1d08119414d063068c9aa67f084c0b5533d806a4c6a99dc2ab088232aa99cc2a719393ff60218ffca66f0aec64e5033a066053a99ac60f195946be65482898a06329a007c1ff00aa0ddc007867d1f2a3e6c0098288801f003400791aea6670c5c1978331192e327c120837723070a243499182a66332b40598499094a3294997cee919514cb69918226872b323c1ca8c9ea63f167c65580b5016202cc98f8bf101ce4c4c652861119354c7e2d1931ea657110c6525329a3ca4c9e64e932587c6327a991c16d02e6058c647532186320bc4200530789e613e4983531f9942167c2228caaa63b0f8c64e531b993a0a6c64a53198b920bb2979d2f319294c5e25384d1890e134298ac01305094c4e02d80e501854bbe1d381cb038144560fa831d0cf1124e05180a9092a124c24b84991942328c6548cad087e44549778c9aa62312b42af438d993a0e34647530f88824c3696f8caaa6170bc464c5309a5fe43e2983c16b191d3fce2508ff319510fbe1f78c9ca60b326c981c2b919394c062c88284a5ff110c97ecbf125f7401465352f9871a32721c4c38919394bde77b8ca0980b01d460252f583de07dc0f98ca9191e12ac282855e831f0a1c3c38f6d0006063a0cdcca703363272781cf03050d3fce24a8ff319494bce1598c9ca5df082c25a80610b3a32ac977907d01863294071844717e14bc61f28c9ca5df168c64b831b0b160ce464c807504822f3c8038ca50926328c94c8ca6a5db4b8464e52eb85363272974c2a919394b9e2828ca6a5cb32740c58ca6a5c34b846498185020232440fd92e387ca327a970c1f119220e948f852df857e327296ec507194d363604381ec9a073634681410982120b2a96dcec515ed3e5e0678f96920722e448152d982c2142a96bd2d725b224cc087892aa5b3042c08689c2a5af230445281111175414610381649c87013409e46a383f23bec35186ad029a41440d748b3916626440878950917322e47218956a5ab293c4ee825515d94b4e1e391a8a5a304140e043f187e219d2967c29505914b3631190b298ff164463f52cb832601ba964c19b00dd4b1e277841ca0af33d482b848ea58b3cfc18a52c384ce244a960c5c10c4e3dca95fc02b24e714e49398532913f123c228889ea57b08cc09290ce9fa7024c0dc81b5005e4af47e99158a57b0d2c90e845f0a663fd424750f586ce43d295dc2dd01720c4c06f8096a573099c18751198b7e446295bc50503394ad619f85daa567038c80852b18a7642d2957c4610bb14ab62d685c6a55703cc100814ca55314c477852a78e7a16128b1c48522c61612952c3a90a514a8e1df88c09eaf3d5c2be49ab8f8a26aa950c48d20fd4a7e2b68650a53b07fc621529b81d20c5248dc8db04aa247a485c993021e2552211c23308452416482890b12351cae70c8d7106ee39aa2fdc72b0bf515fe1a1857ea533140c77b529781fe00ba94ac539027e14ca62fd0bf18bd408e00f9022a36f038c11c51158972445263dd1b70b0920b6233882c984b170463d45bb897212c42ec425780a6015402c8c24847f034418c823f006a0bc41a485bb04ad4a4e18e8f80804b00b4012801f20f110062008fcca51b056c28652038a82474a112c0f303e6089201ec03d240544f626f913ca50b12e49414d8da51a363494252918b6217b43158f12a51f0ce490b528d83ae4a12945c327050d0a3e1479247005d4a2619c82ec9c8b0a5416147218a823b1c3908e450c814a1e2d48608a50b32fc0e68cb69b1b074c6c65227a44e1862941c33f0c0d1b3635686cca50331ac0b98d6ca4ff01642148678a4fb00a409a527b81ee053293cc24b05c934fe6a284431a7d070e29081c2a4ef0bd418c8348a4eb092c78b526d803a49b2939c211038149c6027802f081a493a65ac07500e632d2937c23f05e21b02936c02b083549ae016802b06d13ed60f98fb5029549a60b78c9ca11704048455267807e04ea932c16902ce02c4931c01d00dd10fe2578407087d00460088017179d498625284990ac50e0602a80570701497e1a7830ea4bb3cfc160525b88ce14e22a3c5ef0a8e19020bfc17f24b303ec0b352578a72101483c525582560dca929c3c1138149461dc89e6a49f013c13c524d81fe04ea924c10d09d9491e21985a8a48344cc32251ed8bda16dc8a051e18bce14fc89f5119898a30d6309875d0af9269659783c715d925fe24b820323d92586117893987be0fda140c2810c6d1f1692487c5134625848f0897312721de432d80150c26131488c897e9273491c49c49618f8a268c92489a912c23b3449c826f248125861d383c712c20d5c61a894c927317b466e89a48f8b1f1449c524b849a441a7a9c46f0a6524e649c83bf129a3d4c1ac89729ea70eec49c47c5a49226a431191e10ee21b4c76387790cb61dcc39e801505de0d3c9258ce3061e49344d380b905b625cc3e28ecd19720ee42f189a5129a17641cf835706e60d744b0804506fa00bc13d87c7880e16b23e2c7c70f8a0f141e383c9079625841cc83f7249e17b44d2829505823d4c1cb524f8ee2) (ReplayFast.packedGroup 6 0x6c200bc14d194212a464b85950206323c00b935f1812326c00dc377264d005e0a68ca1094612a464b85950206323c0fc807300aa460c34086831ea21bcc81982ad1936473400d8bf1002e001c21681491ebd0ab60818c8f0952325c64e814d1942128c0fc918300e601543408f510b2a0ab48c78c94a067053465084a30206323c0fc918300e612a464b85950f0d30260a68ca10206323c0788023014a031497e80c3194a12ac2538ca91812328a254c4a9269d40260818c8f00e607e48c1805520e51b8e0818c8f00e607e48c180550d021b8c80444a9829a328464e82a7263d0536254814d192e168c2d08cad268232aa0a6d0330206323c1bb814d2387327c64e81f307cb0f9464943e387c6326a0a6d183029a12a42c58103191e40cc1bb8c9f110240cc1ba9043805600740118029014a1c641f0488186620cdc64d8c9926be30120a6c14d17e240cc0818c8f1102327c1bb9339192d22060a68bf10922008c052888101860cfc998488181ce082465284971951053681983750206323c014814d194e05cc9ad8c9d192632b44408c9706ee4b8a0a6c0a301521244254858b0206323c8c180f1005610dc279814d1df6487c64b85a326ba32b27f1c103191e008c0528fe2895300ac25484389fc7410c0768c9f1fc60ddc64b44a9a0660dd40818c8f230603c400e8029018202d424884b5095e12a414b8ca91946329464b820100ee4bf41bb8c9f193a470c7ba816d00de0f945f881731925470e01584f3087540ce0818c8f230603c40159033092212d425784a91952328c652820100ee4bf47ca84f3087640cc25a8ca90206323c24882010952329497e80f1230612bc65180770d9e05b402a86811ea202d400e858b00de2fc42238cab0b420a1c64b50338206323c8c1802b003a029421b843909e6162c9878ca523862fc497d930301ce324c03781f3052605b48198c96a3874c6464d802b086e13cc21c8103191e03c46538503195208040a88efb238605cc64e83f31925470e9af858b0206323c8c1921f192e168c0828cad192212948e15319a61e329401180a5263203b43b28cb126614c3e0158437235e4bf4015843709e6040c647918301e2080424b930f1f294c660818c8f01e200ac98c832f06620cb464b8c9f193210dc21c84f30b1645dc349c6930f254c660818c8f230603c401180a501864c4c06280e917e2324c0b981f30d9e4c3e039810519214c361508c969ec703a464981731ec54bce3508f9b04820a0e1bb8282a39b4d7c2ca91cd25e54b269848c9297ff12440788029096e12e42598ca11952328c2928bff07f64b22970c023014a031497e80c3095a3292964c45d074e4c628c1c3170046029496492e1195a00a48c1930f052e17f4061859f19564c346508441269b3294073931f888a2fc2987d1830542326c18e9358a61b460c98692e119594c36014836311014b869709182a607008c0738ff6a593460c9648cad25c30c7c9a852c9a59212b425b8ca519423fee2218ffaa593460c18b8023014a030c98f8604a307325c1938c9f062e0294813836307c1409e011802b003a41e27fdd30f17e13f8610192e10716327a7e4c4791dc93ed619484f90b2a460a7d1c591057e32aa658c3331f4512fe15e8fe08413100c25a8289086d07be7a88792814b07bc9a68c9726c6329497e8ffb17e24bec64980a51952085410b8211191e327c64890e9064e0ddc03982090d9e12fc7da4209814a32a47fd8bf10412328405f80b102da01bc6538021204d02967fd8bf1016202940b6803a814b4d8c6528ffb17e24bec6498561092e4bf49a68c9700ae07bc0528c8f0426083464f8c91064e01cc7e440a5a6c6329424b8ffb17e24bec64992fd041232849a68c97017e4b241078c9f064e0ddc052858b087a33d42798ca300ee32c2964cffb17e24d3464b92c906364c12964cc9126c6329424b8ffb17e24bf41048ca1017e02c48e184f3086e329c64e802125913fee9b18ca525fa0824650934d192e02fc2238ca71956156c84090310b1616742798507195232b4647936526ae0ca400791c3193e083c64840a5a69a325c9b18ca525fa02940f783271ff502969b18ca525fa0824650934d192e02fc03b8073014a328c6488407041a083c6478c9f001e13cc21b52fd81a6035c97e4209a6c63294104844317e108261048c8f0162329c0c4803a84134d8c6528495269a325c02b81ef0412324c06b930309f232a410b8211193e3244874832706ee01cc33e86cf1f3605b40b98bf1269a325c058901126cd4c0e9b18ca50412324c06b849508862fc49868c9f041e324498191c308824da46555303a69a325c18d8c9b26c632942219302a6d30afc934530da6c632941048c93092a035c2218bf1269a325c193800f0b224c32104d363194a12549a68c9725f60814105820917e232446548c9f01a613e43b75303a6062fc29b2c4a126ca32829b3c6c519294d96252849d195a328c2038652a6c702fc05884d4a6c3092c176535f81aa034497ed2fd19254d661c48c9ea6af4d749ac8cab26ae327282dd05b19414d769ad8ca6a6b307bc05f80b12682325c194858f26b2323c0b98c93040a08246488c9f00e60ddc3c380d326a94d669ac8ca6a6b7128c252849f194232a494c8ca2a6b311142238ca1209a32929abc0bf01620aec64d860f26ab)) (q (ReplayFast.packedGroup 6 0x32741f38c9e804702a4248855f0f2a13cc29080670ec1006e19e833f192e133464f4017829a328400b8c910036128424d8ca90c02328a00dc0171922040c647918301e2008c052801b19520cd40508151195a0ab425c80c30362329487c8fff01ce324c64d8bf102e613ea0d8c0a1003632a40a88cad055a06c419a82b9192e05346508103191e460c07881ef192607cc22180111eea2fc47d1926883df053497f8ca082a3053465082b9192e165400d8ca9014206c419a8103191e460c011801103e6324c97d907d26562fc2050c3350572325c0a68ca10206323c8c183ab014211646568595001e327c1988337193632643078bfd194a1af437991271db6328a050c0c1066a0ae464b801b195205346508103191e03c405092fd26be329464d8fe306660cb40a88cad19321a542ca81ee88b30cd415c8c970206323c8c180f1067e0ce464f8c9903fe0ddc7ea43ab866a0ae464b801b1952005c6488103191e460c0788531194601dc1d58459195a0cfc64f81ff1fb911661d580171922006c65485311946148419a82b9192e05346508103191e460c2ca800f0dd6327c2e6833719310eae0608335003632a40818c8f01e2028497e935f194a326c7f18333065a05446568c990d1e1bfc2a843358572325c00d8ca9029a328405284f3066a4bf49af81b1194a326c0608fe306660cb42ac8cad193216543c991e70aa10cd60a68ca10206323c279801b1952008c19a81f319264bec5f883ab20fa4caa1d5c0c117f50cd615c8c97029a328419a8c9f07560cc419b833f1936326465680750482448a1d5c4f307560cd464f814d194210ac15c8c97002e32440818c8f00aa460c0148c05179e326411e83b321a6325488882ef1e8a326a19ac14d1942040c64784f30572325c1bb833508b232b4156842b23060ae43c38c9688b30cd415c8c97029a32848c185950f0e0eae00d8ca9002e324401180a500ee328c2588531183a030a19ac01b1952005c64880a501820cd403b83ab19450cd615c8c970206323c02a91830cfa3e6c19a8cad06723fb464c4335829a32848c18595050d0ae600d8ca905720cd464c833d195a01d48c1832f19364d7c0818c8f00aa0cec64f81ff0d061c0c2a8867d0d22030407880a508b2324c3498f750ec249a41538bf08d2713cc2ac4551802e32440a68ca10a4214c43bb8ca288b30ae419a8c9900ea460c1978c9b26be040c64780550676327c0ff86830e060cf465680c1003632a400b8c91029a32842a884f308b23bc465185210eed154697d8bf105720cbc64d935f0206323c19d8c9f03fe0cd464c80750166006c654801719220534650918301e23dd40b69003088606e476f8ca48953110c65042b9857212a45f8814d26763282254c14d1942110c15c445989624aa21d5c5310ab10ae600d8ca90362005c648814d1942040c6478055230600ac01180a5194a41f42558c93018607cc0738bf102e60ae427985590a4214c4651807707f619ec7bf86ff006a11649a68c9508f2306465542b9803632a400b8c910206323c8c180f11eea01dc65185311db506c601180a5018a4bf406184ab1949006e00d84a9192d006e0d88c9b029a328415c8cad0b2a006c0a68ca10206323c078832d0662326464f83770d26407a00dc103191e0eac00d8c088757053465082b9195a16540818c8f040213e48c18010857306c464d8103191e08040a68ca109f2460c078833325c20ab47ca82b906ee324c1f48c9e855b005c648802b005201d403b8c99055a328a15cc1b119360ccc9708103191e08040a68ca109f2460c0788f7502e649a415c8bf08363040c6478201029a328427c918301e24d7c0d88bf125f6324c2a88cab0d3e32b41d593691ee90eae014807500ee326465183ab0bae4a2234fd35f0206323c100814d194213e48c185998b2a00421d5c017192205346508103191e03c41d383b3193e0ddc80f86df20ed06c69af8103191e08040a68ca109f2005c6489183005600a40088595195a06c403a80771932328c19c82ad8966175c17681bf08ed06c60818c8f2306080464e814d194213e40788f751f2a05cc1bb92e31925004637880110859005e0d88017195a12a464b8103191e07e4039814d1942460c0788023014a0ccc97082ad01864c4c07480ed17e2324c6528173092a3274367837726490ab600b8cad029a32842568ffb194906c60818c8f0952325c1568377193e0dd464d81b120850ab664d81b10952325c0a68ca10206323c01180a5055a327c1d58491092a3fcc06190f917e21d5c64943ab99364d7c00b8cad0206323c0fc8073029a32848c180f1014a3e5427984f9195212e42af42ad83624d7c00b8cad0952325c0818c8f03f201cc0a68ca100aa460c0118029014a0ab433d876f0dc6402434f86ff09e613e464c83a719522ffc17680c30b92175c65183fb08ba148460e42ad829a32840818c8f0046029424884950186329407390f917e2133464941b1a6be005c65684a9192e040c64781f9029a32848c180f1014a0cfc19c8c9f19320ddc1d592f30dc606c425085211f4232a200bc4a9192e040c64781f9029a32848c185950946005c1568c9b26be40cc1bb8881193d0ab600b80c1029a32842548c970b2a040c64781f901e2029419683311932327c120933307560ddc7da84f30eda32a435a869f0b32) (ReplayFast.packedGroup 6 0x4d1c5f840238012005c03a807319323244124911b21a60fb46c64007801a066c5f88011191e001c009cc9d02e60f92003c00d0022323c00480c503362fc40098c9b000e19a433592f10d5a195c649834903e60f0c7cb4007801203140cd8bf100d2008c0018006804700240088c8f03e6324c87c820119524bfc1048ca0800f004c64d8011191e002406280b503362fc4029867d1ebe3ce47cd800709e60a14215905a80274c74006400f8022323c00480e9192607cc0768ca5018a02d40cd8bf100a63d7c0028f7508864d12006c009018a066c5f880530022323c64f81ff001a19f47cd86910cf21a9c05a800f192e0ddc3c382830046162c009844322ee3284279843c801f066c5f8933d001e00446478c9f03fe066c5f88053001203140068017014a3d7c99180a0801b0024057801700ea01dc64c8ca3001a3254122923e801b01dc651800d001e00446478c9f0012019c6498147192e0ddc36286b91df645dc98484f325ed051e0048c9f001e019c050cc93066243e2033c19b17e201cc6488077194600340018011191e07fc00480c5002e02940b990671f9a072c3318669038215dc36e868d0d5a0e9c6548761265a15141e9400f8022323c64f81ff00120314057819b17e2005c1ba800f192e019c03a8077001a32646518249247e325419890f9192605cc0a58f611f99019e1ba8011191e07fc00480c503362fc402986790cfa1a9c34880a10047004464781ff001203140cd8bf100a6005c0528ca521f203b46498c9b1efa41d464892ef1f2d003e0088c8f193e07fc00480c503362fc48f28011191e002405a819b17e205cc64990f9001e4204254400f83362fc40048011191e05cc6498ca7193e031400b80a509e61dbc0078c910b160d7c0e480230a0645ba011c19b17e2002425490f8802300241aa8023031e326c0a38c97004613cc00892e71951004618d8009094200440fb92c880230024062819b17e2019c0084147802e029497292f902c5019e200932a8047005c052814680130024650802303de12d40338ca883df07bc004934283df008c0048ca103de323c10091ae83df00240c7d2dd1941008e0c78c9903de32940048ca100c2008c05282b901860ce499a42b98046002465081ef194a12dc99a418f83de32940c780091942008c15c8c9706364d7c602858b0806462c99a433583e6324a0f7c0091dc232820c7cca70922063c654849726a9063e00490311941002600b80a5001202a41d583ef09e6051e97281648013005c0528ca7031e00241ba8147191e05ac0b18505030e0cd46544147831e00241c591c28013063c7fd8ca503362fc401182b9192e0c6c22281ef195a00240a38f85262e328a0a3c16d002e029427981470719002615c8c971ff63294200819b17e2008c18d82871eda198c35e86f3031e4d7c6538017014a01a400492f5085a324c2798459191e08048038ca888b3061c0b2418f8572325c7fd8ca50802008c18d819b17e24d7c00b80a507560fbc279816b02ca0dd40b6818e8803165420043ef88b2126c2508ca307de32a222ccffb194a008c15c8c9706364d7c0088599080316440f78cac87df3fec65284ab09a10eae7fd8ca503362fc41d5839519590eae01182b9192e323c7fd8ca506364d7c251859909f24cba1cac44503dd0e360b28c8e871707fc647837525d90ae615c833d195a008c97493528573017c0528331194a3de4651838b057232821c5c331194a017c0528ff685730cc4652932f06623294011819b17e2005c052844503de329c656838b057207dc1008c93191e061c0b1438b863e0fec24d807726be066c5f88053002e029433e86ed07161dac1c6842c87170c7c9af807703362fc402986830e061794267847908b5019e0338c9c8663066c5f880a1a5d2111c65540679fc208046474023993602849868023014a163c2c88cad19420ccc80540238046066c5f880612691008e0118cad0b5e066c05283ab0716325c2d583951fd6030c64c8067066201d45fe8c9f1f36329c818935b181a32a21c5c38b07de32821c5c19b17e20cbc052838a87df066c98f438d871a4c1a1d5c19b17e20e542ad9348872b066c5f880a501821114650838b8eca0e2a011c19b17e20294011838b888e32920cdd305071632940cd8edc87174b7c3088caa870b3e941fb433583ee324a15cc20104060e52156d0d5194d093e9908c9883df32ac0508c9b193a05441548c97056a329c0738bf1192a06c464984ad03de0ab41278ca0855b16742ad424f86364d7c00b80a5055a10ac0c58c8f02e61dfc7e6800d049d062e0c5838702c50ab611e831b26be005c05282851eda198c7e6816d02e64c8c647838b02ca327c27981f5002107be00b93651952006c7e28c8e836303ac0a8c4ad09a905368cb928e8157161c16040a38806194a050d3371955019e5f880cf19264d7c1f78c9a804703b4658401b99262fc40b980230036326c64e9325014602a402f91e5192d008e052806706663fd200dc01b014a017c0308c9719421d5c266849b06ea327c651860107c243a464883a70045019e6498bf11936019c64b80a1015603c61c28c9c81572fc40b980a301564d2c9758cab192a167c2008ec3261502866498bf100ce325c24880a10c02328c24d8ca10b46406a050c0a5003643a46488023074e0e241f04067899a))) (q (q (ReplayFast.packedGroup 6 0x30d6289928c983b12cc9194c19839a48d24b0c39b12c115460f18550981301c465a4bff841a3d1a5fec0e125412af600e8ef88ed3188c3b4406580ca310a3d9c5d90bbe12dc3d9410982120b22114c0dd04510ae629882b89577012c7964aa989163cfc4488f210d652a7e0fc927a8cdb1bcc3368068952708bc1fb4a7794ee183c7264a8580921014245841a94ef110c2208c6b057a3a121eac32b07a928361d980b1016635446b380fd1b191dd63d787310e661cf43ba89cd9ab645b24a9cd090c79205e2f18e8e895315148d441ef957a2aec55481ef152615143168f0e83df283455d8bfd0952254c0f78abd139a2a7c8cd853308c614d48ba88170126487461b8fd2939b188c69e41ef94ee2aec55484c703de1dcc3bd87070e6e158c29d8abd0a822a7c29988d988a21d420f7ca0d03de18f2254cabd0396205c2548a7711b22a7c8ba8a850a6a14cc23183c3139a306c0de921d156b0ed46da907891b32aa42a08aa91a922aea254c8d90bda2ad45548a8509522a7c2a08bff15752a165fe8aba91b32aec3118d410ef2196c1e189cd03de349455444a9957a3024284858b0a422aa426384f318321bac3a884a90e12076410f871311b213b42898a849833283455d862303de0a02604c4791b7e14ca0e8cfbb03a244da602c62723aa18ea5fec53b157a188c5fe4bff95522af426385c309ad0a8610582a097fb2aa47878aba97e3440431c4bcf8972181a533c4db227614a408391ce83df07bc2de8a6688ff114423f4b79852a3612557ce31062929f62f6862b0b05005e256801694cf006c5574a0d939a0eec1e18a6700f6254a4c5c34f1b7523fe2648eb89167179c2f68bea91032fb42f28bee8be715cc2f9859a8f0f07dc0fa8784818747f423680c30eff15548cd47778376460229fc5e70a7e45c23b7c5df0bb20ce430445838b06184a3b6c5ed04111dae02692c68ecb143407d8a008eaf36e46ac817318991c0e19d829685ef115417b85ce8de317b486f46ed807a0672373c4f1009a106c20185090a1a085412c46e3877227da36fc3c713ed1b6e8a185da8d9f249c5d98513172905e602a805302f11b160878a0c875b14148454383867e085c0f4838307c206ec3ca4383897202940f68015075a1b9c1c78383248e411401f804b058d0eb62d7821703d207b407e83d71aa214c400a904103520f1425c85e30a761b9c942859d06ae0e441b0850d09de38140c985df059a434c90e920f01de161c25d86cf0d521b6c36283ac8db72cf458e91b3166d1b3e36283ad16762c6c8d98b348d8b44e436d44e182e6138235ec3c3077a27da35ac06121c5071e0e081c7042214ca34fc04d1ae6107234ac02d0d27162420e466b916619ac086811111ad19ae47f810b1505195e5188f8f22e1194e2f391c08b47128427c842c8b3307a402281e68b23012c02381ea8aef014c18d8f5e8ab308dc79b439d873a0a441ee8b788aa3037402280968a5716b42d485e30b5e1aa2274c8dd14b22ab454b8ff1154513462ef83130966461a266cb7717bd12a626190bd1e65127e0dd91a7223a07a2249c02d05ca0bac19c8596887b16f476644018746244a1f7c2dd06250f9631e81770d361dea1f1c4330a190eae21985a4872b1874274438d8056008409a438b8712262c0858a7c87130434087894a866b12c488942f18a7a3b02008c01119c2331c1788cd8866335ac696817118d10c860268134857308448d542ad84220722150cf010abd0a266308e5908863972141ce011896110c6fe424f863e3e02102c2050471092622a90d10a5508262d8856d186907fe22a9095227907be2db8ab483370c84602418fa50237320a5cb2f077628b20a3c5db061e178c8aa40f187762982057c3b9166d02a62e08584814b085c2af40a185ba177a033c02f05c6008e23385de803709ac66e4017867e445a009c1d7252500460088e3305f237b2008c2ff05ea37a2007c0d7209d003602490aa801302ec30484b30bbd001e2459130800b003c64b82a103362fc400680050012326c077831f000e32b41ca8ca0801f32740028327193e0c6c1f1400d801203a464d800726123282003c005063a327c18c8c99063e32b418d8c9707123b3a002c009015e001c0078ca1000a43e42498497235d0016003819b00260024077800d1946324c0078ca10022323c5f88017192e0014331868d1eda3bdc67a84f30b164c543b0400d8022323c0cd849f093a0032002cc93002e325c0088c8f03362fc40b98013001203bc003800f1942031403480051dc619542c584f3243e3bec3b04017a6360044647819b17e205cc0098c9b0012031412780131936005c003800f19423b0c76785a126a632b2009c007015200446478009018a066c5f880ed01d23294649801302e64ca464b4017800e02a40088c8f001203140cd8bf106ea03c464b8f63000e0dd40788c97002e125c65484bb001e328400480af033603bc1448492802f0044647800903362fc465290f901da324c3ab8c9a8027003c6508497093232a465685a30559003e0088c8f0012066c24a84a30942329487c800d995a006c6544007801a0044647819b17e2004c0088c8f00ce0cd400480670022323c0fc8c91001a001c64b8023001e326c062819b17e2005c0508c9926424c6a050c2352235019e0068007192e008c00480c50336) (ReplayFast.packedGroup 6 0x48aa1d8c20f07624b42350caad0a962a3234ecfb717ad1a2e79a908f21dd016e02d803f252d1a1e3aa85c71d091a1623785e0897b3bdc2d643f9877a0f0c4f441af8d7a25ec04ec3bb128101fe5f685b117d101762368538803334b404e835900fe41b46d0805d06d60d5c1b9835d035e392c7c691110532339471b8e13006e074c120805700320fe48ef401981ea01cc32780190d421a2c82381131cca05b4168c21302c506be1b9826706ae0d7403f81af1cca084c0b1816d06e634b404e835920da368407a836b097a49d46728e37006e074c06582f5206d06be1ae837306ae34b404e835900fe41b46d080f500e60dac18e81fb229a12f4672803703a6032c1688e3710a6443c70980bd0672015c0b18e8102da044c34286890d3a19e48418673035e128c73c80810a423f24737407f80fe0dcc13384bc80ff0dcc1338d2d0d0e35ac1ac807f1c96444414c8e371c262e941f48c031cc92e96157833080ff34b467280370d0e35ac04e835906d601fc1228853221e3c5c70980b3017a39941bb8ba51b42074c5d3816d04712e9e07990211edd2e9604e906a80ff33946968687013a0d641b58e3700fe074c6d08105246d01fe17a80cb1a5a00dc6b580f300fe19cc344811302da4acc19844bd813a011c25e80948d0f34b46b58dcb013a0dac1b9868719ca011c25e826701291a1e0f9816f01e600dc0eb80c91eb912f604e80dd1b9634b406d8c6902ea00cc062835906d612f46b5906d1b4203d40e681f11eb912f606e8dcb1a5a036c63481750066031405881f31a5a03cc1b5906b1b4207347ae409d897a02748028e7a897b12f4353866306e60d5c0e58d2d1b96192463482af1c9603540f386871ad605bc0f982228d0f47c40c48e7a8c9300cc067817500d112f61ae8373048e0d5c0e583591a5a0dac3248dcb097a31a401980cf02ea01a43328f59022603cc07a8d6b1b4201745ff8c17247e14ca25ecf6d06e609b4133835d06b212f2324cf6d06e609b4133835d06b2027425ec05b053a0adc1578bab1c2639fc725803d0636477c2498e3704824c045d3409d86ba0dcc0e583591a5a0dac634805300661a1c6b5833101e6044c342868b0cd201a425e809d002a392c88882991c6e384c32491de8d0f0d5c34391f1030e39ea343c35d06ae34b4343816d17491a1e1ac805d1a5a368407a80730066014c1ae8373048e072c1b581130d0a1a1c06380d119ca392c0238299222200bc7098e370c930fe432446879a5a0dac01981cb1b4203d4343811297570d7467283591a5a0dac0e5835706e62eac6b58f7b03d92eae1578e4b175605b40b792b31b952eae07980cb006e044c34286890d1a19cc03f82f51c6e214c93a8e1320ca39925d3c6b51cdd2e960ba8ba182c6081c6e5467d80ea0c6433e4a779d0e39ec53b8e70910322cc440405180a2123a2dac5b50ada15f25cfc4c70c312d5668f8c35080604a25a8c5af18e5240e2598470917322e4481899502162a22572c5ff0bb12b760278fde939b0974134802e921703541a486cd044d23ee7858e4287170e2c47d811111a11d9e48587671199242e085810d14b92406480890b021a042c5434901920222dc08888da8fef34446228d528ecf1d9c4b6810f11551d9e088810b11c51d661528c3906191c7e76182970e3b0cf42ed471b82064cfa2d3c24b18724a242d346cf878e3e9a2e5cb2b09ff0ee455040618a263bdc80a85d900c10a06314862315c9018656e851302da1b3c0308627050214f4787428195ba144c0b686cf00c2137c313871d084213fc1408bd70ade1fda140c421081e0a045b344ff89be189c2a584ff0e361c7c39187670f1e474c2e58ebe80c31c7421080611756188c7468ba5081e2d44140c5c3098a0a02030c42100c21d64314862315ca4114208841516aa2ebc26189cc8eb310845e0471d8e3a2e9c7d98bb48e3b108431384df0e3a2f742a58c0a8e3b137c313853d09fe1c7c38e877b0f1e1ccc31b85630eb217043d78be7081e2dca3acc60b19291b3e27284210eb21b3c5ed8bef09be14f43168bbc8eb33bdc21b84b50a663b6421080610eb2137c5d084cd17be18b45cf84ff16ca1c6c2078cd317a92e860308ef71db210dc25a875909be108429e8ba1177b13fc38e873320692e863168635208a10440ff8b748eb314cc5d48759082241e48388b2307722a5231ac5230c6a2c023acc759176e2d4c5bb8ea6973f137c7f3913c939b170422486f50df21cf43bc89cc83ff14f426181fe95bb2b7428984371dee12d4299901517422e7c5df85d90a6629345de4b9f8a263bdc21b84b50a662b745d08ef7086e12d429990151db217645cf8bcd0992179c7594b9f9dee10dc25a8533173e3c3a5e0c5c309920a025d0cba317a22f043138f0e95bb018428984371dee12d4299901508422b745cd85c317362e7c5ab8280973f189c3118ba2973b170c1404b9b96ee2f425abc4c9098a2d5a094c119025200ba56ec5330a26103c2ec8411208a2e7c5cd8c9917462b745d08b9d0c5e3a3264cc54517924b045e84b9b977213345cd92c11779005e075801687ab080c1ea45f38c5617ca2acc3a50ab1325e10b9310992b18b47204c9388c64afa648c0cb24ed323e0f98f96957b00a455e42d183f60b42630c49b2389312e07681508f03064c3c04459840e116261bc3a32585)) (q (ReplayFast.packedGroup 6 0x1d64160505b869e3afc1cf813320b5410e8218d4ca0b7099c1878c3904ce0b0479f806f229e413e0599360a08f3eac75c8778a08b10248055043886616b2820c26d009a0dca81bcca70b4934967ae8d2506e540d62088d4c883f184c20f84c913b93cf61a782ca9937326c4e183bb14b9326e1df8c9a8eeb1dd41dd8f3ca067179c64a45f780f21212185c30b0bed169e133834f06b2169c1874d95834a365499f502184da447a80fc21f0ad5258e1e089629b2b069c07d81a4974744ec8638ba28d3b365434e4bab8a4a2eaa80bc1bd0a712b863128ae092ef23a41dd88c4927b25dc49e83bd13e525de1e183bb12ed33fe67f90cc948f291c1dd83b91379402e7fd826d1a9940261df81eea007085c2884fff86ba28027fdc373025a3532109c2170426143a79cc9f11e7137fe1e08dfe9fef0efc4524ff5877e24b2570c6270c522b826eccdd9061d3fce1e083b912ed3fc61dc83bf13e53fbe7d18fa69fd7037418846ed874a1bb27f3c26f08013f8e43e8fe1881a0d6c7ae4fdf84de4952376cf21024a08cc0f686ed03cd3f7685d8c69088a39ba7eac4090252347a7e9ca591f930efc4f249bf8a6614e42aa92d0925f09bc2c4492b925e0eec1de83b9125524be7e489bf078224ba7e4c3c3077e2512523ca47077e274a7e2c0b305261f9a4f8c3b9077e27c27ddc047009607b2693cd2703d93ede2d48403202d3ed62018f9e9f4f272c1dd83c314ca01ec4a84fa3877e0ee41e089f300f624f27cfc27104c232927cbc63b22a21dca7cac3dd072d3e462058d3c82a3436c0a8415787360f7c0ab83969bb337641884f8f878225d234ec69d17710ba617485dc9f1b02c405a855c9f0b02c48584f7d809207b27bdd0a30f113de61c985109ebb04cc7ae4f6f880640527b1c4f1081204a22afc55f042214e27b0c04d09e13d7e10b91669ebb047c6524f5386aa0fda7a8c3c115653cde79b894f077225d27a3c11d19493ce653183bb13913cde1de83c114c53cd64d183c115493cb6046841a9df305147aa4a3585ba42645138a349de3426451ac5fd0bfe28dc51a9166844b05bc1124ee38da644a276fc5350a3e3b668f8850a9d9f0d3c92e8ce29d8347e41b44ebf873e453275cc5e70afd3ade1cf8c37229a099c1a7812d0596483c0374ea78bc60eaa74bc5fd0bfe459a3a2c41d080a123a25ec4bd0bb106ae0d58ff082571cec3a291c080bf04ac02f4e7389be4a7a730c4bb243539760d98db4995732ac0f54e59863e0874720c2211e8938ce935841a9c5f3e44299422b834e068c115816a9c0300ec1604de5841e42e2651c3551bc9005600a8ca28fbb00543ee4cb3802a32ca5aac01516a92aee00a8aba939b00544e64129802a04a23d9c0150f65030e00a80c2802f005400b4ab5802a2ad219ac015066937f600a8f78801b00540064ded802a48fa6f4c01523dd263e00a898e8e33005438c4de5802a3fba6ddc01524e10a3e00a828e9b6b005490e4dab802a485a6b3c01524ad2ec600a8bb09a4f00546934d5b802a47f213bc01504ed28de00a8a369aa7005474b4d4d802a41c269ec0152089349600a91de9a2300546d54d09802a42aa670c01521d9334e82f8536998709346614cc78b7a254a661c34f10ed32d604983128aff196c2bf86149963040c7cf4067881210440334cad89723d22441c5c5110500be00a8f53005d019e00a841b24b606fc03347638ec6437a655ce6103d907161d981c48a9f35042e1854e82cb03ec0b24ca9820605923c5d1e30f15307e139858894cf09cc18a49d9826213c20a2c14504061df24eac54114cd24ee290847090ef024c18a4829a46235b2411c235183d1fbe02689d4813b379471789c880fb0ed493c405f874a21dc03e8ca906ae45341ae824d0a26208c8ef80612452027402f893b105218dc4ec87ee9053189c314882893b34a9c3b947ef87761fba49dc5af0b521d52411c3a5229a21dc1368409104601f404e887704da0e948a68409104632a4289835712762576313862913b20f0c4ae493b90ee09b41d2914d0812208c03e824d07760ef4883893a995304ac2784ca7853e4ab2424c5d90bbe0ce493c4337866e4d8204ec3bd013901f61d0812b229a04ac43b804f06ba0d6c03e8849194b00540174849825621dc027835908121034411877593e20f0c4ba407d825621dc0278ca506b209341ae835b0eea27dc424802f0812208c587897b098601f42df91628eeb04ac43b835906ae0d741ad8774904704ac1d083571e42460411981ed0ddb435c3764775809e09342e08823247e00bc2048cab09861dd465391630a7614cc03c8e72904732a44114cab958232a63149106994f441c31489d307862562652c35902560d5c43b824d06ba0d6c00a8ac5166a18a4027802f081a441c59744c18bd213043094ca381fe2aea121c2430b1131b673a8e7f088631b20e6c1cd03a6073c68641cd800a07346614ca18b8616fc5f246a1a1c21a8454c4c9f8a2a3a1264ecce903ae374264dc3b913d132665e3854117a930660c683f6977713c43494b859776067c5c24c179d3a3aac2208eb68503189c1404c0b97aa2fa45f28c01178d300e1d083f697cf14ec3d74bc195ca1dba1cac71107292ef605084b321312ed61de83b912a92eae60c91ff0c9107e60f881f91a992e9e16d85da974b0b7418846bd8966) (q (ReplayFast.packedGroup 6 0x242ed48a99dfe0dca3cbc8a9078622f22c7c58f18fd169e6f784431be107e67e684430cc639dc6ce8e6d0f2e07e484143a398a6388c2218e26874339a46b783771c2d05fe0bf85a707420e7c28d8de118050e861d18c9f0b120e840bf83a30a2a3f7a64fc17f0746099c64f8dc08b4f169c1cf817f1ef60d5c1ac82cb058e0d6c1a682970456307a7bdc17f0a2a169c1378ca11f25169e0bf83a3073e169a1d1c3a306b205fc81a893f073e0d3c7bd50358b56307a1d1c36b02fe09bc1d14fdf99423a121d1c5ab0745300e6018373007e40fa601c39f05430adc742417f854205fc28d85c318063e4e1cf8e849b2b106426784030dd1300e150817f126a16aa1fcc0b307f11d7e77193630ebe13521fcc0bd047105fe1508c9f02fe0e8415085c30b560fe41ab835906e6041c093818d0e3608ac6a6840b012e316c533cfdf0c8d0fe615b817f87420a847c9835706b60fe411582cb02fe0b1a3ccc3a1180614546ca43f987423e4c1b98127020e0d641ab82a10b8616ac3cc822b1a9a191c3b987790e22196c20590350aa2299c1fc503586860d3c49e85e50c291e661508f9307420dcc083835906ae170c28a8799017a4d84140863724be3f7e3b9871107f313b41fc4f9384de0a842d58c9f8742170c64f45ab8456171a218c34d0532459c21885ab18961ba2199ca13066628e238dc0b30162039438d4f7b86e6049c1ac8a1d14ce0c3c82780969ee323bc1dd88c884cb37b4202826508393ad68ae913e9bab110c75a454b8b7e2eb45e3854b17d131b6808806f02660dca484cfdd18d9160e2f385828b9b3a0473c85cd1c6d145e26784d9881240d2150c4d905410cce6ea917085430e7c28b89091cce0a841fb8dcd1ee2179c743920d02a20ccc73d8d37179e132474184cd06b2334a150c5171e020a847e78e7b09922f7c8dd90db241a08e2484c51712120fb46e64909878a145c7b885e71d0e054473d84c9170e24243168f7b21653dc64948bdf043e26ea484c9091752087c4cb4f6982922bc27aec7550b8e3a2226cc3a11eba3da45c38ba909b246d44978bd49ed314542648e7b02a23a1c2f3892f17322edc5f484d923693d761d0851512b126d62f289b49dc703047c94d7b842e029406083e09a8f422430c43a3874607ba60fcd47136d256644089588747307c4db83a31af5307e1cf8c1e9bc332847f18934983f37844db892717b6132410f8dc1183e328473f8d8b1ba137864db85a7183235ea6e0c9b71af70f0c5204d47877a2d0a2d3cd7b0b8e169c6a34d7b9af6351a6c5cf011f9d35ee139893392660dca6a3c359127d1cb6396863896431cf48b8479f8f3e101429c4a038c4e188c501432d90ee32d419693608cb321dc8ac8b7f048a013c2028ded1e3a47e46bd43fd80b20ff427a865896270ee40f74ac98a2a385255ec4c721be3ccc3d7861924c20c7c0fb8f68943b102c2098d4c846308c46c64a1b9dc61dc2328c4db0ca127ae180922693c3179c8a549db86da44fa4e9cf9f19b91e7e3cf853492ff485477e4977881a09da4b7c695037643ea351c01b04d61a8a4aec5e720c6336c72d897f0c251d9626489fe848309043b2495981763a1a46ac5e521bd231e2648b609183370453948b1877249ba197cec3058105fe197829682d3362c0b4817f24ca081c6a38c8b02ea37823b2c2f30d811d6645883c111a91a8e18783151d86497231ac3c103dd083e3138634838b083c0e2469580562af219bc3af066d134626885da8aef03442bb457181ee1a8a0fdc1fb07e114ae00f8694883f035488a400f83ee003a13bc2771ff510062b8857c84570d5c20f90211a9a08ac1ac84330a563f9c091840104661d641588ca718060cfc6f283e08eb308cc20083592042353492383ab05260a64906871b87c2300a295c41f06b2017c2e1852b127e0fe44ed892f0ee908ae20f90211a9a00ac02f839f0eb2048c20082330a2a08ac0d082af0e36300a3acc41f00be170c1ac852b12ba24fc1fc863713b61dcc3ba8711230a21f2295c3a3083d017e1cf8fdf00bd107e1ab839f0eca402c015841f0a5610cc2a1c51f140114ae1ac8759073e107c2e1892d0a3614ac46089db1d0a17144bb88c707762c7c2a18ac6918f286c2a189de918323041dd8ac311c6150c58948c1940e275c2a188c08a5714ac1dd88ed1642150c564452b918e27842a18a1c883f1d941ac8759073e0d5c0988efd208a21f480584f108061014126926d1b1e47c428e8511099e14ec10881c920de43ac14f82b7194e14ac2f1841f12ee2dac2628330883f170c2c291070e7a18a457f875b083d1d963ac83590eca24d43ba83f9127e170c4ed493590fa24ce026903e87f30fe44b683bb12651d961ab875906b224fc2e18765049a09bc3ba91470c4618a44b483bd15951d96452839f06e60d6c7ae843309de1d92452c3590eb20e7c1ab851d114a24b61ae8166914b22941e183bb115625642a1896e914b22941de88bf13d6150c4e948a5925a24d42a188a4927f24fc1e183bb12f124fe4fa83bd127d1d661a782670b4e21dc1ac905e8b4f0d641a7839f229a099c2d38759207e30661ac905a93b73dcc30e8f70898313242608f0f0c2618642b581f713b524be2e2892e87470e8c8a6835904ce0d3c1878c39066e3064160408b81160d4282fc01b20b6105a3acc045007e) (ReplayFast.packedGroup 6 0x47c1a7834d073e026c2d782b1054a0d641b9835d06b649e42a181270e3a342404d839f06ba150c1b9818f179e0d6409f82d1099e29dc0b681070302095c53388811b82454c0a185cd1bee31bc06781f8831f063c2884299873e0a3c14c84cf121110c6163835b052d0a667f185c6851f0e7c04d828f08660a642c1839f24320dca14cc35d06b63492147c28f125e105a147c11f073e026c1ae835b1a4a0084218829905620a3a218c09b073e017c7ff84ef06e5047e08f84310d62180a0bfcafb02fd1ac62c18133873e026c160835b0e0604cc1fb81271a9a100c1684431823e10c2301c87d082d10c6218858384de105a218c39f0596171420b42d19dd63d94286418f8302142208fc39f0136017c08f837306b221f412f82d1031e160a168cf011dc60fda0c7c37304da35341ae825f1d7e0d640c7829f10a60a4c1d58ded2079063e1ae835906e6017c8218ded137e063c1fb884907f2181a0c7cd4d06ba0b440c7411f80be0e7c1ad83710582047c099c70308620a5a08fc1331a9a047c04d805f086613bc50045838b8e27da2a8d0410d69152e38d8cf28a5712349b18cd4826f13bc09b41738fee05d40b98d0086671a943b741a18c5e160a0c7d04308661e54288412da56622a204dc333025a0e7c0c7809b06ae0dcc157835d0a560fdc0f6933f03423cfa295c233256504b61cf818f0136048c0968eff09a701bc05980b106aa134c1fb418f831e0cce3588514831f026c2a8839f031e102c13b418f86ae0e7c04d8423125a0ccc0c79212866714ac027809b0aa20e7c822841d080a100c21183330dd24d8c301418f8a56026c2a8839f208a108c496804f083a10142018333031e077429c8e850aae170c2a54603a3f6481c29989048a570ccc2c4839f2082026c4ec83330a560dcc08d8d0906b2154420e84030dd212349b191fb0a6607240f483f50595154604d89d906660e7c8208d948667026c1cf85510666161c2058ffa8667154404d8423073e41041ab892d09b2402c7ed84050666099c3018797005600b438e835909251e5e2d5875f80f63dc2301c09b073e108c2a88357125a410426c8fdb20161014199837124250cce199818f06b2108c301834f054a0fac42488290b56237a301c35908460dac1fb82c110ee1d7c429884905060a242d5879709922462199c373020e0d6480584d903c616bc1fa8ce31092124c2d58cc5066629022a8c09b08460e7c82084cf114a27642c38f0b08320d5c1b981670806171449f81cb0506145c6418d83006a13846ee855107ea33cc3018288927f410404d89d90832100c21183571e16059c1b9916b099e072c1b5818f0aa20fd416082971d860c5c14182890f2e3e0438d8bf8914b276420b4797990608fc72344238246108a04dc39f01351dd66228c2a82ff24fc8a38774813705fc02f809b18da02c41aa80e307ee02cc269c35706b20f8204dc09b02fe1e5c4529041143a0d641b982cb06b61ad46a691f509de0d341aa840909a61ba250ec79702fe097c50f8a1d114a026c02f835713ee3f141ac8ba28a97152c9034ba3a21e177a50fd041080a353250ec35902fe026c3cb834d06aa41046a684030812444448484d3a12e134a4fbc2c902121c0c21848a584ce3cf23cbc09b02fe41043cb835d06b20dcc1ad8fe11a12171c452884891eb155c28b89051d5522961a785d90b3f167c160479782fe1ac41b884f08e37110c67745178992131447a44e388d2459a175cc53189906ae2df891e813705fc271835b06e604cc50e835706b23534175805f125a13bc20284031fc2102494a84cf01361ba42d581ab198a0fac1fa82a51052063c3cb41ab919228a44f189f71466287c0d5894089c705fc452871b04de145c3aa85c719161fcc27148a582fe017c4524a1d82fe017c60c4799899e1ba238dc17f0d63017c28e443187f20fda0bfc431073e1e641b9835b00b61014358817f06b22122358c39f0f320dcc218803f02fe40fc0c9835706b23bfc38d835b00b61ac4083835d069e4ae467183f722361acc1e2925b143a24cc2cb8d7b0bc6100c6288c1718ae2e8c26485c30999315e7568d831d3216fc2e184f9175931462d78e7b1d062e8e26484cd1eb618dc766877317121c445d14799886205fc020826f04be099c3cc493588ca3532499c4d5095a165c6a6458f946e327a218c431073e24cc2c7826f073e24d43434799882e107420285970bbe0ce43cc49358862146a2c7c58f08620e7c0bf893506b20dcc16582c1207e16842cf804519c6482a49ac43102fe24d4136825f04ce107420285df15ca1e661ac82e48b1f0e7c218893302fe10c41a683550b1e146c15886e91dee177c1ac91108b1f4d8c6258dfd0bb116362c78c510b1a315a218d02108620d5c6a6835b073e05fc6f082c10f3208dc1178e230e3d3786810835b06ba0d640bf834f23ea1c7668485de886340841cf817f1bc210c416485151bde1e6411b822f1a9a388c0848ec30e39388e74b82930bb211ac8b34def873e09bc9678e2288633784810817f0a2a389c1178d4d1bde0d5437484310fe5389e28a839f06e2069a711c7551f25134e26984ad1bfa17826f7c4cf1896165a6f0c26f204205fc15885c71bc208dc1178d4d1d2e165c20b4de186ae1e6264fcf170bbd31fe7388f8318d5314e70784431c25300e19c82e48013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b5c27689c282cf16242e2804102ce05ac8b588fb1e16145435a827f074a069c15e80430e3a0ebc1da8a93024509fe13f85c3008216242e2816702d6191c2d5851522ae37cc1818ce684ff170c02085890b8a059c0b586470b5614545709157057e09fc2f186b08d6b3c2c0d1d16b06d105ae20684151e3a05ac05e9279001105ae968812282cf16242e280410b860ccc05f86b522d623ec785851502d6191c3b987790e22196c0b383a50346010c68485d90bc6184c5ab84c922961c0e0cf8b4682cf145478580b5099e3c0401d816711e91ad62e2840d082a3c742de427f8b1217141978515099e2b848ab80410b8618dc53b83a504fe16ac168830105111ac684d8bf08b571de437c87730e224b5c27685aa8d0b119c8e880a10ede12e405f8cd289a30b742684657863a242a301c049012e09b41d845e1a57601241f741a7834e068c103816a8b7b0ccc24980c1049600222d5ca0b140e23fc50745a18ea2437c2cfc4510b051646043808d0b1f3a5c1d845838bc61762032c20100c915fe16d84d08ad32da45e3845517c915462309166825704ac89f454b8b2246022a1c4cf1cf5146610f877b0e6e3cca271c19f16b913663b18f3289a7012490844cd898a231a249c14b01820cca234c28d0522052a21cd1a52359059e0b38519182110c628c8e84884709bc65243b1a37e32921cfc4b90edd0dce233920501850d7669f8c1486b7067c4fe433da2ea119c3b7433b8bc64742197ccf520261762185ce970bb105265db892902922c02174c9270bce24a20b9c1730eea3052168c54b17f10b0e29a86a4845708ac2c24299924617b44944293837611bc29c428f807a4802133c2670bce2e42139c5b10afd09be249812684db02cc05a860884cf2e4c5cb426598ea3a4c2218e9084bf167c16542578d660cba115d103194107e62ef8c030bb104ce204813324e611a4433407f83f201fa0d5c5c30355085e0728314842710e48c58cf501820ba2099c02b026507e62db85bd17c505fe7dc8bc882970b94004413388de49ca08fc557023d04b614f8e84824747ac29a411f80a23a0a08dc46d20dd04264c883c3141d026e3bf84e31ab5016e1fa81e880a32ddc2668b9b0a7a2eda020c39f06ae0104028809b201600b4015805b04660d6409189131fce30dc15b824d055e0a741fb81ed248e0f1478b803d0eaa079c7718d5120361a1423185330a7608ac57d8785220e3c3c5eb405ba0160084028812d09a501060208051013621f41ad805b0212064c0be85510a19042601f840d207d010602080510136099c1a783591d7e0d6c77f805b07ee04241618dc7062a4ae4771870301163cfc67084330326084a020c05102360a741578041049a026c15b825f06b20d746a692470266017c036814b076205fc2178cf50b1e1d5408f417f9dc605fc2888217080a3d220bfc159031214242ae8c93082d052e1fb8a931dde3bb4286912b19ea49ca099c051055e0104096806f1e820fda08dc05106e600fc6a6835b1dfe0d6404d810902360b0c1fb8703067622341f084332005046e084805106e600fc6a6809b01ca0a8c037924703261d54742410980a20dcc01f8d4d1dfe0d6404d82ab057a171c82183f708660cfc1f080b12596084a028c35700a20e7c04d8109026625dc139811a826704240288c37021201441cf809b2016099c1a78eb700563bf40a54109821221f4028839f0212026c4bb81230a3e15447ff410982fe01441cf809b06b2042411981231226108c0ce83f703da0564282804703ce0f846a6904b016614cc231809882130d741cf809b021204ca0a5c2c10a8616842e3410986b60d641ae817f00a20e7c04d81311dfa287c82285511b1e093426791f10a2214ec10881c920de07e4164825721d61c0c3aa80bb07ee042410d888115f6191c883877b0e6e052c264856884af214c5d1833d0bc107e61cf80510aa20d6450f8efd194e171c0fc85ff174507e62d78051073e41142d5928307ee086c0fc82570e621cd439e865b12fe2da45f489e117c9095e75d856883f32bc45ed8bdf0cae2f520d7c51f0d0d05fe0bf81af06e20d641ae8051073e026c1a6835504da04cc119819d02b207b48b3830b22ea47220d7c051073e026c09883592082411420d8405069a0d541ae830b1ab632aa0bfc39f00a2026c77e811b92260dcc08d8132827f179c6c041338aa2150a093c4650bbd01461ab8050823f05fc0d74051827e0142084cea51baa3232028c25700a2047c1cf809b06ba0d641ad854320423534649813304de171c0fc82c902121c0c05e80c1024d07e61ac809b06ba150c8108d4d0266099c13785c70eaa09341cf835503f2312c499817f0457220474441f984de0e7c0a8c5c7121104ce1cf83730266102c1a685c70861049e1fb855d1f59014612b811f06b2049c133825f04da0d746a6849303f216a42d2829300a2054449a8ba280a3099438e805083f30d641338493049a24bc2d78ca70bc607e42ef815100a3436c02841f986b2324c497845108ca08ac6058eb5183d049e04d8359073e0dcc1ae835b05a2150c093818f03f20d341a791f5051e169438e8bce851f1c7414741f985820fdc14981f8851f0d341528bcf0b59095e26c811e83f3085c1f0411f86ae047c09fc39f0aa1047e147811f069a0e7c14c813f0b0610c209fc299051e) (ReplayFast.packedGroup 6 0x9fe1ad81090082170c34a827f0e360c3c2718315187201e41cc82c11e7e3c844b08125244608cc3b481e7078a429c31b80290ee60f440e487071d9a1e1429d853308a2120c7f283b919b607ba34ac35b021209fc38d830f062a0e6434a92231e7e0b041af8c388d2b0f741eb86948e370d6c13f86478082170c03d863d0ef2196c32346a387ae429a2d0c5a10581180e1cc810884ff0d6c084835f04fe0c3c18a8c390d660e64160427f821201041af827e840b037410245a187360fdc0c18d8486b704241ad8493881a105469e43d18ef21be41e883b9164a2d045888ebd166d0f4655c8a9714f63af4556435ba2d6042466e83d10b420d6c1a7849286b704241e88cdd0b420ccc05f832f0082170c1ad8ce3017222442ec8fa1121a14243b4877e86b704241e885a10082170c1ad863c8b433c2c8b58cdd0b42338c046889107620e7c01745a186be337423488fe87a333748b581090c0616841a791f707a1180e66e860319c641fc05a83328c0745ac249c35f09251686785916b19ba16843018ce28b433c2c8b58109073216242d082ab00861c741d8833905ca0f5c6c28eef07ed16860848cdd22d60e64160829107a30d7c0a541a7845a24e20d1c98b069e1a8c11983851e45042602085c3034604240d384e314aa1c6c1dc8ac1158a2b2c872917a834f04242e180410346138c0d383b907a218f20d3cc21034e18e21e8cac10b422b120d3ca490b42293a084c0410346069c2e183d114aa04240e5863d0ee61de43bd87110cb61cdc38d83b9158620845608ac5104a20a238dca49111a293a370c2cd0d150f460d181a702121dd438d83a7039601042e1863d0ee61de43b8877b0e221d3432d8ec70e6e1eac41890631cb6336c2f38343063a080c84e8613061e0f4406c8497059a1b842e9867f104e1154415483195e62b6c52c8ad5107220dc57584dd15791eae0f7883115b220cc5688aff15d22bbc6b08abc8eeb069c0d181090b7b010403d8a46834f042402085c3034e16f45bd87750c7916f602081a3034e170c2de835b1f55069e08481a3034e01042e18a4702360a0431c85bd0f56168456b923d15bd1eae566923d159d16f65798ad50b4218f20d3cb7b03760a4c90c8d8e834701042e186290b7a069c0d186390ee61c1c00d898b19c60b3403c87ab0d1621f453a83b916151eae0f7887d07722c3234ad16b05d9068e0d184e3881a105478e41a38b7a069c0d18ce300f2262c166801b0b8618a431c87730e221c1c17784e30d1621f442e87711d8e1de432d885b12ba2dba271cce300f221f42718b4a834716f408481a70d2a068c20a840d194a092c4c541a3834e042434a871b0082068a38dc1bb0fde359a0d3c5bd0b8601040848b7b0c5218e400d87730e0e338c03c81a7077221f438d41a78f562c4458381a716151eae3b9870710f91dfe31c87758eea0ee43bf46478c8e0ee41df8d0f1f4627d446a89e68c8f07bc07888a511aa3e9a2dec5c3008216f4084807b0c5218e43b987790ee21c1c37c865b1d8e33fc45d87ab077e191c92848bb83de278445245bd921622ec66e85bc9177242c2e186290082042431c8cdd0666030400482e312460d6e3b987110eea0efc1ad88ba8eeb1dcc3888deb0b421dd2491c415081a354c65284ef122706dc6c7490b8b86010408488fb19ba18a431c890b077e0ee468785a113cd242e31486390ef2196c38d85a1098a2a9c80c8aac91ff3374785916b029602cc060834d1782001c2028d092432010c0f683f3058123ee0dd829311eb1fbc78e48a9877e22a246fc3bb14bd1dfe3b987110efe1684582819f16051dfe593819f1629046e3bf920f0236030c6da82d7061d231e1dc89ec86b716841ad89fa9177428450548a9877227d2452c9c10776296a078c0f1138d16863bc865b0ee61c1c2d0488d9842296431b90ff22f521f62628484905346e455e47f7938a0f0c4a5479787823fd21fec4a107f91dd6536819f14dd1d8e2628a7a8213042467186b3069e006c4c58ec305820e9402085c30ec60b343ba82ef15f60f044d58797130a1a2c4c147978c7a1dec39b87790cb61dcc38384c72126437c79987af244e498418f89b503ee03543e58f448eeb07bc34588d7154e254453a85190c791d8e0848ce30036262c03c80410b860b7483f80b50ec62bec3b7863908a21dcc38383c10772120c4b547638c7a1dcc383876f08a2120c38dca7b1492296c8f68a748e07010c20c46b18d6225320b5cdff129105660ac894682cf059c1e08ff682cf22ec1e188a68213042402081670082170c31e87790cb605ac4d58df922f63b5a0b5c7711d8e1de432d8f0507860f043eb87d502d51ad692286b187860f044e346478a9e13142428b9d0c32113c180803100b20c7c60983c11e0a05ae4ae81ee82cf05647c5894682b30f0c92941098b861ac42c485c502ce45ac08486470e3e1dcc02087071e1623ec8b584cf0b121714197915702361dbc2288d09008644140b583a505820d341aa83f522ce05640ce416b8a3e05ac1688283060624c2084c0410b862bec32387730ef21c1c388865b0d6a1c0c2f185ed0bb22e140848451033e1d445ad47038c26153c5ab84c90e051ad67828995033e2682358c40d082a16242e280411e3a09fa2d5c3c113a109fe6188cff127a069e2f6900082d71dcc38883c30782)) (q (ReplayFast.packedGroup 6 0x2b02005c1d10396029c1778fab0ee61c1c3bc865b0ef61cdc0a387711d8e188c2a380010df21cf45248803100a25740f7838b14b6450433085e30a760c0c5d38ec080031ebc7998b9f212645ec86f85410a92035418f83491e8a1b24000800b0dfe304c22e908c828f3eac3b88ec70ef2196c05382ef03a2051c23f885510a225745b1838b111911fe05381471f561dcc38382ef03a23a2c23f838b15de20a444286810f0a3b3432f85f1040217ea340ce8b03a23eac3b9838b110a1c1c4148aef05de0f3c1e685fb9f561de432d86f90c4613148a59227089e17bc7e8447f9d1635dc7d587790cb61dcc383862303a2072c262914b220e489c2f185f11f0211fc2ec45e9a04649b4006438b914e028412e83671bd9051e7d587711d8e1de432d8623014e0bbc406881114e225740f7838b2496051a1c5c1ef1f561dcc383838b10490d1e228910484a309348a8409f9f561dc476387790cb61dcc3a6862320c6451c848865304a2257404f86c0868b1dec39b87790cb61dcc383909315790c0e2a0821d8c8e29ba053c1d111821bb40e880a71fa618a431c87730ef21dec32d873723b633fc03d85c9043a0efc3fd87fd140a232c86f84c7173e0c7c93085631df215aa10ec73d14f6207c40e89d111ba2e7c86f8f33068a0d1c17e9261043a1a0444485fa814f1f2c05381d100f623ec18183bf1f561dec39b87790df21dcc383873d0c8e23fa181c1d100f623ec7d5877b0e6e1de437c87730e0e1cf43238fb314dd029e0e881cb014e22ec7d587730e0e188c2a784c50be2441c2428f81244d029e7d587730e0e271c2f48303014d23fe7d989fc8f973eac3bd87370ef21be43b987070e7a03c432387cb077e49423e5cfab0ef61cdc3bc86f90ee61c1c39e87cb0776270246ace05000e07b2466cf730c0523062bd841690fb0d9c0b147d186ce43ea3e5ca610c8e296a3c3c3c524850cee19d8ecc8c7f270c0cf89c483a31704020863f0f0e074431487d083a33dcc0e847878f0e074238dc4c9203d1a0e45487c483a318fc0e88d1903dd07463e586830e3618fc0e8887d078225a431486390ef2196c46083430f561852460c2dd024e2e940488f1c90fb18fc34187cb1152074638d895718422ab431c87730ef21dec39183bd0cb61cdc53587c11546074454b84c90ad6184c10f85e311ba2e9c7ea47cb8f9618fc3e886290c721dcc1e0916913291f461e089688f9718fc6108c5f15111f164ab83bd14d51efe51789dd143239cc51146838b5618fe3118f7300821efc0f783c10f7e25944d387cd0f963eac3bc865b0ee61cf42009001004e132430c85a38be213247d587711d8e188c2a3877b0e6e1de437c8f0f0ad6152431f80d50cf21a0c3be86a70de6323c2d1844c8f7f01043e887bf0c461f141e083bd10fa3ec47d587730e7a30c490a814690fb3eac3bc865b1532297c264885b8f56184a3e2c62310b63ec43e2485b9332252c80083b90bc642644b847d18f7e1f443ce4821a406167c8af47d19f661ad23e0c46701411efe38d871da3a242d42f18e548e37170404e8695849a029e05380a88a3311448af409d8b86042428c80410d2a14640208109118214640208109013a0d3c1778fab0ef21dc432d8ec70e3a20544a7881312ba0ef438d81ee8e3b216c1e085e10e391dd62b785e7223117a643e8a708a33170c3ba851907820efc45489ab13121f443e989430bc217a44dc451980821dd44ab83c313a20ef453585e103de0d3c5568a7b0a320c3c67182cd0d661a2c1608ab9052a1e1e6108f728eeb3eac3bc87710cb63b1c3ba83b907820efc4d5878710421f043df896b12ba17844c248219f561dec39b87790df21dcc383873d0c8d1ede18f8f548f0f3eac3bd87370ee23b1c3bc865b0c461edc3dc89310a8e2af47998b9f21be08843c38f668eeb3eac3b88ec70ef2196c020882102b2200c402877505de25742f081ee90433eac3b98707008223341a788210172338c6188079098e1212466cfab0ef61cdc3bc86f90ee61c1c39e80410c8e1ad245dc3bf13fd146602083a50c7a146446e48af8a3e34ba078cd0f01e1083e279820e8fef03045e044a98c5a12a23b3c1cb0ecd071650681c48f3b1fdc1df83c1126d16ae2d583bf1f8d16ae2d589428bd70e9454945e9898e18f43ce87790ef6196c39b8abd21be1ebc79985eb0bd207dc72048a987820ee44be48a78172483c4138bbd146d22361dc8b0690b70ee47c7483380f24232418c62915b520ae0e5881d103e05b450186390ef21dec32d8737157920a6443909310bd209e16e80a1076e42642598e5c904b3eac3bc865b21be3b3453083c7149d208639e8e1f03dd1eae2f19098828f0b747d587790cb6051a3bfc8a7077a23323bac947077a296a3b4c53b1dbd1c764d1917b13591c6e05c8a628c8f16d432346959ea226c2328c5ed2295191e3d784c31c3e15042a2847d0dd61122303c56d0ca116866848532890704847be4435a2960e2e2cf910487132d8c7d98b5c86b713b40cf8389071622ba13fc39b0b41007600e812f1955042613f834f04fe0d6c08484830b8a0a5421a8fb68c0722a40f7448389060d6c32344e386be138a21ac5c5052a3a3c1a685a9086a181a241c27f069e120a271c0411255120e020892b06be042213fc10904fe180c219c5c51c890f4665284330a21) (ReplayFast.packedGroup 6 0x329a118c125046109461fb8b7906c64142109cf03069107e61cf85d8828b119465240018082000208bd1f9005d01b60498ce308fe38c2000c5c10001019e0f681e9022e3542000c1d10002019c049863d0ee601b41168235028a0fd48ac82d722ce458423084ad0bb1051639e917103a200040338aff07ea492c43b406d8002074403680670c7a1dcc39e90cf038a041c08e840922e232940a282db002a32d20a2c09303de358c8a8406783a2019c03680010af6051403d83f307ea08d4119822d024207e4232814788223c720a2c1d100ce08d41168001028a09440a3884921ce122c0f5414580020744033863d0ee61cf48b8806d0822102411a822d023a07747b284ef194a180c92d83ed07e60dec67f912b028a3a5c8de406783a2000403681c50506000403681d1060618f43b9873d0ee2019c2bd8f210afa15b410988492322119c2458cab050207a427782111db1084e1378f210426171c19e828903da079c5428f3f035247c42ec81730bc6249448b8721121d0a260e2811d09de14ac374806f0162072478c406783a2000403681c500ce0a0e2048f1c838b04bc8eb406783a2019c0f682510af62a14424406780020944137806700da07442bd8125023a04bc92c81c509de02bc0e585570a560a0405880bf043201bc21b81e10dd20b4463f82a9056a0aec1d182831f120a22140c1c903d23c64542830a838b0004128826f00da0744097811d194a051631e87711092092c23385db19fe178c35486a1077e0e22033c06d03a200042bd83c5067e13040a2807b00ce0f6c0908f19038a06a42ed85e31d9a3f4c274877d077e28820a2c3c503a200047718f411af60a040a28cff0f0a1a841df83b9142e27ba140c281119913060e884c100f60f641d7c3af001113061e2833f050218dc01384c0867f0a0403681d10002049478a8de501120cfc285812100f5142e0e8800100da04946f28f1507c2122c57288cc867f0744036812503ce3e9419f807b07b2002219fc1d1000201b409281e71f4a379478a828107c20cfc24585dd119913063b886d31fe2235c5298f1f15210f4e1dc89f280db15ec0e8800100da0f4c23f809319c6093431e87730e7a44fc57f910688ff08d41168093069e338c8ac82d722ce11845bf8dab0b2e33ea1e9c1d1000201b404981e907a63e941a7915887a70744000806d01260f4a22ec82717490f4e1a78ce307ee0e94718406d80da0c0e0e8807b04a3180c31e8b210ee506be2cb85db05c63292090ce970605027e09091d680db00040e8857b013e01b4119822d046a0c0c74b83f3035d07e62ef82e31d86493c700406d813e074400081f900da0f6c0d985eb0b323c741a185970bc618f43bc865b1a7101b60fc83a503a2000404f814d0c7a1dcc38883d308ba02cc05a80891e320d540368d2707ee041c7d285db0012097c128863e88bb027c0fc83d30c7a1de432d877103a20e94000814d0606178c74b845d07ee0f147668fd3145628fc3038a1488bb178c1a18d3887a718f43bc865b03a20e9400083bf18420f4c0448f1906aa01b41fb80ef1f4a12ec90d85da87a718f43b983030bc60f4c1fb83c51d9a42fc2a643d38bc60d0c5f841f9813e07440fc81b30fa107e60e88001013e07e40448f1903da0e2e0db8e0483f318f43b9871103a2000404f814d06063a5c0fc838b1456274450a84dd11950e2e0e88001013e0c0c74b81f90bc618f43b8814d06f61aa443e83890a3e142a1c4ca170f7d0c0e2ed85d9247215420fcc3bf0002074404f814d06f607e4181437b8aba3e849574303877e18f43b9873d0b6a2ae20fcc14d0fa221f40db88d50bb21ecc2f186a90d42147c287414d88ce474441681bb202e32b204fc09f03a208d4116821b0002051c31e877b0e6e053467f80f110d2231c4e2414d8c7a1dec39b83bf07762984535886914bd051e23391d1004607e474b87dd029a007c3b7853722fe45820a2c46723a2051474b876e813f000404f80af88ce008c12581f8813f074431e87730e221c8c04f863d015e1dca0a2c467036a14da04fc3bf013d02be391871103a202bc4e389d1138627544e240af8e461c440e883bb19fe03c452e89d514bd029e46f89c4813f0ee44f689ef13f227544f4400b944e28da000c001014e0bbc0e8800b10c62d9c53d8ad510ca18a41dc8b1107162dcc31e877b0e6e1de432d84c0801718f43bd87370ee21b4c3bc865b0ee61c1c00080a705de002c1d3809f0f5e3ccc5cf909321be12940fb831f01aa0d247a286c700aa015c41b86dd07a60dea04fc1d10c7a1dcc39e838b1c3e2f72005c0a70002002c0e8809f0c7a1dec39b87790cb61dcc38382ef015e1ebc7998b9f2126437c1dc84a503ee0c7c06a884d1e8902be053800100160744057809f8c7a1dec39b87790cb60bbc40f881d155a20ac3d78f33173e437c46e84a51cb1002e31e87730002029c177800b217e2d3a005c63d0ef61cdc3bc865b03a2072c4a9886d10de2e2456d87af1e662e7c86f8abd094a05143db400183a2029c7d58773028e1dec39b87711d8e1de432d87070c460bbc0e585470002002c04f830307160e24200c1bb0f3d027e1dc809e8607029c00581d103960bbc7d587730e0e1de432d877b0e6e051c3b88ec70c46151c00086d30e7a100401384c90c26489c18183b9070220ec2d143038772))) (q (q (ReplayFast.packedGroup 6 0x328c108800700b509be26492d482b714842ab414b9d3e2ac208fc7550b8e39fa04dc11f029609ac1cc80410136054e0ad8108823f052c00d832f18b60124639826b06c20e641b1800d194a07e4205840d121a042408f414b86be052c1b1836104de21220a5c36107320c9c1af85a908d2052c0a983dd0fee47dc6f6827e84df0d7c13783991bda124c084851f051914de11a916684af14dc7cc41a38036262c62d834f04d6068c12b467d91061762335c4130c7f0b74304c1271e3916ce5bd82dd09a2008c2f0437d8c5e0df436a8f28887b0d3c135863e879716cc66085ed0c2610f41e590288b3b170c83145518dbe278a2a1c22f1c75146e18d8d0489a7035417f8348894307b40f480fd24cd10c602784d284f3104469e417f82fe1a745d74245848a010413c42f78ade3b4417b87250e4e1ce4385857d0c1646321f4c5bf22961d742c243df8bbe1fdc88742738bca09ca1d1c2550745014600d802323a2119c34282d700a22dfa1d1c04114ad0b3e46482cf11dd0c8e2218e62850b1dcc3b887231d8e2082065c0cb0cf908f66e580d3047a01040518dd306520e8c2c582851eda198c7e6816d1b9a0c8c2838ca9017e42021d1cdcd1b96034c126804100a6018c86a8cf51b9e372424b807707461fcc2838d4b064608047a143a384f60b041948dd3096e3b9a191c0d300c63f340b68c0709de0134926417f8d3a05fa190c2d706250be6223844118e10b966868c4102e2353a148cc2f1b42110c6ce423f80a60164632417b9a26348a096c4c50ec901462568608806b01442e18399006a0d7c00b851d1d0a04b479f82bd056e316c90481cb125504b61cc8017006a01442e1812d073205ec1358ece82f70e6428e8c6b0b863a14055835f07d605ec1728d2e825b1474742840f0b0e0422028c0170a3a0e641938050823f1714028c28d023e0c2c4ac4035802e00d4155829d0b1100d611f8017073204b428d813918d6072c02882910b8610c4152829f034e39346f98165006a35b42708dcd07da078c7338ce723e633b2148c399052a25641af8468825b005c1cc82910b861474207812c8523005c1cc851d081e0a3675d8542847f005c1cc922d0a3631ac697828d0b863a14152829f1c9a04246f980d1052221dc1af88531c7222c411f4291802e0a5433586250b860e6474286370ee23b1c14f81090d8222e417c8e87216e02ea146c51b052a0a441468399120225641af814b00a33594028412d825a042217cc5571d062414350810f120e2e045be8b8882f704e41cb908b02f603ec87d42e59c2a0dd41cb8e672116368c35b88951c7237348fa8207201d084e48d88c8833702741c4412f86ea39ac71e8d310646369a06ece0f0942385a064c375189a318c61786b718b1005e1cc851d002e072c06483df07ae1a1c2c5829506c203740cd8f3f06c607b4933812f00de0e8c1aa82b72411066e1cc8dcd04a238546358213019e0d3c8fa8ca31c7212440cd425183e607c46b6908b1b45084e1ba8551224903761cc8e1507ae0f741ba83e91c9a0c6c1438f9b0d96037479f92b32411037670a8e4d063631ac16080d106920bbc887887119bd03261cc80dc802f14741cc8375002e3cfc673825107ba0f7c1eb91b71b9a0324190858b052a0d8470a82e505de0d3c726831b04250b961cc837505ca38e43c98f9b0d96324472682af057a37cc74282f90b8612a2190c51d0d0d09461cc851d01bb094434340178a3a0e64343839906ea0a541af836104a20f741ef80dd1c723c5c68a82ed069e32a425e91250b3a005c63f40dd84a20f7c1cc82951c2a31ac1ba8fed1f363db4365866301ba37343248d2f06c60c8206ecfe9047203747268c9119cd09461cc82951c2a0d841af858b06ea399c5bc82512516422c1a791f50d72368c8298e388d8322e42f6866a8d03187491d45698ad2302a2a8d08b0aa107360e68d91039a32ec68346619dea329413a85888cbf3fac6ec46518a823c9c89d439d8ca221a20adc4131f21026e00d898b18b6026c0ad8361073a0d7c1768363065e012468481f90a21026e32f834f04d6316c2678ebb1d9e0a341488661034e483c046809b0926147c1c9912a8cc3124c480851f0272350a32fcc5b01223e42328cf25227518fe43b81088c0f0b34877405184d6042400d834f1316316c7678051034e0234146829106be048c17681b90a9a3292301c5b90ca117ee03d85aa8b5311a47ca814a8867103c084426f84de104c65243278b8a3a3c14a85a9096e10cc65183271f6d10ce14a85c506c616a47da84328bd715142eec563218634822d1c4af0f6515460b281e68a9b11bc0fc81168a6f1e4470e452b96fe114467c450f86c22d52193c3df02c20e5a05bc5b1219217b492180b70e761cf41938ec70eb6348430986150a921d02285c31b182513a61e088b689830c4418a82450d4512a651988c9043e2502028c55700a2133c75d851d1d5511fe845812288cb0f0455f43cb87920f2c3a0446189be415221bc4090822354a1d1c361052a3d841b18ca5080616a21cfc4c518f50e265da8a69078225ea19fc33f139e0eec534433f877e1b8a04fc233013d0cf626484a8861742d48e8802324b63e1410887dc8607379c5f642c7858e06241cb42d19d2e176a15dc5e703dd0a2616d81168137030c04d8bb08507023400e4281979e) (ReplayFast.packedGroup 6 0x3822007c00f0146003c0658e13018a02d470d84990072385c2ad8403210213cc2838d5900aa08040568c4d01ce382406f80e9199236e43ab80710ac203b468b84ef009a03fc82180eb1c8638340e5832b04dd03b60eb8f6b244103ae05880b31e3a34f41f040e78196384c06ec60f1c3502b60658e130932031407280db01c638246648db9063e01c47c380ac807340c4007c0cb1c2603141758e0f01ca036c0718059092a11047048cc91b72386403880ad0cde19c401c8e1b063e19ec00781f103e6385c041cd931ab206241d6403981ca382402c80cb1c2612540718db901b6332403880ad0cde107c70686fd0d7e010c07580831c2e00e47088c610a421e5201cc0e51c12038c6dc80db199201c420f8e0d080a039c703803901b9020e0718db903ee020a01cc0390d7e01c40658e13016a0c641698783001e17246c98e170a6211da075c0cb1c2602d423c847b1c22101435e84730836381c2e4858705a6378a056c043015a11e423d8e11080a03ac20c84ef1a2d02b605680dd856e378a041c04301b633240718db901ca38240658e13092a016406280dd1c221014041816d0326345c0eb83f101d70d3412d85871bc5020e06d8cc900e2038c6dc80e51c12031415b8de300720bfc075866f01062fcc35d84791a2e072c09b40eb818a107c33c8e0d0632381c073c5d7066d037606d8cc901ca38240658e13092a016406280b508f60fec15b8de3007202b417f866f1e961bf418c845b1c0e172461140cb81c2039c6648c4d069641240af8e1b01ce03ac6dc80e1199203b470480c50cc61994333867103ea38541b88d1705ea032c27784030146013400a869281973134029803100e2383c06e844509de013420f80cb1c32383470382671bc602b435d84790396073c785911b1b25099e133858708f20914177808285eb3134018839d1c1e11140268e19099e11e405680831bc60bbc17a8587048a381a1ced0311c2907d60fa8e1486ef11e426743718cca19c41808bf283eb07dc0fa81f31c2e38346ac8505192d0d2e0738c4d01d636e4199ce150eae05b40ba8d1701f613bc0208e0482cb0ecc703415f9c2a0d2c70784a301da382418f80e7189a014c0708cc9006201c40758db9018a02c40af83330cee199c7bf864902da1d5c0b28d16866703ac6dc81f71f0a385a0afc0eb1b72057c0fb81f31c2e14146ac415f8696383c25180ed1c120c7c0738c4d00a60384664803100e203ac6dc80c5016219dc33c86670d8e3dfc324816d0eae0ccc2698d1702be378c27783711c090d3620d876b08f2197468b434b81da382418f80e7189a0384664803100e203ac6dc80c50caa385481885071c2e1d5c25281f71efd0cce6dc8c4d0eae05d48068d16865f024c44f84bb0a7d0c9e1cc83268647010454042f984d60422163c1b924b50a960a6807a85130c54187808d051100be6e1802305c6104c0174291a3ee376213fc08725363632091c041156e048c13f412785ba42640508127076e12cc7738ab4851b0b7484c80a1096609b47738dd882470b1c152812306962f641468b3f05aa45645b683b703762f2c0608bed0f460ccc5f54123858e0a3459f82a5024602fc0d983b717b24d8c16e84c90c0a0a941468b3f058e06cc1db82dd05223b0c5ec8af917da22047158e9506ee362410a90ad1d6615045e54123851a2cfc152812305f22faa091c32317da0a3459f82a517b230045e581bb1046048c856855322cd0c8e1468b3f054a0a4457c8451014246745f58bcb08aa2db45bf84bb17b20c8c5f683298c5e15045084323854a35943aa42c7851a2cfc152829115f20f141ec8bed0c5e0b1c5f082f917d622cc859878d0cb62f642648b510c250b1e1468b3f07b20a9416382f985ba0022163cbed05222be431783c500822adc1528beb116642cc6658789059a1d343f4834f058e2db48ac827e858f11440208ab7051a2cfc1e08455136646745e542b1843e0e72146c3b905190a9651e83bf05190a46146835f07722cfa146c041156d09fe1e089b284df033c80e42678b0e105a132c6330c562c0211ec3c1135d06962a28f9d1929050e02081ee80d719d41df8bf280b7007c93e400384660e941aa8ee90006016c15882a5057a050c6d98c3b047a36e202dc00304660e946e8835504663ba4001805b00d606942228441188106966eb8447187901ae02d806b055e12fc2c4875480d70d3425c806b250e016e02d827e80d712e415181a480070d3400182bd0546016c03584b9250d01ae001806b06aa0e94774805b14ed01ae0208355069e0e947748003057a0a8c02d84bf055e06242c483eb058e1d5473f872b04de37d202dc2af057a01ac146400387d60d541d28ee902da072c0d28491096a12e402d8053019e09940fa82231f7e1a9c001867906560cba132c05b034a12d41d283551dd20c8c732405b874a318c0d284b5074a016c1aa8ee90972099c06b816d039607d47a686a7047e31bc63382652105099e1d283551dd231a2132c32906560be462782a504c906961a68355074a08cc774805b069e459c1088215034a3bcc28a84f303ce041c13f816d039624241488fdd054a099c197920d10920e9c5fb9148865f3a0463784431ced099e2f185ad0bb2099c4078880851b12d477985891fb509fe11983a5096a328c10a90310349016e1a783550962)) (q (ReplayFast.packedGroup 6 0xcc01c8d5901e601a47088e0f07f6126c02c80131b7201dc05682eb0362386c0768e17040209f4816868f0d2e08ec37f86f308b610b42e491530bea3dd406880c71c12332418382e68093356470780131b7213e470b900705d500e601c83771c2500e625d8037802636e40658e14802700e401b8cc9002601540298d5900ca3132009c0130072384c2b080d700d2384424e81f700ee00c468b80ad0092076480e4049807200dc6648049002614ec018800f062e033c6ac80e50146386c18f80f51c11039601c803719920bac032c0651e7d028e20180a3096e40548b385071a9a4b640ae8bbb1e3a091c1b440cf8072004c709856101ae07dc0188d17015a033c70480f51c36039434886ab0b2503960188d1701e6004c05680e481eb0cac1f58e0c819f00e4709860f019e386a072d22104fa13cc7b78e0e819f00c468b80f3002600e4709856101ae07dc05686111c32089c05186ab1c1e1a4413e4039807201a47088013093a07dc03b80311a2e02b40728c4d0066033c07a8d93041a385407d852117fe3dfc007831722ce12b470d832b064a059470640fba09a383c0728c4d0062345c0348e110c92198c37e837718c103d662680311a2e01a47088bab002503960328edc807300e406eccc90107123426740139c2a385c0348e112062383c02c849b01ca384c01b82eb088233240418e19057a0adc7048de30026383437280dc8027035c264801281cb03b470b40378062345c0eb8036810707c40f98082819b157c2ab406b832e1472034ce150062345c0348cc900d63bdc072803703ae36e4065d00505d501a6007848b22622a1413580cb02123aec7094037806e00c468b80f501e63564007803b00cb062470a4037989a00c468b8e13019a00dc05680690cca19c487b80651c2103d607a8e1481f30fb470640f59c2603340188d17006e02b407a8c4d01f2384487890f681f303d40358ef705d503d670980cd0062345c056800f0086401401d8db90312356407a8e0f092a03e47088405020201ac07d410183e600dc2ba822508f21b0a07dce13019a158470b84b10572364c26180550062345c01b80ad001e02043c181fb062e3d7c70640f9892a0154066803700e211ec1fd80810b0219cc33786910c9e1bf4910845b09ee13f42bc862081eb40146dc800f007606246ac81f31c2600c468b80ad206203d470b8ef70ac2384423d857481eb03340188d17006e02b428185071c2e356407480f30d1e19c47ac8081022a11e4272804320490186201851500c21472074c0311a2e02b4279850725563562032c00f00ca4c5c175406b80ca01ac70980e5890e032a035c405097613cc0188d17001e0bac70a80431552401401d8513083233246dc818908f219746ac86730d224882032c06b1dee13cc67a84050062345c056800f1c2e01946c980f901d211e4243848b0086384c664806f006e074c0668d1f0102107433989d30d2205540724065880a12bc77b800f02023b942908065262e384a032c4f30062345c056800f0976125c07a8d5900ca132c2b084c301f636e466481df20fd03d6018850701ea13c438141019dee13cc67a84af080a00c423c84870916384c66480cd092e03ec6ac850701ea0404278804313a6107207dc0710062345c056800f01e608047ba8c43062e1a3c65986710cba36e2074cc4d00d63bdc27980311a2e00cc0568d9301f211e4243848b1c2603d466480cd1ab2074c074808081f314d4772406ba532385201cc0311a2e075c01b80ad1ab203cc01c84f300d61a2408a84e5159101ae01c80311a2e003c339865d08f240ac81d9224807300c468b80f303ae00dc05692210d1e3bec7ac806b0225004e0188d17015a003c00986571992089c177800700721a9a07ac2eb0a0e3852075c4b922cd03a683d8a9e818b03ec01f817d018900c670a803101d21452018c0eb1c1e003c70a8781189a00c422181368063385427980eb1c1e03a462680f51c263f646ac80311dd636e2018cc4d015a123466484871c22111424d83fb018e0ffc23c8031085a41240f9866324fe1a3437e8761029e116c07c86330ae617d43a34031989a031c01880ad0cd903d607584431c1d03b60078ee881d703a407680ff01d503b607f80e9009a3f6c2018277194a04ec70a81cb01da364c056800f20621e040c081911c2e31346ac8db9019e15c41238669019e02b47e68de281db03a40268fdb01fa100c20c80eb03c2274c82b40eb8082390a074c4ef1c29039654f8d588197003c8d840ad9c2a032c6dc800f02da02b470980eb019636e48e380cb1b7202b47098fcf019636e40728c4d1a2e05c46ac820701d202b4709816d0956129c29981eb020207241af91f081d74d8c11c40e982da03b40568e1302be12247088479019636e407581df1b26078c68b80f5039605b40b88d591c2a03a407383ed07ea385c7068e09093a149418e80d10c99057e0568137899e384a076cf3f189903ae0568bfd1c25039e10380e681d3032c6dc816d040e07f470b80e78a0a11fc2ab4035808200d2056c0ad01960fd46dc40ad8976032c6dc816d001e1f9c01d8c4d05d60b0456e8e1509de345c0b880ad1ab1032e0658c4d01cb05b4007803a8197018c10d8332818b010409d40ad8206141c22c40399c2201dc20f400f9c2a032c709800f1c32111c62680e50c22) (q (ReplayFast.packedGroup 6 0xf679f823b041600f476e84f1053a33740218744807b082c11d82a3054e010414e92c509e200f466e8165000234bc8f988c50d8a27220b2c03d23e60592105c20b054e1a1a105c20b05563dda105c297016600ea0b2c1651a5d03ae10580ea84770a8c14e92c51dfe0a8c1538041053a09ec1fb83c504760a7479f91f2847708ec4f18a33148a0df429d854104ae0cfc8568a28847700fc11d8433019e40fa11dc001047628ec50d8f2e841f148c1078bb684eb03b4137c3b90201099e65883b684cb1c343a84263861a30e4162425b950a14e211dc9df0002278a11cc4c902bd00262ed800904da0a42089c1ef0b8644fa080c8ef020208e447485b711d6010400d811301d904063d288f10476238412d87790cb62784476914b0bc6176422880270ef61cdc3b98707211a0404799425b91e23eac477423b847623b447788f10146009a11dc8ef0b8608ec47188f111de3eac01380830e3a239211dc239081e23a211cc23911c223bc47885c11f561dec39b87790df21dcc383873d0c8e009a11cc8ef0b8223c43118f7311da1c744728fb1004d044e1df88be814717242e180a3008203b47d587790ee2196c76385e70b3a45ec72d861306860ee429d84bb022608e447b86590eb108e602085c90b863eac3bc80ed07723ae408940a3808203b42e485c31f561dc476387790cb6179c8bd8e5b0772480c29d83c1022608e445580a3115908e66b288f3215a2382115c5bf073d089e1e39144844b13242f5420d8c520dfa086c10d056103a631280e883fb17f4957416982da05a20fac57b045504ce015813283e70ee401341cf83e6009c0e78aa71556020452791ed155907ce555808100022a940fa81ef0196075a093c1270519073e5558081000207cc55240819556075c1af81cf154e006c0408aa4839f170c0eb858b0c4a073a0fdc65b0e1610d20facaab03ea2a940eb85c3208e2ab20fac1d700362a9c0eb898b059a1a2c55541f38036075a0edc5a7188d075e55581b183ae06c455241d783ae1ac403d80f083af1ac4556862303ae29c42078d410ee603c438882a51bd5075e556862308f2076c0eb85da83b7076c0848587155a29c431184c50c3e2e7455384212329076e5388aad0c4617640ebc5e30a9d073e01386390ee23b1c3bc865b05de20344088aa7155a348465c85ed04060f245f88741203102a604d81ee81032aac2e18aad0c463eac040877303de1cf439180f50362073c01383bd129a02a40eb81db1531073e5558a8d0c4e02040f78aab0b862a3431386390ee23b1c07a81b1004e2ab40e78a990d42137c952864481532aac79085b501522a9c12681b103e30e6414a8ece83b71c440cf803683af073c55541d388ce47447308b7e839f0bbc07a8027101a204455681d3039e2a9a0e9c5c31f561de432d83ca839f2ab42e180f5004e0ef44a68fab0ee61cf41b1836107320d3c0d385850b22358a0d8caab01ea03c2040c5c90101064e06084708323170c0f7881512b9060e06385b282fb102c3304027966a009c0208a61078225cc21e80f0804f01045978a61004e2cd42e0817d11ce30c40c181070466433c8654183966e3eac1df877313de330c8a8417d966a010459780010b82009c530863d0ee61c440be840904f105f68dc8036804f2cd40208b2f000217045838a61166e188c7d58c25077e3dcc01387730ef200dc4f78b3316621cf432d8585049a0a548a583990bc63b3c28784bc82cf17b42db902882cb23244e7810f1425057e2f381a482bb2f6c8468b7082ab3da45d440e781ce278a0a7c10b135104de1df88c8822b22dc02083c101d9044e07683bf117e01ec0b3410183b60d1207dd26b22f10146028835a81f30d1431b40ed91b6237431180f9119e131407685c30a9e01ac0b385e303de42643bf40f991b6170c46e862311a61324787806b0a7615040f790b511a103d61af800081db233c2e181cb0f42234c1a2905881d318ac3188bb681cf0e8c57a40e5862a0c3c04882d9194903767d2831081af3a5c84c40cf9e7e1282065c26b0b65031e050826304ea0d9c2378ca4815b0b541ec83b68147431413a809119c5023e6b282a48107136c14240819d1a07ba035c5e71f7901a61638467091e2dfc1b9808f08460b7c01140658856265a030c233012607a41d2834f070a456202ac6250e5a166a024c08d062100de5c38039006e00045c14037970e00dc50582f9006e282c0208a7f1aca263201cc35f162a0ee40208a7e806f01048ee40318c4a0992009c1f909621a942aa8db522ce0b5c6ec400f8072003c70a8013189a384c06980311a2e00cc01b80ad2062385c7e580e8807300dc0308e14801f003c77080368027385400990051b7100de0098db9007200dc02481831db9012601b80490396004c6dc80390062345c62680331c2a061c0d88e1b00aa020c664806508f2020407381eb07da19bc70b91f11c1a1b741ba83d480cb133c01b4055818e0372024c0131b7200e4103800f0472061c70a4039809200e42798e15002601ac6dc40399c1e01a470883fb0936356401c8065085a015434786ff08b61724051858b0175028e70780691c220fec24d8d590072019421680550d1e1bfc22d85e51c3501566ac80311a2e004c6dc80ad00a901960188d17002636e405686ef1df6015694e80f8809301240188d17189a) (ReplayFast.packedGroup 6 0x1dc039804710f2017c435852d0e521e3c45180ef0236212c1af88350c5e19042f1815121324344450411b877203ea077c047111621e42a088a280bf228c07787b500be206c08d8047111603bc3da805f103621e4039807721520ee442587270e9601d479088730a020efc2e985e30ff2426445040ef9116011c43c807300ee01c403a8041103603bc10d821f0f9e228c85485410e4e1c2c3a583b91096424c1df85d310c21fe4450809321320b7422e838319ad03be023888b10f2010440d813510d601dc07782f110e504d60878f2a81df0104077881a82370f043e740ef87821f3c00a8150808f010440d80ef008e228408d87cf1116228c03d835f106a18bc0dd88a300e601dc03880750bce04d46668861078a024c8ce83b7183a32f2023c0411036046c3e7815d052606ec1df87f905ba229c60480471e39057602080ef103505461df87f8826b01dc03880750e0a423208dc3c101f7010440d40ef8772212a06ec04114d9036e1448fbb022d03260648001077e0bbc1ab81b106be036c797877b0e6e1de437c87730e0e1cf41df85c305de191c45240db80020efc177835f06ae06c406d83bb1f66297a06dc001077e0d5c2e1871d0baa07ba064c00106be01041778cfe806747c413340259b5a255200ec1f3039d005600e801503d6024c00980dd0346037400e801503ce08b402080db043607ac04380931e4213c43f7803300260bbc796926d150a096c20181630a223e8481d83ab0b5e329c71980a10192000431e825303b61de43b8865b1d8e0db401240c99d7615a406483310ade249a06ec01d002a0fcc0f340db803a00540f383f3003a00540f580930026068c00a801d03d6024c79684031e4213c43f78033099e054200ac01301b604c406e811d01de49ac00a811a81df004c09a836881bb036c098801324d6004c06d801d026204743f78ca51576092c196898b01f5036e277801d0fde004c78e8f21023a100c50040d39422179c30d8d28804b204c0c88ab2803b0d3c00e802503ba0784009806f81ba0fda012c01d03c20d3c188801d03c20d3c09881dd023a338c09789cd056600940d982d500de459c0778409099d01be00e81e119c604744e682b5056610bc27784090f3100960098368803b007420684090042010400980251c66010e1da925e8067401403780db03d9009600e8403081a1014204802100823c8400991f1069e00cc012901125663632019cf2123e214441088e3303763e8481b4025899e072c2e3875506ba00940008909053613347548e9b190e397c6c38e2900ee126c01980d102e215dc22b892104021e12012c4cf1d76321c6c3803302e2138447c89190532136200ecf21002600940b0834f003a106c13584cf008247c418a810902ca077c75d8275003f10e4172401d802600940b0834f0082072c279801f011a0074027841500860a0c0f6830d0a42086c17680c104c6219c2d785c70a66162c29d80d3000218f43bd873702ba1e142b289a482c30d3c2088093025e04146524025836e05840468025194905861a781b7139a0c520aecb6b1e662f5a09ac2470afd04be7e1831481933aec06485690ad6472c2be40eb808a338a026c6a3061d004e026836306c2004c075812f194a124c2018c351e7e0d3c1cc83f7066e0e441c783dd061e144414082c8825f03ac026836306c204bc65284030a1a0e441c38c5c825f0d841af804d09de07b40099211049a09ac1af835707120d7c1ab85c31e6e3b4c60d40eb86c20d7c0098430809b004c1af836108620132069cebb019215ac39887330e6a1cf438386f70cb61abc75d81f50b7e11248b886190c261bac127815c81932f6c5ef8b650eea2f52026cd3d06c20d7c0098b5507ea013420483f926c2197a026c3ed07ea0d845aa83f304360d7c00981cb046a01342788409081a100c064839718720c3c188822916f20a7c3aa812e819301bc11f84cf034e072c1b1836106be0dd417781410726141400785a1195607c407587e7019216bc09a8ebb0a2e034c1f2816122ce110c2488e631b3a1c0471a416181a6003c18b83410176162c1438f9b0d96110c1a48e48826b0dd471b8da10d6e3992075c3091d9d01361f983f5034e0d841f6835f0026078c830831126c230e40608397080601342828d111e910136277850880270d841b1804d1a1201041b08363002601346f485d90bbe329424984ef08064a3437385090a1a04d40b083910fba021c1a885d90bbe0c1425c835f1e9241841fb404d809a004e009826901d504ce2ed89030bbd03ae009804108220d7c0cd801d811a0074027827f0642030a009c36306c20d7c0098ca51a12100c2ec85df186a0b5c0b2813304fe356c655830703e2079c07583f31ef20b020f8c36306be0ab46ae81c882670d841b18013194a100c61a8d090bb2102409941659e7e085c037413383e2338c136907e80270d841b18d09041632941af8165047604cc2ec8795081213c42828f8d16f2004a11dc23b03d5082e0b2836306c20d7c29a820b195608ee68483090bbd082e1b08363194a42bc1af804104160e4c1c883871a12100c2ec85df05ae0c141fb821b1e024a1c2d783890c7a1dec39b8d7d1861082e1b08363194a100c288416586c60d8465281650422100c6ae416586c20d8c1af81c10392045c1d885310bbe0c243ee823503d9))))) (q (q (q (ReplayFast.packedGroup 6 0x13c065857b03e201ec122860883e3015c065832f0c7e2f320e8c9c501922a6a0d1c3a50345032e020879d03ea07c406583c11542074454d820103de006c54e86e11315080602b8623213219ac2f1854f14dd07460fa81f106be0742065c99f040207d40f8879d03a2266c10280cb133908163ce820100ae257c31487c305de16742f385c30d523b2c31c8203079a1de432d811522e508060fa835f03e107d61dc8d5483e325c41e08a5e83c7010455941e181b208842b541df865e01ea0eec5c320b21bec22641db968a179c5a140238a82008a0e9c4cf1d0100265bd8008838f13240e741b1a57a01da0d5c399115d069e00d898b0c0e048a0cdc1bb015a208c8b3419185660afc2c4418584e205420a7c33f00f6095a07fc14f039d03ce07980fe82f7098414582c082e32b1c5318b29162e23a43148d6082cf253c076871b039d059611a80b11b6a021c09780da82c7010479c405b8b1a016a0b0cdc30b4103be10d8d7c80ab17b42d8856d06ea416402a8cc102ce389476587790a361d2432d8f9b084a406424a80d901dd05762a0929081d71ab407541518826042209ec5fb19fd04de716829b1d110016002895c826b001455e411b800a0ff208ac0050e8103fe00284fa81f700148c940ef800a3032075c0050cfd038e0028f44818f301c0ce8046811b06ec62d808d1acd02de02082fa81532cac047c04109fd01d654d83b9165101ce0878f9680e30efc463405797a2015c0208aa307722cb41af800100e1015e0208057154501c61df8bc9087a28aa02bc3c1134100fe1c38103030900f6038803f00e600f400a8f0902c900f628e834f07ee31cc039807705de00f40078e4d00ae3b7418d80051b9a094473d80d51e8a1d0424880a51d0501ce0388041019e04e2038c073069e31cc03b83f705de3cfc671806f1dba0a748088d03001e3d045d290db00e233a403a8e5080ef010408d40739e7e0d3c1778ce303da0a74007807319d239446988c9d00eb442c2854073808222bc2e1890080e301c472986111d0101c6305860d1c95016e62a8c7d0b2a3232025c9b70bce26ea023c04101da011c025805b07820ee445b84010201016e0238927009623e448c89110f4624a2025c04101da012c02d84e88097012c0d5405b8096247c02382e91252249c020832f00f6084c167812a8097011c08a8d650ebd011e02080ed04de010407684e9008e247c02080ed16f604da023c929000a010407687b1077e0f041dc88c9116e040416e88a7144e09340158123016e2462015c2dd1de100a63258cce804747a42958731213d001602380051a82011c31180230082207a011c0470c4618a441c83b906be011c311884e800b00143b980230052011c00087711d8e1c1c36c807700e200ac4178893113218a402d884505ba012c36d83c508ba024c43f908d10b1016e03980752109012e3e4804107822052017c5e30bb500ae011877300521dc47638707008200ac2f1802f03de1ffc40f8227100219ac8608804805f00ac011877300521c1c03b8071077200bc6b2815116f6221c846885e805f1ea46d7866b0b6602840638a4280130b7433580088057008c3b980290db200ac020807300ea07bc3ff881f21324214400402b8ee61c1c03b8071077200ac846804b078200ba025cd6502a2426442f402f8f9a42643de402b910e42640134029808e00043a6870700ee01c403a85d31132010440f888f211a21946b283c10fa5008e3b980230e9a01d403b85d300821ff41df881e8047008c3fa80412011008e039804700021dcc391807700521fc40118041021210cc3eb87e107720f0429687db0f72023c3f240238ee61c8c039807700461f943fe90a90fd5008e3b88ec70ee61c1c01187df21261faa011c04723a2008c2f18339221e00bc22987fc80530efc02087730e461c1c039807700e20f0c1dd87bb1002075c8468805029a207c854880a800b011c05480c9015203ec002835f0ee602a41ab874d2122011c2e187230e0e01cc03b807101de00a41dc802b002a213c41f80270a5e4234420871d107500ae1dc90bf107900a63b9874d015242441ab80ef008e170c01490bf100d00a63b98357008e170c3bc865b0e461c1c039807700e2005440f8809039e14bc846880b03a62012002c35f073202a407d802906ae011c039802b04ea001402d804b01d60c2407f80e3013903fe03980771b3e41b46b440eb80e601d46cb906d1abd038e13a848b0009016e023807700ea347469583070612307404e848902f5012e0a081710096081479f8c2e80973cfc603400580e601c40028cb720da32bc0b8816f17ea32fc0719263246d00ae05480fb069e00ac4b092d0805701cc03b807100ea367c6cb8cb7183a016a014c773015200a402580ea80530d5c3a6909101fe00a4015411b8026005a015cd09005634f202dcda9060e226c6cc860f1b4100a6039807100ea00a402d813d0736004c08d835f19a2365c00e889b057248dc6de411b85b60b6407740ff86ae03fc1cd8f0681ff01cc03b8d9f01fe0d7c0e340fb808e03d43ed83b906ae1f5a054c0410ee603ec08d80a901f60d7c1dc813482a3359441d9093004d04d604d884682371d3402380750d16427440b885c81f7010440a83b906be2112077cb13108d017e0dc81b5005a163c2a6400b977a0b74005404781f6) (ReplayFast.packedGroup 6 0xb413580cf1512326c01b8fb302d60a9400840cf80ce02bc020826b0c7a035406780838c46073c0418f0f25620042067c067015e09ac06a8041005a296431480af00ce0984138863d0ef61cdc3bc865b01da147c0e78f0f0e36132429d89570ad6184c08b821b0bc6004471880cf0bb23cec44d817519050356020863d0ee61c4401680ed03de05842f3924901aa255a0b0c63d0ef2196c0e386128227043c075c3951f2d015e13580ae805b02bc033826b00ce02bc1388261005a010449585c30d6a16ac26484d71cae14ec0b08010805b019c08980eb015e01040b385871eee10346dd811d00ae152c0dc802c82cf10f4033411380ce10f402085c3022607bc09e81518c7a1de432d80410237071c8b941138082170c07585bd0c520ee431c83bf0ef2196c03d813d13ce27844fa40eb881e019a057c067086602bc033810901d635942e1804101a903c609e80f1225e3fba06ac07b0c7a1dcc64d877b0e6e1de432d86f90e22139c30e813d01e21324787856b0c261864224861f0a9217c406a811a815f02bc00880670212102c0a8843301d635942e18041035a044a099cfab106218e2089cf1d193502be033810901d635940a680ae81d7019c02085c3086604cc616863d18621dcc3bc877b09921c4437c865b0e6e15ac30986190892113c27681130ac607dc0ba80d50446498418f805901d504ce084840b02a23c72022c0451e39044e1e081d91afa073a035c4c900d5032e0cf8010816f13247d584d70ef2291c2a0865b0022184c2f191bf0e3101be79792da80cf01bc0008041225a01bc0338001077e1fb42e1808f145901be03780b7013a000403380411a363cbc1dc877b0e6e3cd47d98011078226044ba87af0a76013c8118160816f01bc00080411e6a032c05b8fb3002102de065806f0002019c4b185c3016d032e03780011a36019a05bc3c1099201ac4d687c106760f1c4ba406f80ce00041a7806f0126018443b824d016e0ee4065834f05de0004576887b004e2e942e1811517a5032e049804109923cbc3bd87370c46395c36b856b002214ec2a2821b1c6242b400a8b1e816f024c0008af717ae3b143b9877b0da21cdc1b7810709920de40f6406f80ce072c000806f15ee2f5c44b8b6b0c52130c31d86d70ee61c4405b816d0b860d1205bc53b124246e45c780150a3a38bc0bf406f8b86133c0338fab069e072c00082ef099a01bc03a80b716c2215c177808e816f01ac7d5877b0e6e1de432d862305de452c91385e30bde17c405b8fb30f5e029c00883b90a7642b442140b797a642640f940a78f5e3ccc0f081f701c501d63d688f7068a2452037c1cb02da08cc1d283f71b96392c1e280d50f0a3b340fb85f104461b341a44067808201d400085c314a218a46a087790cb62acc40987711d8e0bbc00281ef069e1dec39b87730e0e073c26480a702ce0e94787856b0a76150410d80110a6a42d4299806f14e6114403340a7839e0d3c0008ab3014e14ec2a080110a660a248fc846f1399029e0e7800120d2294203ac001008229443148d410ef61cdc3bc865b0b862acc0e784c900d6184c0f785e300ea3ec4008407593920f0c4a791d114e61ebc29d90ad1e7101c6121871e80cf01e42404057881a103c4898f9e805b04cc887819307bd0046020802d014e01d400880a7005a010402b807103a1015e00890590ef61cdc3bc86f90ee61c1c39e85c30082015c065834f016e073c033824d10ee0872033c0a70082004400090590ef61cdc3bc86f90ee61c1c39e85c3005a015c0658113043a0d3c02081b100da024c1198067244502de00890590ee61cf42e19215069e004482c877b0e6e1de437c87730e0e1cf42e180a700ae032c43b83b9004e191c58240a7802203d40088057014e170c7d587711d8e1de432d80b705de00b443a80051789029e05380b7069e00b40088057019603d416e8bc3177245645ac81f11f561de432d86f083e303d42db8bc2814f00b400880a700220d7c000802d03e22f142e18ae710ea015c17781159f561dc476387790cb6188c859859d22e628c41e783cd022907c60658a35016f00441af8001005a010451240a780820d7c0008a24805b00440c280a7016e00b478e40b78022032c21e8041016e029c0e7818500ae188c2e184c90c76187c26b8779153a2a2c32d85c50e323a9c30940a7808202dc00880cb087a029a05bc0110b860044065843d077e1f8c5118057011f188c7d587711d8e151c3bd87370992400478792270ad617c42a480d501c500460f8808f178e0104550801116be13142df824d016e032c02b853f179a229c61441f180222d7c0478bc7016e010455083b9165616fc262822b07d2458c1a18079174a2f342f3805681533c3444e86ce811f010405b801116be032c2e58b7b179a2efc2638c5b034e01e43a9870d090900460088bc70196359405b401180221cf40478b2b03e216fc2c2824d0152134451441f1811e2cac0658057179a077e2df81de8153095410040118b7e02a43ad80cb03e2004404980b68403010455040118402032c02b889f091e2f34102916100220b840fa91668023015c0658201113e2f348b0848f040a0fbc514857b005e18541a181f50022459c2e385ff0bb5081606583651e3208d40db917d03d9080602b84bb1db645cc3098583179907d61168d5683e3)) (q (ReplayFast.packedGroup 6 0x33742e28271013a0bcc18085d10af203ec09b90db012a00a466c409d8b8601044de87d50229022e2e18fab0ef2196c8b9859d01b21d242f982410d1501ae02a80410b56015400081e300ae01a6020835f0d05015602080691512015421e813d008210f467f809b14b218a431d87730ef61c4439b80cb0082073c0a6808b17ce29ea034c0550082073c7d9801100d214ec04585c300d607ba045c185022e098485a810880d301046a481ce80ab0104000832303c6204c0e78f2f0ef61cdc6028a8f0116298c04e805514e6131c79987af1e72395c10d853b069e004406d825d0511015602a8011256201a204ecf2f0ee23b1c3bc865b0082170c0f783bb000901a6797877b0e6e1dc476380410ac6396c25d806903dd0156797877b0e6e1dcc391871100a9022e1af806680bf3cbc3bd8737098e1ebc72b853b0219015689d854109b6041c075404d86be3cda01cc0b3017a0b84168401786a636d451b81bd076d003e0f78ddb077e01ec4fa400180720154007857b0082022c04e801500020d3c1af8017046608c409292232046079c241926d009a017c6a8404d869e01dc026922280730004663803900aa0d7c58183b901b900e61af804120b21de432d87730e0e170c01c84c721be178c07a8a8922f603b40f740f5a0b21de432d85c30072437c2f184c70ee61c1c1dc8b1d22f62c64076c5d908a211f202ac0f500a90206204814680ab03b482c877300aa020439e85c3001e057c4ed83b902024a9a0afc0ed20b21dcc02a80810b86003c8a883b916420406661897881db0f04040405580aa022e2e1869480ab003c000857b069e21dc02a807701d90156007834f061e0b5c43b8001011603d44b0916703fa00040408ff300aa22a2076c08106d604041dc80f501d9052e1e089aa8203020400083b902020f041af896c8203429482c40ed81da0402040d0590ee61cf42e1800f069e020490a88768103010400780010b8602040f7904706be1f12040c0010082003c2e1905901020d3c1cc877b0e6e1dc476380f50f8a015406883c507ee086c0a58b790e3a081c008837b0ace1504901860f1c9d052e53283bd12a103462e18ecb19fa178c0a540c98a660042007c15f01ea032400783b90992009a064c0c9000201541dc89f8801f41643bc865b0b86184c2f180c90c320c7c07a815f07a600041cc80c920b21de437c85c306ea0a5400785ad050e10847cd86cb06920344226415f80020e6402080c920b21de432d85c306ea274402a89cb052a003c0af86130c32178c2f885ad050e10847cd86cb069203440ee415f808213240eb41518a6a004202fc1b900be32920a5d1d100210436856801081a72bf43d18ad2819f057c0b38041156208f40a88bd5019e011c00880d317d200540868b8d184e2da2067c041156208f406780d306be2bd40088f2104662e3426d807b17d232645f280110ad228c482e878903524762067c01101a6033c7908b8d09b62fa41af8af50c5e2f5464c814b05ba00bc0bf864081a705440698be5175a2f5411c8be881a701045d680d300222fa45ea87ab09be32540bfc7890e46146405041678082034e067815101a601043578be917aa06ec4c7905d02ce08cc48f4135837642b48ce805d015a208c19a896e81a72f5409a80d31675057e59d8135877204d2069cb69098e2fa40dd805d17ca057c5d690ad0a7214ec2a984511b7e177406981230b5e43aa02ec1bb05ba0edc513805d146d059e0868161812600440fa81bb015a208c8b3845f233904365c6810d004626ba0a8ca39008237ea09ac041156104ce0dd849f076d0416099810517d104ce6b289bb00821192082c10500822afa082cb99020a041c0888d79137504165cc8c3f0e861c5c89d90c700222edc8ba83c11376024c0fa819a81e716fc19740a78f5e437c5cf84a5063e029a077c10f0ca103b63b3896d021e2512075c5f90a51033e11e8ab0811f01cc057808f019e065c15040cf805a023c31e87790df202bc14e800f055e018c039816d00ce161c227844b1d0a37447288495032a062428a831b1a6235c427980f2811f023c03380af0b0e3a12047c07302da00b4057824d00ce023c09987730ef21dc43bd86d10cb61b4c39b80eb047e00dc1df83c101da033c0a08187041a0f141fb834318f103b64eb895b026a359456640eb805a023c099877b0e6e1dcc3688073015e093401b85150a0e033e1b7810701de0672047c073005a02bc126863d0a2a1dcc0758107011e013c0d6801101da24242818507019e14d4123810507a103b6267848722ea14cc7e792b6819f40948ba855a811f019c2c380ae80e7170c01680af049a019c067826b00e64a8c31e87730da20dbc3bd87370ef21be401b84c90ad605d42268059077e023c50a407380e6188c3148fc880e701cc69980ed077e22f2076c63d0ee21b4c1df8381011e230a06ac4c5033e3c3488286eb1739033e057804100ce18f43b9870704d6033c06a89d114f629643b184850c5227aa06ac04101aa05440f740d5808218f43b9870701aa03b42f185ed0bb20d1c53a40ed8082058206ac06701aa02bc13880410c7a1de432d87730e2200b407688830bb20f7c20c85e3249206b46b9914b128e1ddc00840d5808218f43bc865b005a019c5258a8914da18a44f0854f0c0607bc2f1867d1505033e0338041015e) (ReplayFast.packedGroup 6 0x359408781cf099205c4008816b0e621d6c2b186130a7616bc6e1817c830f3594335810e802f073c00b817f8a761504028d0b50021005e20781cf0992061c0c4801100a2036c19e90f3002e0ea40554051802a01441de817e8313119c3e0830b002a26fa0c3c1cf019e13242df811706be028c3178f130bc600bc2cb82e308221c620c2c3bb0155060e28e843682ff005c055417182e2059c0118d6501a2131c613809d002a036c0d2859f2071059e3d180d102ce35940b8c05102e20ef4055416782ce02742a09199019d05c600b802302e205e61af80a282e31504518878902d71d3409c41678f4603442a0823901b6004c051862f1032103c067401785ba019c017835f014618bc00b8011014211440b387890c8215040e74127869e02e412682dd1316033c0918787024d059e0338723002e00446cd80db02ce005404e8d0b039d059e3918707002e004416e8051039e42a40d481d5076e02b484683db01a22ef486c9166802f1f0400b416380f2044c06880550602045c0eb813706be028c31784c702c6133c2f185db0bb248e40b3807d03d1059e11a833507da0fcc78d41638c2e3c440afc6410a76150408641558b7e13148a5875b0e0e0fa4126834f0bee0c520a9c40f00bb16fc067401780ba02e416e8bbd002d017602e824d0306033c0a990990bc60fa20a9c15502a505660418c952066178c84c802282ab0f040594153808203420a7c5c70eaa3a920a3c1bf028d05361dc80768293008c0ff84010021051e0de89cd1b6a0392069c01b0245000600080d2819f00040674105800204120a1c00102a904f600081da804b000401241398002069a07fc00101fd04de000814e826b000487e40c78002031a025c0010095011e00080468267000410740e78002039a032c00100c90496000855082470004091411b80020c0a08bc001067d045600084a88227000412b410f80020e22084c0011bcd041e0008eba820300040a440fb8002220207cc00121b903d6000842681e300047eb40ed80022b8a075c001164503760008ba881b7000454a40d980022d3206ac00115a503460008a78819700045a940b780022d92059c001130d02be00089408157000453440a38002295a04ec001150d02560008a12811f0004519408d80022912045c00115e1020e0008b7480ef00045a2407580022eda039c00117bd01be0008b9880d70004587406980022c6a033c001157d017e00089e280af00044dd40558002273a028c00112a901360008996805b00044b340298002264a011c001005200040268011005a2fbc0288bdb19e2008c5b884c3205e2e5400a84cf1766155c75590f31f5e1472011c001005a0144049804d00222f6c5f78ce304d2008c78e8409172901360a180011a6a01340dd87ef009a4674000802d009a06ec05690ad179e14ec4118bdb00aa033c5f784b1066a28dc82e81331e3a2dc46df83f7098e4a4409187c70552169202ac04d005a0234028c001136e010431a404d800200a2016c04100023882014cb4300822c4a00ec00105762afa007c0011d76074a002c0ab05910006000800506be00b2000c001003a003c0b1401d803a41643bc865b001e026c193804101e100760168004801f0014016800f00ce0014009834f0082000400e804d07722a3c01481e2809b003c033800500260d3c0208001163e2cf4014ca09078a488c79b400f80ce01dc002c05f001e10f4041800f00be0014014810f0082013421e813900d50016007805f20b21dc476387790cb6170c02b843d009a0bbc01483c100aa01a43cd8005001e017c13590590ee61c44084843d009a00a402083c100a222d202fc04d001e0bbc014804100020d3c039805f012621dc557824d00da086c2e1863d0ee61de43b8877b0cb63b1c34d806f022605e45c78005171501be00780730082017c026806d0002248448a80a31239017e03981cb000201342e1905900ea017c047800f05de0d7c82c877b0e6e1de432d85c30002009c5848843014d017e0458001009a01bc3b98073013a0254490891500be23da04ec08b000201cc5c7803700be2d2204ac711001e01340148041021e44ec09a801081170004026806f011e1dec39b8029008200740458ac7162e23a45848b3d1d421ebc3b48b1e811f0ee4014408b809a00a40208001077205c2039c001009a010409c88fd00d701340d58072809b003c026806784d6054c02b404d80ce0004020804c80cf00a41dc83c102da003c000806b069e0e9411983f7078a019c2e1835f167a009c421862301a203e4584406b80520ee40078001069e0e9411983f7078a019c82c83d70ee22cf459c8ec725990156007843d0105003e007802906ea01cc1d285c3011d003e2e1806b00aa0d7c82c80290772010400783bf01161dc476387790cb61f64002405580aa026c035408b80aa026c020813c80d70154057827104c200a4020806b077e291c4f289dd016e01ea035c79700510156033802900020d7c4f8402980aa01040008029009b013403340298052015c04d804120b21de432d85c300d6046c0f7408380ae01041af8c2c8053010402a802903de05ac0358623039e3cbc3b987070e22132430f808301aa0562014c05500d617242e18fab0ee23b1c3bc865b0ee61d34271804112560e9c31185e70b3a2934859917301b2080c24b808b1c7e))) (q (q (ReplayFast.packedGroup 6 0x400381ab00561504000807b06be06cc0d491350e4a1ca4389878f077e1374690805f008e048c7d483a5046604841e28f52800f0104000807b00560154033809d039e001c2a0835f0006028c0d481b3036e18bc89a87290f1e34840af81230bc604840fe81af046a02241aa81791f76027c28f8cf6805700cc01540078082027426d81cf00ce150406884c7000201ec1af80a30c5e1ebc764872f08a23b1c2ec85e302bd000e1af800100f600ac00180b5000e00dc0f3859922ca07f4091803103fa048c1ac8f1d035a07e420584090eaa033c34f856d031e03d47ab40378002001c05f835f00f600dc1b2802b03960e9c1f6823307ea0fcc43e81ad0bb217f425c82970a2205fc6b78e4f1cd236941d080f7063a3f02003c00100f611ac47a4003800201ec01b802b003a07a400180070112101449d4003800201ec01b801d0b32079c0f4802b0092056c0bc80b106b20f6c10a80991e3a0d9c3b7840907c604ec0cc800307ed0126000807b006e00740f3859903d20124044806f07ce0654015406f800201ec01b801d03d2079c2cc804901be038404480b106ca00ac1fb836704b21dbc1e8817f00de14740838eaa80df079c05881e901be0fdc12c81990ab10126000807b006e00740159167013228dc1ac83671e3a086420484d5027603142a1818108163f6c0bf8e9d1d56110c644402b800201ec01b802b02aa004201bd239256a0eda015c00100f6002c00e85991e3900761168536801704e400840018156002c084802b0016030c067801d0046179c00080b708aa149c3f480dd0e9e005439c8713006e440c89d836d06b20022000c0230186033c2b785410f460124065801501b2136c00082cd1e9e0d7c06a40018a820edc1e2835f248218bc00040498f46137c316913302b10076086800b8056030c06781a9036606dc039834f00fe02dc037802305ba229c5d2802f009227345de85df001608a4280840702f20fdc06e8511074a0072037c56f0492179c22a80f1233e01ba03fc34f0056030c067814f22b2008c16685bf027d01ce06180cf005606a41af80730046077c03f4083802a4af40c1407f8046150400087a30bce28c4280878901961c8c00a910901b101ce1af802b0a8206cc0d482dd0142426422885e321521ca43c786410062021c091406f802a00da015c06f00e6041403f80ad104600ac00881511b7e34dc19a84b103d228dc1db85a5060e16b415483f680df041404181bb0186033c0a480230ade11541af80410012058400a806f09b6463438487390e2613ac881416182fe01d40998460829301cc086c2dd00160eda039c07f036601cc16e808781ae2ef40438db5062101ce01981a9020a020c03980c3019e008c0868015029201d2086c08302fa01ba082c0730126053c0208161021206a408681ed020a005426490f300e9041601181050715043608483f5076a4562084c093008241740f5823306ce0204702407f81860434019807f0106024c0a7905d03d6010407d80bb04660fd408490f510ed01fe09180c3019e06ec03f80fb04110436086802300ff030c067814f0106048c0dd807f10b61d6c39e8889049a229a0a7c2dd012645641f5845c821b048c06180cf0b92043404180fb0176010413980090e2a0424037810509ba011a084c123002a1fcc084814e821b030c22a85c9019e048c2b681bb01f601fc69440c3837202ae019810d015612c400840ab821a00cc056882301562fec1b383650b32342400840ab8156030c8b341b981a62dec2c580fb004615cc6b2826b06be262c62d82cd00f2162408385d10b5e1d4c0dc870d234506ee2638072837302dc06a8329010506562678107032a39e20dac3990b9202ec00741ad817e02d42d140af877e0f0405741ab877e02520d3c0570f1e190c08785e32132012a0cfc041022d042e068810b01650676033810b00ad066e6728e4b05fe37c20cace7d0a4a3682092c1250119064e1df808c83130efc04741878082044a0bfc0f100e614f403a417d89b60bda0bcc5210ab905c6290847482d714840e440118a7200420b3c45f00210596233801082ab11b40084147837a004209cc46f0021047623180108187154c00840ab8aaa0042054c1bf002100ce0dd8010803b0d7c019400980ce0024067801d002202a406881cf02ce150426380230b7e07ec39a8562815300740088009019e019c0e781670a82008c00b80aa803b002406780670152034400e81cf002e05fc055d1990139007605480d100ce00240678023003a03cc087401d804602a40688067039e0074299853b015618bc0bc40ab80ce002440c80ce803b007400480cf00ce11443f4874b0f1a02ac29a835f0a7628c405140ab88be118c0a3401d8bc6474400e40a980ce11e409c80ab021e073c0aa85e3003a176c5d382d70bb211bc23681650186459c06d822d036a16640f38ca51a7a028c08e80a90139059623688230c02059209cc0d1027205560048155019d04e62f190990039002600d817d02d6019c0048023027205c4008413984d6048c068818708a246740e7835f069e316c4c581391d861acc3a682c50eb616bc8bd4187a2b61d4c3868c5b1066073a0bec16b01a2019c0be810f0036048c0e784c7030e177429d85331122316a0c3c015044a036a0bec01100ce05c60b881ce82d7019c0c3801d0046) (ReplayFast.packedGroup 6 0x5e09180410002001c023851d006a133c0838e9900b2046c214842b01b6032c06e80ed0bba17b42dc84d90a7605fc2a48eaf14fa086c11080c909663b9c1df83cd01c6371200ac001080a102420685d90ede1d540008007095a12e408385c7019205fc758400b817a3cc2000c0410002004c08b4001802a002c1b58001021d002e00d835f00020f0401680570c5e004416e802113560dac1a78127062242642fe8079002e02841e28a3708a2069c86c870d211a002a010c01b07820d3c00d80110002015c16e802f06be00b431783110172005c12683c50e1d006e0578001804200041dc802700ee01a40128d650036316c00f81230066177429d8891019100960108001077201a403b8027069e033c012806b003e00a402383a504660fdc1e280310a7600dc2a08451019100de3d387508063158c34091a88053008400083b900d20094035801f00ee009c07791b90e2a1c44385873108fa1ebc228853b01910096067802100020ee403b836b004a01b40798022804b0d3c43b8269012604bc1d2823300c2433c1fb905d127203f426089cd02d605142cb8383019100861b58049022d007e01384c700d50076003803480230d7c000804b00ae006400089ab0096008c00882cd1316008c0008007005200b402b80cf0ade00742a084db0f1628c200ec0230002015c006824d019e017426491e08023000402b802d0c5e00443a5878d0c821504006824d04d6033c2df812a8023194c87780d3019d003600e8147069e0d948138011001a0c5200ec34f0082007c05c802300120074067830f00020b341da801108a2421c1e0875313560994059401f803e04740218010803f0d9c78e80e5012236d41898167076a004200ec36506ce262c62d83b5001a004200cc9ab009a13240d2401785ba0d941b39099014212cc1db80170032051c00e80910289007604b80211275006616e83672132028425983b701ae070c77381651bb1005e16e8367076e02840588085038604e478e401580820022009c003030d002e06c81110165001e00980cf0b7e002c0038019002a005c78484f08017001c0208019008e00541778017049a004c067800b009e13bc95386f50e621d6c00f84cf020e106c227840300c6014c00e82b5006203fc053810a803f13bc00b804f000e010400c8047002a102400f82b3056a0fcc0b9910d021d007e2778019000e005c00f8025018e0adc01e4025802e013c20482470206329200fc00b0026033c0038041002a002400b8019008e093495387310d3213bc10d92b31b16007c0a091f10a0a05dc0a880ff10d2067200fc01f0661006600b800704ba347c08c8ded0082144c00a824d0026033c7b185850e7a1d6c004810f0782028405989ab0096437a003c041000d005e00c80150082002400b801f8992052a00cc017008200dc1df81c6802f010400b40078026001a00bc017003212340098ce3000d005e00b801f0082004c003834f061e092c7ea40178082005c0878013003e010401280170072102402380070012338c1f9836d1e7e02440228d0d221a468201cc409008e380c15f8c49021e001c67183f3012201146db910d2349005e0208013002d00960208013019e002c73f8df1007200fc00a80e70b8e00ec7328025024900ee1e28f4124ea00ec71b80550bb60fac12f40558046068407c403f8082043c01cc081003d009612a8184803f010400cc013000e005400980cf000e043c00485e10782008c29f8056802f00540034013802e347c012801900260acc2c44013802e13c400b840f099e041c00c8047003e00640128017081e041c267800b0a0a141c0098031981e35142228d3a802747c402380131b62321c44a83f31bbd004e0a88031088a30cc2068013127605c48c484b300e2016c091403198ee05d401f8dd68033011c0128017081e041c2678e7f00320cc463484451cf6141c73740199ffa3cfc0238017081e041c26780191a5a00940058dcb02de35ac8f881e5007a044a012c0171a3e011c20a84f1081e041c267800b004a00546c7828f23e2007400fc3f3003d009601883f3002e347c0058031081e133c08381910082011c20a840d09e2007c8f88f1d0206062c058907f039a0092018c0171a3e011c2c384f1081e041c267800b003a3cfc80282bd1b96316c0cd8114803b34b41988c6902ea040c5d04017881e00740238041002e002c015c1a3022500762778041002e05b41c68f611e3a01040878017800604c400a8116800f001c08b401399021494642400b8016103c0098023064e03ec0da40138136002e0208013022e004c003c00b0225000e003804100160004015801d077e000c033807b002e01ec0db8415081a00e2005c00100f6010400580310092005c033400b803a0efc0038041000201ec00e80cf039e034400584c700ce15042df8d4702c60bf48b14007803a0efc0034049877e007201ccca505c6176c2ef84b31275007600e8001006f1324047401d8002023c015808d0a82007404a8003035235d488440338a823fe200ec00100f6023c00e812d0016000c04681a90a8233ac2ee845102462b9403e85de801700cc3f7803300160d947a39180803b000403d835f00be023c0a9802b000613240468541036e18bc20780cf02ba3c4c09185e3007207f40d7801d038900c600180070002062400380010326)) (q (ReplayFast.packedGroup 4 0x1d3c0a8908b01d21cfc00b8e0b026a0f1c045903301d9005e000800700ea040427a8d7e802b01040048017029a005c0208009069e001407d8123004615cc76a87890e9a1744166898b019e043c8ac83b90029005e0208009000a00461e08010801f0e9400280bb01f6003c7ae840f0001003e00280fb01760e9400740158002001c00f8135252100160008005000e005421d801b008e147401a840f0d0e1d542e38169002e050a00dc0050002001c00a843b02460e9420787550b8e39d421580dd002f13242e38755019e048c0008007002e3e147748e9b0eda046a00bc5c70eaa033c0918001000e01440bf8ea32522046a002c001000e005421d8017074a133c08380050136047a002c1230b72000400380150876005c0208005069e1bb408940058002001c00a843b002e0104002801b0466008401585c68043041c26781230002001c74d842b00ca0f0406d401b8002001c00a843b002e0e941fb8ee301820eba002c001000e005421d8017074a006c00283f7203602942ed8fa502a224ec2ec40058002001c00a843b002e0e9411b822f032e459c00285c70836013c165400582f61c7c002401b8002001c00a843b002e0e9400d8237045e459c2789179025206340bd401b8002001c00a843b002e0e941fb80a52036176c2ec8fa50585) (q (ReplayFast.packedGroup 3 0x2362006c007019216ec066400b8002024c041834f025d000e02080130012000c0008007001642642f183c10032015a005c04100260044004400586be00340838399001a0004003800f099e0014064800b019a16ec25c802326c21732002c001000a00340078015000e005c14a815706c6006c8908150803707042f48f14802f0074000400f87320034267800e802b0c9c002400f8002001c0bf815b1cf9003600283270002067c02081b1021d00160028041026e001407d80bb001e008c0918001000e005429d817f02a2032421f8035002e0034054825d04d2342200bc5730002001c0bf853b019211442e7874b0f1a) (ReplayFast.packedGroup 2 0x6010400083b900cd00060018001000e00240bf8005026601041dc81cf0146071c96940038002001c0048003004e03ac03b84c9034a40e42f1922f027900260018041022e00040018041000e002408783b90016009c0758077099201ac09a81a50ac604f4398800d0e0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32263 : (runProg 6 (evenMask 217) (s32263,get4 s32263 0) p32263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h56 h64 h69 h84 h89 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s32263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4259,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z5264,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1680 u34 34),Z6734,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7557 u44 44),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4654 u112 112),Z269,Z269⟩,⟨Z935,Z5376,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z6869,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z4866 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1090 30),(R (R Z5508 u124 124) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2212 u44 44),Z7051,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3666⟩,⟨⟨Z576,Z5006,Z576,Z576⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5767 u127 127),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2584 u34 34) u58 58),Z7278,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4313,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,(R Z5284 u127 127),Z776,Z776⟩,⟨Z1765,(R Z6754 u28 28),Z1765,Z1765⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7613,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4715 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),(R Z5395 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z6894,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3445,(R Z7829 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z477,(R Z4893 u127 127),Z477,Z477⟩,⟨(R u7 Z1141 7),Z5555,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z7113,Z2295,Z2295⟩,Z3733⟩,⟨⟨Z595,(R Z5035 u127 127),Z595,Z595⟩,⟨(R u96 Z1432 96),(R Z5794 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2649,(R Z7357 u28 28),Z2649,Z2649⟩,Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4391,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R Z5308 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1824 36),Z6788,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7668,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4774,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1017 84),Z5420,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u56 (R u36 Z2036 36) 56),Z6939,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,Z3519⟩,⟨⟨Z493,(R Z4935 u124 124),Z493,Z493⟩,⟨Z1177,(R Z5580 u127 127),Z1177,Z1177⟩,⟨Z2404,Z7158,Z2404,Z2404⟩,Z3780⟩,⟨⟨(R Z646 u69 69),Z5197,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5822 u112 112) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u36 Z2680 36),(R Z7434 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),(R Z5333 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1900,(R Z6835 u44 44),Z1900,Z1900⟩,⟨Z3341,(R Z7727 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),Z4815,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1064,Z5476,Z1064,Z1064⟩,⟨(R u57 Z2097 57),Z6990,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3610⟩,⟨⟨Z538,(R Z4959 u112 112),Z538,Z538⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z5732 u112 112),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2463,Z7231,Z2463,Z2463⟩,Z3830⟩,⟨⟨Z683,Z5218,Z683,Z683⟩,⟨(R Z1605 u127 127),(R Z5855 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7484 u44 44),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4279,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),Z5269,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1743 98),Z6739,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7578 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4666 u112 112) u124 124),Z288,Z288⟩,⟨Z943,(R Z5381 u127 127),Z943,Z943⟩,⟨Z1954,(R Z6878 u44 44),Z1954,Z1954⟩,⟨Z3415,(R Z7768 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z446,(R Z4874 u124 124),Z446,Z446⟩,⟨Z1108,Z5536,Z1108,Z1108⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7072 u28 28),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3674⟩,⟨⟨Z581,(R Z5011 u127 127),Z581,Z581⟩,⟨Z1372,(R (R Z5773 u112 112) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7286,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z784 u32 32),(R Z5290 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1771 36),(R Z6760 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z3022 57),Z7625,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4736,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1005 84),(R Z5399 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2010 71),Z6898,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩,⟨⟨Z481,(R (R Z4903 u124 124) u127 127),Z481,Z481⟩,⟨(R u7 Z1148 7),Z5560,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7130 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z599,(R (R Z5040 u112 112) u124 124),Z599,Z599⟩,⟨(R u30 Z1450 30),(R (R Z5800 u112 112) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7361 u28 28),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z4014⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4414 u124 124),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z849 65),Z5316,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),Z6801,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨Z3317,(R Z7690 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),(R Z4782 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1021 84),Z5427,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u56 (R u36 Z2047 36) 56),(R Z6961 u28 28),(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,Z3546⟩,⟨⟨Z503,Z4942,Z503,Z503⟩,⟨(R (R Z1203 u20 20) u32 32),Z5711,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2411,Z7181,Z2411,Z2411⟩,Z3789⟩,⟨⟨(R Z651 u69 69),Z5202,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1568,(R Z5827 u127 127),Z1568,Z1568⟩,⟨Z2719,(R Z7447 u28 28),Z2719,Z2719⟩,Z4099⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4571,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R Z5338 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R Z6843 u28 28),Z1908,Z1908⟩,⟨Z3355,(R Z7738 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z368 71),Z4820,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1073 u69 69),Z5484,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6999 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3642⟩,⟨⟨Z544,(R Z4965 u127 127),Z544,Z544⟩,⟨(R u89 Z1282 89),(R Z5741 u124 124),(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7251 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3837⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5225,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1640 96),(R (R Z5862 u124 124) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u56 Z2828 56),Z7510,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4287 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z5273,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1756 98),(R Z6744 u44 44),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u56 Z2897 56),(R Z7591 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z292,Z4675,Z292,Z292⟩,⟨(R u84 Z948 84),Z5385,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,⟨Z3425,Z7780,Z3425,Z3425⟩⟩,⟨⟨Z459,(R Z4881 u124 124),Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5541 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7080,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3708⟩,⟨⟨Z585,Z5016,Z585,Z585⟩,⟨(R u89 Z1379 89),Z5779,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2623,Z7302,Z2623,Z2623⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4353,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,(R Z5294 u112 112),Z795,Z795⟩,⟨Z1803,Z6772,Z1803,Z1803⟩,⟨(R u57 Z3032 57),(R Z7639 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4745,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1009 84),(R Z5406 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2018 71),Z6910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3491,Z7846,Z3491,Z3491⟩⟩,⟨⟨Z485,Z4926,Z485,Z485⟩,⟨(R u71 Z1163 71),(R Z5567 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,(R Z7135 u28 28),Z2336,Z2336⟩,Z3759⟩,⟨⟨Z625,(R Z5046 u127 127),Z625,Z625⟩,⟨(R u89 Z1485 89),(R Z5810 u127 127),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R u56 Z2667 56),Z7390,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4525 u112 112),Z88,Z88⟩,⟨Z873,Z5321,Z873,Z873⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,⟨Z3323,(R Z7695 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),Z4791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1044,Z5460,Z1044,Z1044⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6972 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3564⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨(R u84 Z1220 84),(R Z5718 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2426,(R Z7198 u44 44),Z2426,Z2426⟩,Z3806⟩,⟨⟨(R u30 Z655 30),(R Z5207 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1574 u32 32),(R (R Z5837 u124 124) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7451 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4117 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),(R Z5366 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u69 69),Z6849,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3373,(R (R Z7750 u28 28) u44 44),Z3373,Z3373⟩⟩,⟨⟨Z387,(R Z4825 u127 127),Z387,Z387⟩,⟨Z1077,(R (R Z5492 u112 112) u124 124),Z1077,Z1077⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7020,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3649⟩,⟨⟨Z548,Z4971,Z548,Z548⟩,⟨(R u89 Z1322 89),(R Z5748 u124 124),(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u57 Z2515 57),(R Z7255 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3858⟩,⟨⟨(R u7 Z707 7),Z5229,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6713,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u56 Z2834 56),(R Z7526 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,(R Z5278 u112 112),Z754,Z754⟩,⟨(R (R u98 Z1760 98) u100 100),Z6749,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7595 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4691 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z997 84),(R Z5390 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z6889,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3433,(R Z7823 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z470,(R (R Z4887 u112 112) u124 124),Z470,Z470⟩,⟨(R u7 Z1132 7),Z5547,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7100,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3716⟩,⟨⟨Z591,(R Z5029 u112 112),Z591,Z591⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5788 u124 124) u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2634,(R Z7343 u28 28),Z2634,Z2634⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4367 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z806 u112 112),(R Z5301 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1814 u100 100),Z6782,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7648 u28 28) u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4750 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1013 84),(R Z5411 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),Z6925,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3503⟩,⟨⟨Z489,(R Z4930 u112 112),Z489,Z489⟩,⟨(R u71 Z1171 71),Z5573,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7152,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3763⟩,⟨⟨Z632,(R Z5053 u127 127),Z632,Z632⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5817 u112 112),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u56 (R u36 Z2672 36) 56),(R Z7413 u28 28),(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4531,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R Z5326 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z6819 u28 28),Z1893,Z1893⟩,⟨Z3328,(R Z7714 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4795,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1054,Z5469,Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6980,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591⟩,⟨⟨Z526,Z4952,Z526,Z526⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5726,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R Z2449 u112 112),(R Z7217 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3826⟩,⟨⟨(R u30 Z664 30),Z5213,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1581 96),(R (R Z5845 u112 112) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7470 u44 44),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,Z4197⟩⟩,⟨⟨⟨Z247,(R Z4643 u124 124),Z247,Z247⟩,⟨Z915,(R Z5371 u124 124),Z915,Z915⟩,⟨Z1924,(R Z6865 u44 44),Z1924,Z1924⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z402 1),(R Z4857 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1082,(R Z5501 u124 124),Z1082,Z1082⟩,⟨Z2207,(R Z7043 u28 28),Z2207,Z2207⟩,Z3656⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4975,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1361,(R Z5754 u112 112),Z1361,Z1361⟩,⟨(R u57 Z2525 57),(R Z7274 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3862⟩,⟨⟨(R u7 Z716 7),(R Z5234 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z6727 u44 44),Z1659,Z1659⟩,⟨Z2840,Z7532,Z2840,Z2840⟩,(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4269,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R Z5266 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6735,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7559,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4655 u112 112),Z270,Z270⟩,⟨(R Z938 u20 20),Z5377,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6874 u44 44),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z3390,(R (R Z7763 u28 28) u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4867 u127 127),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u30 Z1093 30),Z5532,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2220,(R Z7058 u28 28),Z2220,Z2220⟩,Z3670⟩,⟨⟨Z577,Z5007,Z577,Z577⟩,⟨(R u89 Z1368 89),(R Z5768 u112 112),(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7283 u44 44),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4314,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),(R Z5285 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1767 36),Z6755,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u57 Z3019 57),(R Z7614 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4731 u124 124) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),(R Z5396 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3446,Z7830,Z3446,Z3446⟩⟩,⟨⟨Z478,(R Z4896 u124 124),Z478,Z478⟩,⟨(R u7 Z1143 7),(R Z5557 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2306,(R Z7118 u28 28),Z2306,Z2306⟩,Z3735⟩,⟨⟨Z596,(R Z5036 u112 112),Z596,Z596⟩,⟨(R u84 Z1434 84),(R Z5795 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2658,(R (R Z7358 u28 28) u44 44),Z2658,Z2658⟩,Z3990⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4397,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z840 65),(R Z5309 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),(R Z6789 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7671,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4777 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1018 84),Z5421,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z2041 36),Z6941,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3521⟩,⟨⟨Z496,(R Z4936 u127 127),Z496,Z496⟩,⟨Z1182,(R Z5582 u124 124),Z1182,Z1182⟩,⟨Z2405,(R Z7163 u44 44),Z2405,Z2405⟩,Z3782⟩,⟨⟨(R Z647 u69 69),Z5198,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5823,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u56 (R u36 Z2683 36) 56),Z7437,(R u56 (R u36 Z2683 36) 56),(R u56 (R u36 Z2683 36) 56)⟩,Z4089⟩⟩,⟨⟨⟨Z141,(R Z4549 u127 127),Z141,Z141⟩,⟨Z897,Z5334,Z897,Z897⟩,⟨Z1902,(R Z6839 u28 28),Z1902,Z1902⟩,⟨Z3351,(R Z7734 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z365 71),Z4816,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1067,(R Z5479 u124 124),Z1067,Z1067⟩,⟨(R u57 Z2099 57),(R Z6994 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3611⟩,⟨⟨Z540,Z4960,Z540,Z540⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5734 u112 112),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7241,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3831⟩,⟨⟨Z689,(R Z5220 u124 124),Z689,Z689⟩,⟨(R u96 Z1637 96),(R Z5856 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4283,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z740 71),(R Z5270 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1744 98),Z6741,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u56 Z2884 56),Z7581,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z289,(R (R Z4667 u112 112) u124 124),Z289,Z289⟩,⟨(R u84 Z944 84),Z5382,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u98 Z1957 98),(R Z6879 u44 44),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3417,Z7776,Z3417,Z3417⟩⟩,⟨⟨Z452,(R Z4875 u127 127),Z452,Z452⟩,⟨Z1114,Z5537,Z1114,Z1114⟩,⟨(R (R Z2238 u105 105) u123 123),Z7075,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3675⟩,⟨⟨Z582,Z5013,Z582,Z582⟩,⟨Z1373,Z5775,Z1373,Z1373⟩,⟨Z2613,(R Z7288 u44 44),Z2613,Z2613⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R Z5291 u127 127),Z785,Z785⟩,⟨(R u36 Z1773 36),Z6762,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z3029 57),Z7626,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4737,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1006 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2012 71),Z6899,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3471,(R Z7843 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z482,Z4921,Z482,Z482⟩,⟨(R u7 Z1149 7),(R Z5564 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7131 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z609,(R (R Z5041 u112 112) u127 127),Z609,Z609⟩,⟨Z1461,(R (R Z5801 u112 112) u127 127),Z1461,Z1461⟩,⟨(R Z2664 u123 123),Z7377,(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4415 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5317,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),(R Z6802 u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,⟨Z3319,(R Z7692 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1022 84),(R Z5430 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z2048 36),Z6964,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3547⟩,⟨⟨Z514,Z4944,Z514,Z514⟩,⟨(R u96 Z1210 96),Z5713,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2413,(R Z7192 u28 28),Z2413,Z2413⟩,Z3801⟩,⟨⟨Z652,Z5203,Z652,Z652⟩,⟨Z1569,(R Z5830 u124 124),Z1569,Z1569⟩,⟨Z2731,(R Z7448 u28 28),Z2731,Z2731⟩,Z4105⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4583 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z903 84),(R Z5339 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1909,(R (R Z6844 u28 28) u44 44),Z1909,Z1909⟩,⟨Z3357,(R Z7739 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z369 71),Z4821,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1074 u69 69),(R Z5487 u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z7002,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3644⟩,⟨⟨Z545,Z4968,Z545,Z545⟩,⟨Z1288,(R Z5742 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7252 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3839⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5226,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5864 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u56 Z2829 56),(R Z7518 u44 44),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4289,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z5275 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1757 98),Z6745,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7592 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,Z4679,Z293,Z293⟩,⟨(R u84 Z950 84),Z5386,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z6886,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3427,Z7789,Z3427,Z3427⟩⟩,⟨⟨Z461,(R Z4882 u127 127),Z461,Z461⟩,⟨(R (R Z1127 u94 94) u118 118),Z5542,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2272,Z7088,Z2272,Z2272⟩,Z3710⟩,⟨⟨Z587,(R Z5019 u124 124),Z587,Z587⟩,⟨(R u89 Z1381 89),(R Z5782 u127 127),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2629,(R Z7322 u28 28),Z2629,Z2629⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4355,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z796 96),(R (R Z5296 u112 112) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1805,Z6774,Z1805,Z1805⟩,⟨(R u57 Z3033 57),Z7641,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4746,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1010 84),(R Z5407 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),Z6912,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3498,Z7847,Z3498,Z3498⟩⟩,⟨⟨Z486,Z4927,Z486,Z486⟩,⟨(R u71 Z1165 71),(R Z5568 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7136 u28 28),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3760⟩,⟨⟨Z628,(R Z5049 u124 124),Z628,Z628⟩,⟨Z1487,(R Z5812 u124 124),Z1487,Z1487⟩,⟨Z2668,(R Z7401 u28 28),Z2668,Z2668⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4526 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z5322,Z881,Z881⟩,⟨Z1874,(R Z6814 u44 44),Z1874,Z1874⟩,⟨Z3324,(R Z7696 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z341 7),(R Z4792 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1046,(R Z5462 u124 124),Z1046,Z1046⟩,⟨(R (R Z2079 u100 100) u120 120),Z6975,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3572⟩,⟨⟨Z522,Z4948,Z522,Z522⟩,⟨(R u96 Z1222 96),(R Z5723 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2438,Z7200,Z2438,Z2438⟩,Z3808⟩,⟨⟨Z657,Z5208,Z657,Z657⟩,⟨(R Z1577 u32 32),(R Z5839 u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7452 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4615 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z5367,Z908,Z908⟩,⟨(R Z1920 u69 69),(R Z6852 u44 44),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3375,(R Z7751 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),Z4851,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1078 30),(R (R Z5493 u112 112) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2189,(R Z7027 u44 44),Z2189,Z2189⟩,Z3651⟩,⟨⟨Z551,(R Z4972 u112 112),Z551,Z551⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5749 u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2518 57),Z7258,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨(R u7 Z710 7),Z5230,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6716,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2836,(R (R Z7527 u28 28) u44 44),Z2836,Z2836⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4307 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z5279,Z758,Z758⟩,⟨(R (R u98 Z1761 98) u100 100),Z6750,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R u57 Z2939 57),(R Z7596 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4695,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z998 84),Z5391,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3437,Z7825,Z3437,Z3437⟩⟩,⟨⟨Z472,(R (R Z4888 u112 112) u127 127),Z472,Z472⟩,⟨(R u7 Z1135 7),(R Z5549 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7102,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3718⟩,⟨⟨Z592,Z5030,Z592,Z592⟩,⟨(R u96 Z1426 96),(R Z5789 u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2635,Z7346,Z2635,Z2635⟩,Z3973⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4379,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R Z5302 u127 127),Z811,Z811⟩,⟨(R Z1815 u100 100),(R Z6783 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7649 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4768,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1014 84),(R Z5413 u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,Z6927,Z2030,Z2030⟩,Z3505⟩,⟨⟨Z490,Z4931,Z490,Z490⟩,⟨(R u71 Z1172 71),(R Z5575 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,Z7153,Z2401,Z2401⟩,Z3775⟩,⟨⟨Z635,(R (R Z5056 u124 124) u127 127),Z635,Z635⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5818 u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u36 Z2674 36),Z7416,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4533,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),Z5329,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z6822,Z1894,Z1894⟩,⟨Z3335,Z7716,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R Z4797 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1056,(R Z5472 u127 127),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z6982 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3594⟩,⟨⟨Z529,Z4956,Z529,Z529⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5727,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7220,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3827⟩,⟨⟨(R u30 Z666 30),Z5214,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1582 96),(R (R Z5848 u112 112) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7472,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,Z4199⟩⟩,⟨⟨⟨Z263,(R Z4649 u112 112),Z263,Z263⟩,⟨Z917,(R Z5372 u127 127),Z917,Z917⟩,⟨Z1928,Z6866,Z1928,Z1928⟩,⟨Z3384,(R (R Z7759 u28 28) u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1084 30),(R Z5502 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2208,Z7046,Z2208,Z2208⟩,Z3658⟩,⟨⟨Z573,(R Z4977 u124 124),Z573,Z573⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5759 u124 124),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2560,Z7275,Z2560,Z2560⟩,Z3863⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2851,Z7547,Z2851,Z2851⟩,(R Z4249 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4271,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z5267 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6737,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2874 u120 120),(R Z7561 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z285,(R Z4657 u112 112),Z285,Z285⟩,⟨(R Z940 u20 20),Z5378,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6875,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z3412,(R (R Z7764 u28 28) u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4868,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1103,Z5534,Z1103,Z1103⟩,⟨Z2222,Z7061,Z2222,Z2222⟩,Z3671⟩,⟨⟨Z578,Z5008,Z578,Z578⟩,⟨(R u89 Z1369 89),(R Z5769 u112 112),(R u89 Z1369 89),(R u89 Z1369 89)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7284,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4315,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z5286,Z780,Z780⟩,⟨(R u36 Z1768 36),Z6757,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z3020 57),Z7616,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4734,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1003 84),(R Z5397 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z6896,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3447,Z7832,Z3447,Z3447⟩⟩,⟨⟨Z479,(R Z4897 u127 127),Z479,Z479⟩,⟨(R u7 Z1145 7),(R Z5558 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z7121,Z2310,Z2310⟩,Z3737⟩,⟨⟨Z597,(R Z5037 u112 112),Z597,Z597⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5796 u112 112),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7359 u28 28),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R Z5312 u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1828 36),Z6791,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7672,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨(R u84 Z1019 84),(R Z5424 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u56 (R u36 Z2042 36) 56),(R Z6955 u44 44),(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,Z3524⟩,⟨⟨Z499,Z4938,Z499,Z499⟩,⟨(R u56 Z1186 56),(R (R Z5586 u124 124) u127 127),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2407,Z7165,Z2407,Z2407⟩,Z3784⟩,⟨⟨(R Z649 u69 69),Z5200,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨(R u84 Z2696 84),(R Z7440 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4551 u127 127),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z899,Z5335,Z899,Z899⟩,⟨Z1903,(R Z6841 u28 28),Z1903,Z1903⟩,⟨Z3352,(R Z7736 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),Z4818,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1070 u69 69),(R Z5480 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2136,(R Z6996 u28 28),Z2136,Z2136⟩,Z3613⟩,⟨⟨Z541,Z4962,Z541,Z541⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R Z5736 u112 112) u124 124),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7243,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R Z699 u94 94),(R Z5221 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1638 96),(R Z5858 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u56 Z2826 56),Z7494,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4285 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1746 98),Z6742,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u56 Z2885 56),(R Z7588 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z290,(R (R Z4670 u112 112) u127 127),Z290,Z290⟩,⟨(R u84 Z945 84),(R Z5383 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u98 Z1963 98),Z6883,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩,⟨⟨Z453,(R Z4876 u112 112),Z453,Z453⟩,⟨(R Z1123 u94 94),Z5538,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7077,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3677⟩,⟨⟨Z583,(R Z5014 u112 112),Z583,Z583⟩,⟨Z1375,(R Z5777 u124 124),Z1375,Z1375⟩,⟨Z2619,(R Z7297 u28 28),Z2619,Z2619⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4342 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z787 96),(R Z5292 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1791,Z6763,Z1791,Z1791⟩,⟨(R u57 Z3030 57),Z7632,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4740,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),(R (R Z5402 u112 112) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2013 71),Z6900,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3472,(R Z7844 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z483,Z4922,Z483,Z483⟩,⟨(R u71 Z1158 71),(R Z5565 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3757⟩,⟨⟨Z620,Z5043,Z620,Z620⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z5805 u124 124),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7378,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z4025⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4417 u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z864,Z5319,Z864,Z864⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6808 u28 28),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z3320,(R (R Z7693 u28 28) u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),Z4785,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨(R u56 (R u36 Z2049 36) 56),Z6965,(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,Z3548⟩,⟨⟨Z515,(R Z4945 u112 112),Z515,Z515⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5715 u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2415,Z7195,Z2415,Z2415⟩,Z3803⟩,⟨⟨Z653,Z5204,Z653,Z653⟩,⟨Z1571,(R Z5833 u124 124),Z1571,Z1571⟩,⟨Z2735,(R (R Z7449 u28 28) u44 44),Z2735,Z2735⟩,Z4107⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4585 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z904 84),Z5363,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1911,(R Z6846 u28 28),Z1911,Z1911⟩,⟨Z3359,(R Z7748 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z370 71),Z4822,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1075 u69 69),(R Z5488 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z7017,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3645⟩,⟨⟨Z546,Z4969,Z546,Z546⟩,⟨(R u30 Z1305 30),(R Z5745 u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2509 57),(R (R Z7253 u28 28) u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3840⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5227,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5868 u124 124) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u56 Z2830 56),Z7520,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R Z5276 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1758 98),Z6746,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z7593 u28 28) u44 44),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4686 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z952 84),(R Z5388 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z6887,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3428,Z7790,Z3428,Z3428⟩⟩,⟨⟨Z462,(R Z4883 u112 112),Z462,Z462⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5544 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7090,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3712⟩,⟨⟨Z588,(R Z5020 u127 127),Z588,Z588⟩,⟨Z1384,(R Z5784 u124 124),Z1384,Z1384⟩,⟨Z2632,Z7325,Z2632,Z2632⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4363 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z798 96),(R (R Z5297 u112 112) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1808,Z6779,Z1808,Z1808⟩,⟨(R u57 Z3034 57),(R Z7645 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4747,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1011 84),Z5408,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3500,Z7848,Z3500,Z3500⟩⟩,⟨⟨Z487,Z4928,Z487,Z487⟩,⟨(R u71 Z1167 71),(R (R Z5570 u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7138,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3761⟩,⟨⟨Z629,(R Z5050 u127 127),Z629,Z629⟩,⟨(R u89 Z1490 89),(R Z5813 u127 127),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u36 Z2669 36),Z7404,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4043 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4527 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z5323,Z882,Z882⟩,⟨Z1879,Z6816,Z1879,Z1879⟩,⟨Z3325,Z7698,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),Z4793,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1051,(R Z5463 u127 127),Z1051,Z1051⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6978 u44 44),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3575⟩,⟨⟨Z523,(R Z4950 u124 124),Z523,Z523⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5724 u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2440,Z7208,Z2440,Z2440⟩,Z3823⟩,⟨⟨(R u30 Z660 30),Z5211,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1578 u32 32),(R (R Z5841 u112 112) u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7454,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4189⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4625,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,Z5368,Z909,Z909⟩,⟨(R Z1922 u69 69),Z6854,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3376,(R Z7752 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),(R Z4852 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,(R Z5497 u124 124),Z1079,Z1079⟩,⟨Z2200,Z7029,Z2200,Z2200⟩,Z3653⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨Z1341,(R (R Z5752 u124 124) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2521 57),Z7272,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3860⟩,⟨⟨(R u7 Z713 7),Z5231,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6721 u28 28),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2838,(R Z7529 u28 28),Z2838,Z2838⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4309 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,Z5281,Z765,Z765⟩,⟨(R (R u98 Z1762 98) u100 100),Z6751,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨(R u57 Z2940 57),Z7598,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4703 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z999 84),Z5392,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3441,(R Z7827 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z473,Z4890,Z473,Z473⟩,⟨(R u7 Z1137 7),(R Z5550 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7108 u28 28),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3719⟩,⟨⟨Z593,Z5032,Z593,Z593⟩,⟨(R u84 Z1428 84),Z5790,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2645,(R Z7355 u28 28),Z2645,Z2645⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R Z5305 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u100 100),Z6786,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7650 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4769,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1015 84),(R Z5414 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z2031 36),Z6931,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3506⟩,⟨⟨Z491,Z4932,Z491,Z491⟩,⟨(R u71 Z1174 71),(R Z5576 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2402,(R Z7154 u44 44),Z2402,Z2402⟩,Z3776⟩,⟨⟨Z641,Z5193,Z641,Z641⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5819 u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u56 Z2677 56),(R Z7424 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4535,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z5330,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R Z6829 u28 28),Z1897,Z1897⟩,⟨Z3337,(R Z7723 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z362 71),(R Z4798 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1058,Z5473,Z1058,Z1058⟩,⟨(R u57 Z2093 57),Z6985,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3606⟩,⟨⟨Z532,Z4957,Z532,Z532⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5728,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7222,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3828⟩,⟨⟨Z679,(R Z5215 u112 112),Z679,Z679⟩,⟨(R u96 Z1584 96),(R (R Z5849 u112 112) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7479 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4210⟩⟩,⟨⟨⟨Z267,(R Z4650 u112 112),Z267,Z267⟩,⟨Z928,Z5374,Z928,Z928⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6867,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),Z4862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1087 30),(R Z5504 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2209,Z7048,Z2209,Z2209⟩,Z3661⟩,⟨⟨Z574,(R Z4978 u127 127),Z574,Z574⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5760 u127 127),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7276,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),Z5260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),Z6732,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2863,(R Z7548 u44 44),Z2863,Z2863⟩,(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z5268,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6738 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7568 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z287,(R Z4659 u112 112),Z287,Z287⟩,⟨(R Z942 u20 20),(R Z5380 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1951 98),Z6876,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3413,(R (R Z7765 u28 28) u44 44),Z3413,Z3413⟩⟩,⟨⟨Z440,(R Z4869 u112 112),Z440,Z440⟩,⟨Z1105,(R Z5535 u112 112),Z1105,Z1105⟩,⟨Z2224,Z7063,Z2224,Z2224⟩,Z3672⟩,⟨⟨Z579,(R Z5010 u124 124),Z579,Z579⟩,⟨(R u89 Z1370 89),(R (R Z5772 u112 112) u124 124),(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨(R u98 Z2602 98),Z7285,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z783 u32 32),Z5288,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1770 36),Z6759,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u57 Z3021 57),(R Z7623 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4735,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1004 84),(R Z5398 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),(R Z6897 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3469,Z7834,Z3469,Z3469⟩⟩,⟨⟨Z480,(R Z4899 u124 124),Z480,Z480⟩,⟨(R u7 Z1146 7),(R Z5559 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7123,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3738⟩,⟨⟨Z598,(R Z5038 u112 112),Z598,Z598⟩,⟨Z1447,(R Z5798 u112 112),Z1447,Z1447⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7360 u28 28),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4407,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5313,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u36 Z1837 36),(R Z6796 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7678 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4780,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1020 84),Z5425,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u56 Z2044 56),Z6957,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3545⟩,⟨⟨Z500,Z4941,Z500,Z500⟩,⟨(R u56 Z1198 56),(R Z5710 u112 112),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2409,(R Z7168 u44 44),Z2409,Z2409⟩,Z3786⟩,⟨⟨(R Z650 u69 69),(R Z5201 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1566,(R Z5826 u124 124),Z1566,Z1566⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7446 u28 28),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4562 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z901 84),Z5336,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,(R Z6842 u28 28),Z1905,Z1905⟩,⟨Z3353,(R (R Z7737 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z367 71),(R Z4819 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1072 u69 69),Z5482,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z6997 u28 28) u44 44),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3627⟩,⟨⟨Z543,(R Z4964 u124 124),Z543,Z543⟩,⟨(R u121 (R u89 Z1280 89) 121),(R (R Z5737 u112 112) u127 127),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7250 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5224,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5859 u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u56 Z2827 56),(R Z7508 u44 44),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4225 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4286 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1755 98),Z6743,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u56 Z2888 56),(R Z7590 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z291,(R (R Z4671 u112 112) u127 127),Z291,Z291⟩,⟨(R u84 Z947 84),Z5384,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6884,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3424,(R Z7778 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z456,Z4878,Z456,Z456⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5540 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2240 u123 123),(R Z7078 u44 44),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3707⟩,⟨⟨Z584,Z5015,Z584,Z584⟩,⟨(R u89 Z1378 89),(R Z5778 u127 127),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2620,Z7300,Z2620,Z2620⟩,Z3885⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4347,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u96 Z790 96),(R Z5293 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1802,(R Z6769 u28 28),Z1802,Z1802⟩,⟨(R u57 Z3031 57),Z7636,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4743,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),Z5404,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2016 71),(R Z6907 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3489,(R Z7845 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z484,Z4923,Z484,Z484⟩,⟨(R u71 Z1161 71),(R Z5566 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R (R Z7133 u28 28) u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3758⟩,⟨⟨Z621,(R Z5045 u124 124),Z621,Z621⟩,⟨(R u89 Z1484 89),(R Z5806 u127 127),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2666,Z7381,Z2666,Z2666⟩,Z4030⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4419 u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z869,(R Z5320 u112 112),Z869,Z869⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z6809,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨Z3321,(R Z7694 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),Z4788,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,Z5455,Z1032,Z1032⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6969,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3550⟩,⟨⟨Z518,Z4946,Z518,Z518⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5716 u127 127),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2423,Z7197,Z2423,Z2423⟩,Z3805⟩,⟨⟨Z654,(R Z5206 u124 124),Z654,Z654⟩,⟨Z1572,(R Z5834 u127 127),Z1572,Z1572⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7450 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4587 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z905 84),Z5365,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1914,(R Z6847 u28 28),Z1914,Z1914⟩,⟨Z3372,(R Z7749 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z386,(R Z4824 u124 124),Z386,Z386⟩,⟨Z1076,(R Z5490 u112 112),Z1076,Z1076⟩,⟨(R u98 Z2177 98),(R Z7018 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3647⟩,⟨⟨Z547,Z4970,Z547,Z547⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5746 u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u57 Z2512 57),(R Z7254 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨Z705,(R Z5228 u112 112),Z705,Z705⟩,⟨(R u96 Z1649 96),(R (R Z5871 u124 124) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u56 Z2833 56),(R Z7524 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4298,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z5277,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u98 Z1759 98) u100 100),Z6747,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7594 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4689 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z969,(R Z5389 u127 127),Z969,Z969⟩,⟨(R u7 Z1986 7),Z6888,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3430,Z7821,Z3430,Z3430⟩⟩,⟨⟨Z467,(R Z4884 u112 112),Z467,Z467⟩,⟨Z1129,Z5545,Z1129,Z1129⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7097 u28 28),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3713⟩,⟨⟨Z590,(R Z5027 u124 124),Z590,Z590⟩,⟨(R Z1392 u123 123),(R Z5785 u127 127),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2633,(R Z7333 u28 28),Z2633,Z2633⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4365 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z801 96),Z5299,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1813 u100 100),Z6780,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7647 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4749 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1012 84),(R Z5410 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2022 71),(R Z6922 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3501,(R Z7849 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z488,Z4929,Z488,Z488⟩,⟨(R u71 Z1169 71),(R (R Z5571 u112 112) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7140,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3762⟩,⟨⟨Z631,(R Z5052 u124 124),Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5816 u124 124) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u56 Z2671 56),Z7406,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4529,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R Z5325 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1883,Z6817,Z1883,Z1883⟩,⟨Z3326,Z7713,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),Z4794,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1053,(R Z5466 u112 112),Z1053,Z1053⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6979,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3579⟩,⟨⟨Z525,(R Z4951 u127 127),Z525,Z525⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z5725 u112 112),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7210,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3824⟩,⟨⟨Z663,Z5212,Z663,Z663⟩,⟨(R u96 Z1580 96),(R (R Z5842 u112 112) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4631,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,Z5369,Z910,Z910⟩,⟨(R Z1923 u69 69),Z6864,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3378,(R Z7753 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),Z4853,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1081 30),(R Z5498 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2204,(R Z7031 u44 44),Z2204,Z2204⟩,Z3654⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4974,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1358,Z5753,Z1358,Z1358⟩,⟨(R u57 Z2524 57),Z7273,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R Z5233 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6724,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2839,(R Z7530 u28 28),Z2839,Z2839⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R Z5283 u124 124),Z771,Z771⟩,⟨(R (R u98 Z1764 98) u100 100),Z6753,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨(R u57 Z2945 57),Z7612,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4707 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1000 84),Z5393,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1993 7),Z6892,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3443,(R Z7828 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z476,(R Z4892 u124 124),Z476,Z476⟩,⟨(R u7 Z1139 7),Z5553,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7111,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3722⟩,⟨⟨Z594,(R Z5034 u124 124),Z594,Z594⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5792,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2646,(R Z7356 u28 28),Z2646,Z2646⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4387,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R Z5306 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z6787,Z1817,Z1817⟩,⟨Z3231,Z7667,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z331 71),Z4770,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1016 84),(R (R Z5417 u124 124) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z2035 36),(R Z6936 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3517⟩,⟨⟨Z492,Z4933,Z492,Z492⟩,⟨(R u71 Z1175 71),(R Z5579 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2403,Z7156,Z2403,Z2403⟩,Z3778⟩,⟨⟨Z644,Z5194,Z644,Z644⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5821 u112 112) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u56 (R u36 Z2678 36) 56),Z7427,(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩,Z4077⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4539,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z5332,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,Z6832,Z1899,Z1899⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z363 71),(R Z4811 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1062,(R Z5474 u112 112),Z1062,Z1062⟩,⟨(R u57 Z2095 57),(R Z6988 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3609⟩,⟨⟨Z535,Z4958,Z535,Z535⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5730 u124 124),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7228 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3829⟩,⟨⟨Z680,Z5216,Z680,Z680⟩,⟨(R u96 Z1585 96),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7481,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,Z4211⟩⟩,⟨⟨⟨Z268,(R Z4651 u112 112),Z268,Z268⟩,⟨Z932,(R Z5375 u112 112),Z932,Z932⟩,⟨(R (R Z1947 u34 34) u54 54),Z6868,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z3386,(R Z7761 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4863,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1088,(R Z5505 u127 127),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z7049 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3663⟩,⟨⟨Z575,(R Z5005 u112 112),Z575,Z575⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5761 u112 112),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7277,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5261 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z6733,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2864,Z7550,Z2864,Z2864⟩,Z4255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32263 ok32263)
