import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s42005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 8781623070961850581072) (lf 90117)) (node (lf 11879653543) (lf 8486421100596199784488) (lf 11879653543) (lf 11879653543)) (node (lf 5302214727) (lf 954875276960628812) (lf 5302214727) (lf 5302214727)) (node (lf 131957033566376) (lf 7010483405318030360596) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 5435957257) (lf 131949449314315) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 8855355984270085161004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 125352379449430) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074449) (lf 8191210135125922136086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929289) (lf 8412697165899917639704) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 8634058110177997701172) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 7305586267904576503816) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8191246169420499304480) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 8412634117704157593628) (lf 12819095707) (lf 12819095707)) (node (lf 4765294601) (lf 125356808634426) (lf 4765294601) (lf 4765294601)) (node (lf 13134604255219359170628) (lf 8191020978444014092300) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277113) (lf 7969903263730184568880) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2751668233) (lf 3391859) (lf 2751668233) (lf 2751668233)) (node (lf 90068884532267569981440010) (lf 1008898683561574440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 8855419052257054507084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071985919098699946) (lf 7969786154746709934100) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 8412490000317058220056) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1008900882584829996) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1080983765390327898) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 8560262110191096102934) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 8412471988117571960860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 8633913996089433210934) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 8560036922513145774088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 7231979452087373643814) (lf 3260687) (lf 3260687))) (node (node (lf 88521357631641) (lf 85769960734748) (lf 88521357631641) (lf 88521357631641)) (node (lf 7047159817) (lf 1035930176930496570) (lf 7047159817) (lf 7047159817)) (node (lf 131407277777123) (lf 7231844329804901122060) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408201) (lf 8191246185913173721150) (lf 3408201) (lf 3408201)))) (node (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 8855247897879028072492) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353681) (lf 1008922871206690900) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 6272586621870053474326) (lf 7584211023) (lf 7584211023))) (node (node (lf 116558702772373) (lf 8412553050711841521688) (lf 116558702772373) (lf 116558702772373)) (node (lf 4228309031) (lf 112162266251316) (lf 4228309031) (lf 4228309031)) (node (lf 15034163412) (lf 720652914045222924) (lf 15034163412) (lf 15034163412)) (node (lf 991351) (lf 7674737332057157451802) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 8412526031313100505116) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 8633995060882726027318) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944728738600452128) (lf 7305793433487435923464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 8560262118987189125158) (lf 3522845) (lf 3522845))) (node (node (lf 15369347241) (lf 8855473069064303984668) (lf 15369347241) (lf 15369347241)) (node (lf 129207314784459) (lf 126458065109076) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266394278) (lf 7231979437793722482700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 8191246189211708604484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 647215) (lf 1080962874132037643) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 837764096744439852) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1008922872817385556) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 6494019608349008805910) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768341) (lf 8855355973274968883224) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 8633995059783214399540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955625000986) (lf 5460866824533992112136) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 893021) (lf 8560081971703559094304) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 8633913981795782049820) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 8412724203990356328502) (lf 6778691653) (lf 6778691653)) (node (lf 6778806307) (lf 8560262102494514708488) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867))) (node (node (lf 127005875314855) (lf 8264961092519480180776) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 14630715482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161893) (lf 8560262104693537964044) (lf 7584161893) (lf 7584161893)) (node (lf 3342687) (lf 8191291226307494019142) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 8781650096957661364312) (lf 286731)) (node (lf 128104984289447) (lf 8265096200508301541416) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 8486457149184428113996) (lf 7449731143) (lf 7449731143)) (node (lf 61030076801099) (lf 7969714097152671875092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 82209907429036952849055752) (lf 702645110525100056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 132503030849705) (lf 8412670155297269645356) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 128650914381910) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507191877809) (lf 7453367393773962166294) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307817394325) (lf 1008889887468552216) (lf 119307817394325) (lf 119307817394325)) (node (lf 11584834534455804051498) (lf 8634085131775761973300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 7969687068957837836296) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 8191291205416773091360) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 918820093944234012) (lf 14966841503) (lf 14966841503)) (node (lf 7047159879) (lf 12483231802) (lf 7047159879) (lf 7047159879)) (node (lf 15369789637) (lf 7231799293808627335180) (lf 15369789637) (lf 15369789637)) (node (lf 3473723) (lf 8560262124484747264048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10201727113) (lf 3252619) (lf 10201727113) (lf 10201727113)) (node (lf 129205167055019) (lf 8634112146776456478760) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223437) (lf 1008918474770874444) (lf 6510223437) (lf 6510223437)) (node (lf 7315742765) (lf 7305793440084505690132) (lf 7315742765) (lf 7315742765))) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1035922480349102124) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 1035951067651424352) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 7822194192156302082076) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 12214517814) (lf 4094009373) (lf 4094009373)) (node (lf 123160269373598) (lf 7231916385199915925512) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227925) (lf 8191210143922015158310) (lf 3227925) (lf 3227925))) (node (node (lf 123705863938201) (lf 8634058096983858167836) (lf 123705863938201) (lf 123705863938201)) (node (lf 12101532535098593280008) (lf 13690912844) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 131407277777063) (lf 8560009903114404757516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 8560199081786545356862) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1080980466318360660) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7449960495) (lf 7231844335302459260950) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 10201251864) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034163352) (lf 936836691275677728) (lf 15034163352) (lf 15034163352)) (node (lf 974951) (lf 8560226083593100328986) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280076) (lf 7822239228152575868956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663173) (lf 8265096208204882935862) (lf 1663173) (lf 1663173)) (node (lf 123710025179297) (lf 8191237149027105013768) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 7231916403891613597738) (lf 3277089) (lf 3277089))) (node (node (lf 15302230184) (lf 1080949680529866780) (lf 15302230184) (lf 15302230184)) (node (lf 15772377291) (lf 14630469718) (lf 15772377291) (lf 15772377291)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 7969930296323065118788) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1695889) (lf 13690830859) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 1026937271326900308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233367) (lf 8412670144302153367576) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623157) (lf 8043735278220454035508) (lf 8120623157) (lf 8120623157)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 7449862207) (lf 7674701306558673305632) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 8486529194683838267446) (lf 15369674949) (lf 15369674949)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 8781623050071129653290) (lf 3178801) (lf 3178801))) (node (node (lf 126456052383911) (lf 837761897721184296) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912724082829) (lf 131956428636256) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258153) (lf 6493929535256949604372) (lf 7047258153) (lf 7047258153)) (node (lf 3490145) (lf 8560262136579375169606) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 981877083784003624) (lf 15637749897) (lf 15637749897)) (node (lf 14966989007) (lf 981896874993303628) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164705535279146) (lf 6494019607249497178132) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14026940557) (lf 6641584554839210524696) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 981879282807259180) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215052822) (lf 8855446081551400173658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16174948529) (lf 7674737329858134196246) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969714099905612644488) (lf 1035911485232824344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 1026919679140855860) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338139) (lf 7969714090555602108424) (lf 6510338139) (lf 6510338139)) (node (lf 3293449) (lf 8560262115688654241824) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094341) (lf 8412670162993851039802) (lf 7047094341) (lf 7047094341)) (node (lf 61029942616135) (lf 7969669056758351577100) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277119) (lf 7305793463174249873470) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 128655344107691) (lf 1080956277599633448) (lf 128655344107691) (lf 128655344107691)) (node (lf 7584096337) (lf 1026932873280389196) (lf 7584096337) (lf 7584096337)) (node (lf 7315693645) (lf 7969885233938512265236) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801187861) (lf 7822239225953552613400) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074931) (lf 100067638165556) (lf 4094074931) (lf 4094074931)) (node (lf 8120901717) (lf 1035953266674679908) (lf 8120901717) (lf 8120901717)) (node (lf 1859763) (lf 6494019610548032061466) (lf 1859763) (lf 1859763))) (node (node (lf 119859250970779) (lf 8633850931400998748188) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341807) (lf 126456051843126) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8191147077034557440008) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7674728331454972461094) (lf 3293463) (lf 3293463))) (node (node (lf 8264866511433774596240) (lf 8634085118581622439964) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12175328513094859710474) (lf 126457528238156) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407143526599) (lf 8781415867995595816972) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 8781587032269226901566) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112161729937549) (lf 3441023) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8486484175180238897236) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090831) (lf 8560009908611962896406) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189259) (lf 1071953476190060592) (lf 52233044189259) (lf 52233044189259)) (node (lf 7986667575) (lf 7969741125347505913888) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728711) (lf 954863184614424630) (lf 1728711) (lf 1728711)) (node (lf 15101272273) (lf 7969885227341442498568) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 7231979454286396899370) (lf 3211559) (lf 3211559))) (node (node (lf 56627600613411) (lf 8486276985408123666472) (lf 56627600613411) (lf 56627600613411)) (node (lf 51132727140427) (lf 15704342614) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047274597) (lf 7969885229540465754124) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 8191327254005001420868) (lf 3440987) (lf 3440987)))) (node (node (node (lf 113261375897744) (lf 15301640203) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040583343) (lf 128654404042796) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1053958869091172436) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 7969786155846221561878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 981868287690981400) (lf 1677893641) (lf 1677893641)) (node (lf 3557105689) (lf 8634031088580233429044) (lf 3557105689) (lf 3557105689)) (node (lf 122060489179290) (lf 7305577260705321746440) (lf 122060489179290) (lf 122060489179290)) (node (lf 210014103650366) (lf 7305793446681575456800) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4228112407) (lf 125354795368476) (lf 4228112407) (lf 4228112407)) (node (lf 5839118407) (lf 1035927977907241014) (lf 5839118407) (lf 5839118407)) (node (lf 1925347) (lf 6272559594774731063308) (lf 1925347) (lf 1925347)) (node (lf 3309873) (lf 7969849220534656024624) (lf 3309873) (lf 3309873))) (node (node (lf 3288670247) (lf 119858042454056) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260748) (lf 131956697071716) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121032745) (lf 7969669061156398088212) (lf 8121032745) (lf 8121032745)) (node (lf 3424613) (lf 8781695123058330501190) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 92367030501416) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 8265123241897275113548) (lf 16040714443) (lf 16040714443)) (node (lf 130857656139978) (lf 7010555462912068419604) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879587985) (lf 8264898033328603856920) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 8855419034664868462636) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973401685) (lf 1026940569861783642) (lf 5973401685) (lf 5973401685)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547))) (node (node (lf 972865490711117960) (lf 92369446043676) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454618) (lf 1053941276905127988) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909938719) (lf 7231871349203642138632) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260685) (lf 7010528451209908797478) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884652056) (lf 954848890963263516) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7046995977) (lf 102262635151418) (lf 7046995977) (lf 7046995977)) (node (lf 108203214782563847118798918) (lf 7305604284502109274124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 8560172060188781084734) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 8855491109851092566092) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 8781587009179482718228) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 8855256894083166552088) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170901) (lf 7822257255745224917044) (lf 12148170901) (lf 12148170901)) (node (lf 6510288921) (lf 1053968764695822438) (lf 6510288921) (lf 6510288921)) (node (lf 958565) (lf 7969849208440028119066) (lf 958565) (lf 958565))) (node (node (lf 33537319477275) (lf 98966515908636) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911309471) (lf 7822338321638029361206) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 7674701293364533772296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 7969903258232626429990) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837687255184) (lf 8634103132980131954716) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 120410416455883) (lf 14227783764) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 7674638245168773726220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 8560289153779092930622) (lf 3375445) (lf 3375445)))) (node (node (node (lf 253963) (lf 11274616843) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 102266124582956) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 8412724220483030745172) (lf 1745107) (lf 1745107)) (node (lf 131407411994831) (lf 7453232285785140805654) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12215058583) (lf 7822338305145354944536) (lf 12215058583) (lf 12215058583)) (node (lf 855784546461073558) (lf 8043699249423435006004) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905995) (lf 936859781019861066) (lf 52232909905995) (lf 52232909905995)) (node (lf 8121032793) (lf 7231916398394055458848) (lf 8121032793) (lf 8121032793))) (node (node (lf 87971467575444) (lf 102265050841116) (lf 87971467575444) (lf 87971467575444)) (node (lf 1017928978064261316) (lf 1080963973643943990) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 1013431976446263456) (lf 7969930263337716285448) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326247) (lf 8781505956480817807402) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952419553286) (lf 8043591156435308150824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 125358956118106) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121032807) (lf 8191291194421656813580) (lf 8121032807) (lf 8121032807)) (node (lf 3211615) (lf 8781695121958818873412) (lf 3211615) (lf 3211615)))) (node (node (node (lf 3288473613) (lf 1080976068271767563) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 8043699245025388494892) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 1053965465221333078) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510992464) (lf 7305766419586253045782) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893705) (lf 1053925882802651160) (lf 5972893705) (lf 5972893705)) (node (lf 1405152774043533336) (lf 1008905279020646452) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241869909) (lf 6124994647185017716744) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 8560172043696106668064) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 10469965852) (lf 10805829783) (lf 10805829783)) (node (lf 15436726471) (lf 116560715481146) (lf 15436726471) (lf 15436726471)) (node (lf 59930162520133) (lf 7305577262904345001996) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473717) (lf 7969876242132420296752) (lf 3473717) (lf 3473717))) (node (node (lf 7046766631) (lf 128654135607336) (lf 7046766631) (lf 7046766631)) (node (lf 5436465227) (lf 15436021862) (lf 5436465227) (lf 5436465227)) (node (lf 132506789388457) (lf 7305604288900155785236) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408231) (lf 8560262138778398425162) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 8560289163674697580624) (lf 155653)) (node (lf 11342766217) (lf 8855355982071061905448) (lf 11342766217) (lf 11342766217)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 6715317487938654404632) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 918828890037256236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 1053968763756265558) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074417) (lf 8560145016600784257046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307817394327) (lf 981868289704280088) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638710399019) (lf 8855419039062914973748) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 7674521149379438624776) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 8781541979780278698016) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 8486421093999130017820) (lf 14966579355) (lf 14966579355)) (node (lf 5973352519) (lf 126456320278586) (lf 5973352519) (lf 5973352519)) (node (lf 13134604257418382426180) (lf 8559955859918876213260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309881) (lf 7969930285327948841008) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 8486529186987256873000) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 981896877006602316) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 8560081965106489327636) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812111379) (lf 8633850929201975492632) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8634103141776224976940) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 8486529217773582450784) (lf 53332287348761) (lf 53332287348761)) (node (lf 811059) (lf 8781623039076013375510) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 8855193845887406506012) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 837769594302578742) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195727) (lf 7231889363602151653384) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 7305766428382346068006) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954589) (lf 8265123215508996046876) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101532535098593296452) (lf 1053944575440011322) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 128108608643239) (lf 7305631306099873546252) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 8560181067388035842110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 81000834017453136398098442) (lf 3441021) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234445) (lf 810742498980167724) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898670284) (lf 1026937269984608340) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584210991) (lf 7010456384819777716246) (lf 7584210991) (lf 7584210991))) (node (node (lf 116560313385109) (lf 837753101628162072) (lf 116560313385109) (lf 116560313385109)) (node (lf 4228309015) (lf 116560312827956) (lf 4228309015) (lf 4228309015)) (node (lf 123159866671256) (lf 855760902866583564) (lf 123159866671256) (lf 123159866671256)) (node (lf 8121147495) (lf 7969885237237047148570) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 8633886960198017777692) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015575691422) (lf 8855355989767643299894) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944727638820388896) (lf 7453367386077380771848) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178785) (lf 8781623047872106397734) (lf 3178785) (lf 3178785))) (node (node (lf 15369412777) (lf 1035913684256079900) (lf 15369412777) (lf 15369412777)) (node (lf 14698537163) (lf 128657088397396) (lf 14698537163) (lf 14698537163)) (node (lf 8781695141208057757862) (lf 7969849200743446724620) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 8560181070686570725444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81605370723245044590002182) (lf 12214255623) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 112161729380396) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 8486529211176512684116) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913600174) (lf 7305676347593705472022) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1677910037) (lf 918817894920978456) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855355988668131672116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 7231754255613330292744) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 892989) (lf 8781442900588476366880) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 8855274910680699322396) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 8634085132875273601078) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 8781623031379431981064) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 8781587021274110623786) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 8633895973994342301736) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 125359358771296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227497) (lf 8781623033578455236620) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375457) (lf 8560226107782356140102) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3342701) (lf 8781695132953935151192) (lf 286739)) (node (lf 128104447402121) (lf 8412670153098246389800) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 8634031101774372962380) (lf 7449862223) (lf 7449862223)) (node (lf 61030076604459) (lf 8191075026037589147668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 8412417942723020161048) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 8634031084182186917932) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 131949449314390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175145169) (lf 7674728322658879438870) (lf 16175145169) (lf 16175145169))) (node (node (lf 119307280490633) (lf 8634103130781108699160) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834534455804051482) (lf 1008905280631341108) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105180088500219139439820828) (lf 7231844327605877866504) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 954848888681562140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973270537) (lf 8043699252721969889338) (lf 5973270537) (lf 5973270537)) (node (lf 15638241477) (lf 7305586270103599759372) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 8781623053369664536624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11275468937) (lf 3375481) (lf 11275468937) (lf 11275468937)) (node (lf 102266259734699) (lf 8855473075661373751336) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965261) (lf 8486529206778466173004) (lf 7583965261) (lf 7583965261)) (node (lf 7584194661) (lf 8191237155624174780436) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801122323) (lf 810731501582188568) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 8855491092258906521644) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 1053965466160939104) (lf 6510288981) (lf 6510288981)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635))) (node (node (lf 102265185861787) (lf 774704903586414620) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7305703361494888349704) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 8560145025396877279270) (lf 3162391) (lf 3162391))) (node (node (lf 123705863938193) (lf 8855419025868775440412) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 119860458373196) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 7969741114352389636108) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293515) (lf 7969930293024530235454) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 116556286312532) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449927727) (lf 7305631311597431685142) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 125356405981236) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 972865488294707232) (lf 123159866671256) (lf 123159866671256)) (node (lf 974935) (lf 8191327230915257237530) (lf 974935) (lf 974935))) (node (node (lf 85837127663780156267462668) (lf 819740899860201500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728709) (lf 8412670160794827784246) (lf 1728709) (lf 1728709)) (node (lf 15101321425) (lf 8560172030501967134728) (lf 15101321425) (lf 15101321425)) (node (lf 3293473) (lf 7305703380186586021930) (lf 3293473) (lf 3293473))) (node (node (lf 15302295720) (lf 94569274638376) (lf 15302295720) (lf 15302295720)) (node (lf 1053962173398221003) (lf 15033172054) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908841) (lf 7969876222341210996748) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 8191291225207982391364) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 8634112170965712289876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 7231916392896497319958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910025) (lf 8486457120597125791768) (lf 1677910025) (lf 1677910025)) (node (lf 3691323417) (lf 8265096207105371308084) (lf 3691323417) (lf 3691323417)) (node (lf 120410684874907) (lf 5903624711100845686792) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640652382) (lf 7969849211738563002400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080595991) (lf 10469687324) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8634103147273783115830) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 5682263784414951669772) (lf 1876195) (lf 1876195)) (node (lf 3211569) (lf 8560289142783976652842) (lf 3211569) (lf 3211569))) (node (node (lf 1035927981531660455) (lf 112161460944936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724033677) (lf 15033368672) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098345) (lf 7231799298206673846292) (lf 8121098345) (lf 8121098345)) (node (lf 3514795) (lf 8781623065464292442182) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 1008898681950879784) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040730831) (lf 1026932871938097228) (lf 16040730831) (lf 16040730831)) (node (lf 13355929156955920744490) (lf 7305676346494193844244) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715081) (lf 6715371531134182948888) (lf 10805715081) (lf 10805715081)) (node (lf 797232803100295312) (lf 94566053756972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038389123694614) (lf 1008926171352268890) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367650955440) (lf 7969885235038023893014) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972865490711134356) (lf 8855491081263790243864) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 8855473082258443518004) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 8560009900915381501960) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 8781623044573571514400) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777233) (lf 8486457122796149047324) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436383241) (lf 8634031091878768312378) (lf 5436383241) (lf 5436383241)) (node (lf 61029942616103) (lf 8559964867118130970636) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 7453367415764194721854) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 128655344124075) (lf 6715425585324827770924) (lf 128655344124075) (lf 128655344124075)) (node (lf 7583965201) (lf 8634112166567665778764) (lf 7583965201) (lf 7583965201)) (node (lf 7315693613) (lf 8781541973183208931348) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801122309) (lf 819738700836945944) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187605) (lf 819754093999734836) (lf 3557187605) (lf 3557187605)) (node (lf 5973385241) (lf 8855491123045232099428) (lf 5973385241) (lf 5973385241)) (node (lf 1728691) (lf 7969786158045244817434) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 128655075131446) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051161) (lf 8560081958509419560968) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326231) (lf 7969876236634862157862) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505688) (lf 8855446047466539712540) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 99740291233317385855918090) (lf 128656551526476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 7010555458514021908492) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 8191327250706466537534) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112161730035853) (lf 3473791) (lf 112161730035853) (lf 112161730035853)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8634058127770183745620) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 8781370837496880168982) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985504407) (lf 128653061865496) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 12080578612) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189211) (lf 936853183950094398) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 6494019613846566944800) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859783) (lf 1008906378532274230) (lf 1859783) (lf 1859783)) (node (lf 123709622460577) (lf 8191246156226359771144) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7674701312056231444522) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 8855211866882985787432) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 16107044950) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 8781541968785162420236) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1080980466855444564) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 8560081966206000955414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893717) (lf 1008889885857857560) (lf 5972893717) (lf 5972893717)) (node (lf 8120606761) (lf 8855392017465150701620) (lf 8120606761) (lf 8120606761)) (node (lf 120410617757850) (lf 7674512142180183867400) (lf 120410617757850) (lf 120410617757850)) (node (lf 1974497) (lf 7674728328156437577760) (lf 1974497) (lf 1974497))) (node (node (lf 6375596055) (lf 126454307012636) (lf 6375596055) (lf 6375596055)) (node (lf 6912925767) (lf 1053942376416755766) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 8560145030894435418160) (lf 3375413) (lf 3375413))) (node (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 15301804132) (lf 112713499443340) (lf 112713499443340)) (node (lf 132506789404901) (lf 8559964871516177481748) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457381) (lf 7969930299621600002122) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 8265123222106065813544) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 8412697194487219961932) (lf 14966972615) (lf 14966972615)) (node (lf 130857656139946) (lf 7231916391796985692180) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14027071633) (lf 6715389545532692463640) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 981879284820557868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882133) (lf 8634112174264247173210) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 8560226081394077073430) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 7527028272577902870556) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 1080962874669400116) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376087631) (lf 7305658325498614562824) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 7010555472807673069606) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884652048) (lf 981870486714236956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7047159889) (lf 1008908579166224442) (lf 7047159889) (lf 7047159889)) (node (lf 108203214782563847118798886) (lf 7674539165976971395084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 8781532989073698357310) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865974057410602) (lf 810742496698466348) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 132506252353741) (lf 1053954471044661324) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929895) (lf 8191327227616722354196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136316053) (lf 819738703118647320) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 8412553066105004310580) (lf 12148162708) (lf 12148162708)) (node (lf 66526963769369) (lf 1080990362460094566) (lf 66526963769369) (lf 66526963769369)) (node (lf 958549) (lf 8191210137324945391642) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 7822230220953321111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 8043699250522946633782) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287299617) (lf 7969849198544423469064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 7969930279830390702118) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 119860995244116) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 8781695118660283990078) (lf 3391829) (lf 3391829)))) (node (node (node (lf 385031) (lf 1080956277062172683) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 8486511196778003169364) (lf 1794259) (lf 1794259)) (node (lf 131407411994799) (lf 7969741119849947774998) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 100066162573463) (lf 918817892639277080) (lf 100066162573463) (lf 100066162573463)) (node (lf 1107989974220161190) (lf 8265060178308352278580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 999913474338046032) (lf 52232909840411) (lf 52232909840411)) (node (lf 13872496543863466164312) (lf 7305703374689027883040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87971467575436) (lf 7527109337371195686940) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 100063611895862) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8191291192222633558024) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7969876238833885413418) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 8855247895680004816936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 126458467762266) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 8560226075896518934540) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277151) (lf 7674755370644922777670) (lf 3277151) (lf 3277151)))) (node (node (node (lf 5435957261) (lf 123153356161031) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8265060173910305767468) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 1080987063388209238) (lf 117112082825364) (lf 117112082825364)) (node (lf 13577312605488510992432) (lf 7453340372176197894166) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88520954929301) (lf 1080947480969527320) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405189058061565976) (lf 98964100268084) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6241869901) (lf 6493929528659879837704) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 8781532972581023940640) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 7822338307344378200092) (lf 12819112095) (lf 12819112095)) (node (lf 5436399685) (lf 12482953274) (lf 5436399685) (lf 5436399685)) (node (lf 59930430971973) (lf 7453151215494289850380) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522869) (lf 7674737344151785357360) (lf 3522869) (lf 3522869))) (node (node (lf 3288670217) (lf 131952670539816) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 131957099724906) (lf 5436465223) (lf 5436465223)) (node (lf 131957033582820) (lf 7674539170375017906196) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424615) (lf 8560289160376162697290) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 8781695128555888640080) (lf 286725)) (node (lf 15637749927) (lf 918826691014000680) (lf 15637749927) (lf 15637749927)) (node (lf 7449731147) (lf 8265096220299510841420) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084387) (lf 7305631310497920057364) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526761) (lf 8043735273822407524396) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 126451891093590) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194321) (lf 8781505945485701529622) (lf 16175194321) (lf 16175194321))) (node (node (lf 119307280507017) (lf 8412724187497681911832) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 981883682867068980) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 7969669054559328321544) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 8560199065293870940192) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 8633995046589074866204) (lf 12819095703) (lf 12819095703)) (node (lf 7047094343) (lf 128655343566906) (lf 7047094343) (lf 7047094343)) (node (lf 13134604257418583777348) (lf 8781316788803793485836) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3359035) (lf 8781587024572645507120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001391241) (lf 3473779) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204361732267) (lf 8855464068462118993960) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223439) (lf 8412724216084984234060) (lf 6510223439) (lf 6510223439)) (node (lf 7315742821) (lf 8781442893991406600212) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 8855211858086892765208) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8855464070661142249516) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 8855464099248444571744) (lf 8120901719) (lf 8120901719)) (node (lf 679987) (lf 8560289131788860375062) (lf 679987) (lf 679987))) (node (node (lf 120407194837147) (lf 6715389547731715719196) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195679) (lf 7969759126551875895304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 7453340380972290916390) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954585) (lf 8412697168098940895260) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101532535097922191368) (lf 1080966173204283450) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 135805726957799) (lf 7674566187574735667212) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 8781541996272953114686) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 6863008545114027376684) (lf 11879686285) (lf 11879686285)) (node (lf 1008921229322190992) (lf 1035944469373567060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449960551) (lf 8191048005539336503318) (lf 7449960551) (lf 7449960551))) (node (node (lf 116560313417877) (lf 112160387203096) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691307031) (lf 12080300084) (lf 3691307031) (lf 3691307031)) (node (lf 123159866671256) (lf 936831193717538838) (lf 123159866671256) (lf 123159866671256)) (node (lf 8121147479) (lf 8781541976481743814682) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 100066027552796) (lf 33537050976269) (lf 33537050976269)) (node (lf 860289795624386718) (lf 918834387595395126) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179345) (lf 7674728314962298044424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 8560289140584953397286) (lf 3211553) (lf 3211553))) (node (node (lf 15369412781) (lf 8855491083462813499420) (lf 15369412781) (lf 15369412781)) (node (lf 15772278987) (lf 131955623329876) (lf 15772278987) (lf 15772278987)) (node (lf 9076843046387410583718) (lf 8191210129628363997196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 8781541999571487998020) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 8634103163766457532500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317645164718) (lf 7969759134248457289750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768329) (lf 954846689658306584) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421737) (lf 918833288083767348) (lf 3691421737) (lf 3691421737)) (node (lf 12765561280206010400794) (lf 7453115184498247565320) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 761917) (lf 7231979448788838760480) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 837755300651417628) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 8855446061760190873654) (lf 14295867589) (lf 14295867589)) (node (lf 7181459491) (lf 8560289124092278980616) (lf 7181459491) (lf 7181459491)) (node (lf 3457325) (lf 8191327239711350259754) (lf 3457325) (lf 3457325))) (node (node (lf 100067236446375) (lf 102265856147496) (lf 100067236446375) (lf 100067236446375)) (node (lf 100344827939109294114897932) (lf 126458870415456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121032805) (lf 8560289126291302236172) (lf 8121032805) (lf 8121032805)) (node (lf 3408225) (lf 8781587036667273412678) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 9518673074317735018500) (lf 3285391) (lf 8781695136252470034526) (lf 9518673074317735018500)) (node (lf 11879653513) (lf 8486457129393218813992) (lf 11879653513) (lf 11879653513)) (node (lf 14027448523) (lf 8855392030659290234956) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535475786) (lf 8560009907512451268628) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10805715085) (lf 8855139800492854706200) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 8855392013067104190508) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 8486511200076538052698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145137) (lf 7969876227838769135638) (lf 16175145137) (lf 16175145137))) (node (node (lf 119307817394313) (lf 8855464059666025971736) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584825526706189451290) (lf 8634103146174271488052) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 7305631303900850290696) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 8781587015776552484896) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 8412634134196832010298) (lf 7047012361) (lf 7047012361)) (node (lf 127558718603460) (lf 7453160222693544607756) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522875) (lf 8560289146082511536176) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11275534473) (lf 3408249) (lf 11275534473) (lf 11275534473)) (node (lf 128654538801323) (lf 8855491090059883266088) (lf 128654538801323) (lf 128654538801323)) (node (lf 62128917192781) (lf 8634103159368411021388) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 8781532965983954173972) (lf 7584194637) (lf 7584194637))) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 102266796671155) (lf 1053936878858616876) (lf 102266796671155) (lf 102266796671155)) (node (lf 66526963769429) (lf 1080987063925211232) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603))) (node (node (lf 119857371906203) (lf 8043555121041219354652) (lf 119857371906203) (lf 119857371906203)) (node (lf 34638576148511) (lf 123157516910646) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269275294) (lf 7674638242969750470664) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227927) (lf 8781505954281794551846) (lf 3227927) (lf 3227927))) (node (node (lf 123705863905425) (lf 981870488727535644) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979623499) (lf 123158993305676) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288167) (lf 6494019602851450667020) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342667) (lf 8191291221909447508030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 8265123246295321624660) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110620845065368920025317422) (lf 7674566193072293806102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517438318590189256710) (lf 123155503644696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 126455917625396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 972868786829590566) (lf 1794139) (lf 1794139)) (node (lf 974903) (lf 8560262112390119358490) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736230924) (lf 8043600157037493141532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1859781) (lf 8634031089679745056822) (lf 1859781) (lf 1859781)) (node (lf 123710025113761) (lf 8781532959386884407304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 7674638261661448142890) (lf 3326241) (lf 3326241))) (node (node (lf 15302295724) (lf 7527046293573482151976) (lf 15302295724) (lf 15302295724)) (node (lf 1679437) (lf 15301640278) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 8781532961585907662860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 8560226106682844512324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 1035944470581657684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946257) (lf 7305703369191469744150) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972893719) (lf 8634031073187070640152) (lf 5972893719) (lf 5972893719)) (node (lf 8120623145) (lf 8412670159695316156468) (lf 8120623145) (lf 8120623145)) (node (lf 122060489244874) (lf 7010429355525432049672) (lf 122060489244874) (lf 122060489244874)) (node (lf 210014640652350) (lf 8191210140623480274976) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 125358554316997) (lf 8855464076158700388406) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772475619) (lf 5903624713299868942348) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7305766433879904206896) (lf 3244337) (lf 3244337))) (node (node (lf 126456052433063) (lf 116559507521576) (lf 126456052433063) (lf 126456052433063)) (node (lf 114362968260804) (lf 126459138850916) (lf 114362968260804) (lf 114362968260804)) (node (lf 66528037642281) (lf 7305586274501646270484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375461) (lf 8560289158177139441734) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 1026913080728797224) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893198023) (lf 1080976068271849548) (lf 13893198023) (lf 13893198023)) (node (lf 13355938164155175485482) (lf 7969759133148945661972) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456905) (lf 92369177608216) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328744) (lf 8412697176895033917484) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 8486529214475047567450) (lf 1777753) (lf 1777753)) (node (lf 974965) (lf 8781541974282720559126) (lf 974965) (lf 974965))) (node (node (lf 972861642219094152) (lf 1053925883742339096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 1035926878395613236) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 6494001586253917896712) (lf 6510338127) (lf 6510338127)) (node (lf 3195149) (lf 8560289137286418513952) (lf 3195149) (lf 3195149))) (node (node (lf 10625473221738958618640) (lf 8634031075386093895708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047159877) (lf 8855392020763685584954) (lf 7047159877) (lf 7047159877)) (node (lf 57731273252903) (lf 8781325796003048243212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 7674728344649111994430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 8855473095452583051340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315497005) (lf 7969930269934786052116) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 8264961083723387158552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094074901) (lf 819754096281436212) (lf 4094074901) (lf 4094074901)) (node (lf 66526426865689) (lf 1053967665184194660) (lf 66526426865689) (lf 66526426865689)) (node (lf 135255098540210) (lf 8560081968405024210970) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236565) (lf 774704905868115996) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 131953610063926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 7231979435594699227144) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 1008892086491807772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175328519692063694858) (lf 131955086458956) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 127008828350631) (lf 7231916387398939181068) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 8560262132181328658494) (lf 3490125) (lf 3490125)))) (node (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8855256905078282829868) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8855419056655101018196) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 6272640665065582018582) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100066162573463) (lf 131951596797976) (lf 100066162573463) (lf 100066162573463)) (node (lf 135802505322647) (lf 7822338320538517733428) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278219) (lf 999903578733396030) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577773750) (lf 8781415878990712094752) (lf 16577773750) (lf 16577773750))) (node (node (lf 88521223348365) (lf 8633895967397272535068) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728715) (lf 1026920777310191670) (lf 1728715) (lf 1728715)) (node (lf 15101272225) (lf 8560181037701221892104) (lf 15101272225) (lf 15101272225)) (node (lf 3260711) (lf 7969849217236121141290) (lf 3260711) (lf 3260711))) (node (node (lf 88858040197222780681601030) (lf 774711502937882664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 983126) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 7674755338759085572108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 8781623064364780814404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1140957193) (lf 983047) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 11543707692) (lf 62125695688749) (lf 62125695688749)) (node (lf 118761551708356) (lf 119854821228630) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129722695761) (lf 8781442895090918227990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797321) (lf 1026904284635775000) (lf 2214797321) (lf 2214797321)) (node (lf 8120606745) (lf 954862085102796852) (lf 8120606745) (lf 8120606745)) (node (lf 999919527894007962) (lf 7969660047360073564168) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1966304) (lf 7969876233336327274528) (lf 1966304) (lf 1966304))) (node (node (lf 6375858207) (lf 128653330300956) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854511622) (lf 1080963974181027894) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930430972003) (lf 7010429357724455305228) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391797) (lf 7305793455477668479024) (lf 3391797) (lf 3391797))) (node (node (lf 57727649128487) (lf 125355600674856) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968211596) (lf 128658296356966) (lf 114362968211596) (lf 114362968211596)) (node (lf 128108608659625) (lf 8781325800401094754324) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506533) (lf 8191291228506517274698) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 581639) (lf 3539313) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8634085125178692206632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 8486484170782192386124) (lf 16040714439) (lf 16040714439)) (node (lf 130857655943338) (lf 7305703368091958116372) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14027202705) (lf 94568200896536) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 8412724198492798189612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106603545) (lf 1035947769116541018) (lf 48934106603545) (lf 48934106603545)) (node (lf 974931) (lf 8781587010278994346006) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 7822176177757792567324) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 102266795671606) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376054863) (lf 7674593206973476683784) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 7969786164642314584102) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 1053928081825906716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973352457) (lf 8855464078357723643962) (lf 5973352457) (lf 5973352457)) (node (lf 108203214755541699262988326) (lf 7969687071156861091852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 7674737351848366751806) (lf 3293511) (lf 3293511)))) (node (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 8412526040109193527340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123709085556881) (lf 1080976068808933452) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211051) (lf 8560262109091584475156) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 8633913994989921583156) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 1080992561483350122) (lf 8120901657) (lf 8120901657)) (node (lf 958517) (lf 8560145018799807512602) (lf 958517) (lf 958517))) (node (node (lf 33537051025429) (lf 8043591149838238384156) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015844192430) (lf 8265060179407863906358) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600517712) (lf 8560145008904202862600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 8560226090190170095654) (lf 3473693) (lf 3473693))) (node (node (lf 3422904355) (lf 1026906485001322524) (lf 3422904355) (lf 3422904355)) (node (lf 14698520779) (lf 123159530176596) (lf 14698520779) (lf 14698520779)) (node (lf 135805189808295) (lf 8560081960708442816524) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 7674737355146901635140) (lf 3424597) (lf 3424597)))) (node (node (node (lf 385055) (lf 12080021511) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8633913990591875072044) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8634085149367948017748) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 8560036930209727168534) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12215107735) (lf 8265060162915189489688) (lf 12215107735) (lf 12215107735)) (node (lf 1107989974220161174) (lf 8412634130898297126964) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 1071971068376105040) (lf 50033349713947) (lf 50033349713947)) (node (lf 958557) (lf 7674638256163890004000) (lf 958557) (lf 958557))) (node (node (lf 86321998758028) (lf 8043618171436002656284) (lf 86321998758028) (lf 86321998758028)) (node (lf 5704884293) (lf 8265123229802647207990) (lf 5704884293) (lf 5704884293)) (node (lf 6913040483) (lf 8560226073697495678984) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7674737340853250474026) (lf 3244331) (lf 3244331))) (node (node (lf 100617059377319) (lf 810740299956912168) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 128657491050586) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274537) (lf 8781587004781436207116) (lf 7047274537) (lf 7047274537)) (node (lf 3293535) (lf 8781560015069509140550) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2214731785) (lf 123153356161035) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 8412634126500250615852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551593620) (lf 123153356161110) (lf 118761551593620) (lf 118761551593620)) (node (lf 13577312604388730732592) (lf 7674701301061115166742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84122774184073) (lf 83570937479192) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308763640348606488) (lf 8265123228703135580212) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6241869853) (lf 7010438362724686807048) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 7674737335355692335136) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 918820091662532636) (lf 14966595743) (lf 14966595743)) (node (lf 5973270597) (lf 119859250413626) (lf 5973270597) (lf 5973270597)) (node (lf 107598678076773038304280644) (lf 7674512144379207122956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 7969885249331675054128) (lf 3178809) (lf 3178809))) (node (node (lf 7046832169) (lf 11275272232) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 15704457322) (lf 6376005711) (lf 6376005711)) (node (lf 128108541542568) (lf 8559982885914686996500) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457383) (lf 8191327260602071187536) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 8560289168072744091736) (lf 155659)) (node (lf 97318121824393) (lf 954855485751328808) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 8412670172889455689804) (lf 6375989319) (lf 6375989319)) (node (lf 61030211084331) (lf 7674566191972782178324) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436219409) (lf 7822122132363240767512) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 8265096202707324796972) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 1080992560946430038) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194289) (lf 7305793441184017317910) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954912905) (lf 8855446045267516456984) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 8412724202890844700724) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 8559964864919107715080) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 7969930276531855818784) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 8855355975473992138780) (lf 14966579351) (lf 14966579351)) (node (lf 5436399625) (lf 131953878499386) (lf 5436399625) (lf 5436399625)) (node (lf 15638241507) (lf 6493929530858903093260) (lf 15638241507) (lf 15638241507)) (node (lf 3391803) (lf 8191327243009885143088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92369178460297) (lf 3506547) (lf 92369178460297) (lf 92369178460297)) (node (lf 129205167038635) (lf 1026913082071089192) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 8634085144969901506636) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742797) (lf 8191210134026410508308) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570224147) (lf 774702706844860440) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 1026915281094344748) (lf 12282405043) (lf 12282405043)) (node (lf 5973401625) (lf 1026943868396666976) (lf 5973401625) (lf 5973401625)) (node (lf 13651122103079349665842) (lf 8781695096670051434518) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 123160269373646) (lf 7010555456314998652936) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522833) (lf 7969849215037097885734) (lf 3522833) (lf 3522833))) (node (node (lf 88521223381137) (lf 8486484144393913319452) (lf 88521223381137) (lf 88521223381137)) (node (lf 12101532535098593296392) (lf 116561923440716) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131407277777095) (lf 7969714092754625363980) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 7969903271426765963326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634470540) (lf 100067101294636) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118928) (lf 1053958868151484500) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7449960527) (lf 6493974572352735019030) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 7986405415) (lf 119858847760436) (lf 7986405415) (lf 7986405415)) (node (lf 14564360344) (lf 936833392740794394) (lf 14564360344) (lf 14564360344)) (node (lf 8121147447) (lf 7969930273233320935450) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 7527091322972686172188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630405) (lf 8043735279319965663286) (lf 1630405) (lf 1630405)) (node (lf 15101321433) (lf 7969876220142187741192) (lf 15101321433) (lf 15101321433)) (node (lf 3244321) (lf 7010555475006696325162) (lf 3244321) (lf 3244321))) (node (node (lf 12081004712) (lf 1053928082765594652) (lf 12081004712) (lf 12081004712)) (node (lf 129207314800843) (lf 14228062292) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 8560145011103226118156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 8560199085085080240196) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1433745) (lf 13690830855) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 11543429164) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 8855464092651374805076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1076488969238724782) (lf 8781415873493153955862) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214797335) (lf 8265096191712208519192) (lf 2214797335) (lf 2214797335)) (node (lf 3691421721) (lf 954862082821095476) (lf 3691421721) (lf 3691421721)) (node (lf 122610245066907) (lf 7674476113383164837896) (lf 122610245066907) (lf 122610245066907)) (node (lf 1711431637323710524) (lf 7305766425083811184672) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 1008906380142968886) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 8781695088973470040072) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 8560262121186212380714) (lf 3522861) (lf 3522861))) (node (node (lf 126455515512999) (lf 8633913988392851816488) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912724082885) (lf 128657893703776) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738601) (lf 5903633724897170210836) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440993) (lf 8191327255104513048646) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 15637815465) (lf 954855488033030184) (lf 15637815465) (lf 15637815465)) (node (lf 14027448519) (lf 954875279242330188) (lf 14027448519) (lf 14027448519)) (node (lf 13355938164705535475754) (lf 8781370836397368541204) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879456909) (lf 702645112806801432) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 954857687056285740) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 8634085152666482901082) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506789224625) (lf 8781532967083465801750) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 720660063086346376) (lf 1026904285978066968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 8855464075059188760628) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 7674566185375712411656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 8191327234213792120864) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793629) (lf 8265096193911231774748) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352517) (lf 918836586618650682) (lf 5973352517) (lf 5973352517)) (node (lf 1892455) (lf 7674521151578461880332) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 8781695110963702595632) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 1053944579064430763) (lf 1053934679835361320) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53331750395921) (lf 8855464088253328293964) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194605) (lf 7674737328758622568468) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801155093) (lf 7527091320773662916632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1080958476622889004) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 8855473108646722584676) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 7969741122048971030554) (lf 1859795) (lf 1859795))) (node (node (lf 119859250954395) (lf 8412490002516081475612) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 125356540198966) (lf 4228341815) (lf 4228341815)) (node (lf 122610177917086) (lf 7969786148149640167432) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277079) (lf 7305793449980110340134) (lf 3277079) (lf 3277079))) (node (node (lf 725166411895472272) (lf 8412724189696705167388) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12175256455500821782538) (lf 125358016593996) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608413863) (lf 7305676342096147333132) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 8560226103384309628990) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112160656195725) (lf 3408255) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8412697198885266473044) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 7969714098252183502870) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 125354526933016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 128654940913716) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189267) (lf 936845487368699952) (lf 52233044189267) (lf 52233044189267)) (node (lf 7986798679) (lf 8560289133987883630618) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 8264961085922410414108) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663175) (lf 8855392018564662329398) (lf 1663175) (lf 1663175)) (node (lf 15101321377) (lf 7674737322161552801800) (lf 15101321377) (lf 15101321377)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 8264916056523206393896) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 15435874390) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 7674737324360576057356) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 8781587035567761784900) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 8855491114249139077204) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 7674638250666331865110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 954846691940007960) (lf 2214797333) (lf 2214797333)) (node (lf 8120623129) (lf 8486457135990288580660) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244826) (lf 7231790284410349322248) (lf 122060489244826) (lf 122060489244826)) (node (lf 210014640521278) (lf 8560145022098342395936) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1026920778652483638) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 6124985642184786214924) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 7674701315354766327856) (lf 3260721) (lf 3260721))) (node (node (lf 1384489) (lf 11274993704) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 128658162139236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161833) (lf 7674521155976508391444) (lf 7584161833) (lf 7584161833)) (node (lf 3391845) (lf 8781650087062056714310) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1035920280117755944) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 112158239801420) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 8781415872393642328084) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 756688306053644312) (lf 14026940553) (lf 14026940553)) (node (lf 8855234388183685070992) (lf 8634058105779951190060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 8855464095949909688410) (lf 53332287348821) (lf 53332287348821)) (node (lf 958563) (lf 7674755344256643710998) (lf 958563) (lf 958563))) (node (node (lf 972865490711134344) (lf 1080947481506611224) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155454634) (lf 8855491096656953032756) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376087639) (lf 7010510420318724866056) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 8781695102167609573408) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 8855392004271011168284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973254153) (lf 954865383637680186) (lf 5973254153) (lf 5973254153)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 7527082324569524437036) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573325) (lf 1035940072535146572) (lf 123709085573325) (lf 123709085573325)) (node (lf 110016382146554406048989228) (lf 8191291198819703324692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339658901) (lf 8412535036313332006936) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363716799950764785684) (lf 102266661453876) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967257) (lf 1080989262948466788) (lf 8120967257) (lf 8120967257)) (node (lf 991349) (lf 7231979445490303877146) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 6715425576528734748700) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 12214796342) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 7305766411889671651336) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 7969885243834116915238) (lf 3293467) (lf 3293467))) (node (node (lf 1008894837821472912) (lf 8486529180390187106332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893214411) (lf 13691191372) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941383) (lf 7305703363693911605260) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 8781623061066245931070) (lf 3342673) (lf 3342673)))) (node (node (node (lf 647185) (lf 3539327) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 819749698234925100) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 981901275053113428) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 6494001593950499291158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10604445847) (lf 10201530392) (lf 10604445847) (lf 10604445847)) (node (lf 135801968320663) (lf 918833285802065972) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 936857581996605510) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147497) (lf 7010555469509138186272) (lf 8121147497) (lf 8121147497))) (node (node (lf 720662262378037388) (lf 8855256896282189807644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1859787) (lf 1035927976699150390) (lf 1859787) (lf 1859787)) (node (lf 15101206689) (lf 7674755336560062316552) (lf 15101206689) (lf 15101206689)) (node (lf 3309863) (lf 8560145027595900534826) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 123159932829786) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584161895) (lf 7969930265536739541004) (lf 7584161895) (lf 7584161895)) (node (lf 3178845) (lf 8560289157077627813956) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2214731789) (lf 983051) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 7822338316140471222316) (lf 62125695688745) (lf 62125695688745)) (node (lf 118761551708308) (lf 1026943867054456918) (lf 118761551708308) (lf 118761551708308)) (node (lf 62129454063665) (lf 7231979443291280621590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 1035911484024733720) (lf 5972959257) (lf 5972959257)) (node (lf 8120508441) (lf 981883680853770292) (lf 8120508441) (lf 8120508441)) (node (lf 6510321755) (lf 5903633718300100444168) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 8191237162221244547104) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 131951865233436) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 112162668904506) (lf 15503843527) (lf 15503843527)) (node (lf 57731139264581) (lf 7231790286609372577804) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424565) (lf 7674728336952530599984) (lf 3424565) (lf 3424565))) (node (node (lf 2751782921) (lf 126455112319016) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 7010456383720266088468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359079) (lf 8191327257303536304202) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8855446054063609479208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 8634058123372137234508) (lf 16040845519) (lf 16040845519)) (node (lf 129207784521898) (lf 7674638249566820237332) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7674638256168252833928) (lf 774702704563159064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 8634085127377715462188) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1053962167626055770) (lf 6510288983) (lf 6510288983)) (node (lf 974899) (lf 8191327228716233981974) (lf 974899) (lf 974899))) (node (node (lf 50031738740763) (lf 8264898035527627112476) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 8264979114614571089974) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 7969741112153366380552) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 8560081975002093977638) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 1080949679992782876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047094281) (lf 1026922977675739194) (lf 7047094281) (lf 7047094281)) (node (lf 108203214782563847118569510) (lf 7010483400919983849484) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 7969885257028256448574) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865974057410572) (lf 8633886968994110799916) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 132505178579089) (lf 981901273039814740) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211047) (lf 8781623037976501747732) (lf 7584211047) (lf 7584211047))) (node (node (lf 98966516727957) (lf 837753099346460696) (lf 98966516727957) (lf 98966516727957)) (node (lf 3691405335) (lf 837768494790950964) (lf 3691405335) (lf 3691405335)) (node (lf 123709622493337) (lf 666609718516678668) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023543) (lf 7969876230037792391194) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 8264952078723155656732) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015844192414) (lf 8412634131997808754742) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600517664) (lf 8781505937789120135176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490077) (lf 8191327237512327004198) (lf 3490077) (lf 3490077))) (node (node (lf 12148121769) (lf 8634112140179386712092) (lf 12148121769) (lf 12148121769)) (node (lf 15772262603) (lf 125358553464916) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266394310) (lf 8781442889593360089100) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 7969885260326791331908) (lf 3473749) (lf 3473749)))) (node (node (node (lf 647199) (lf 12080021515) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 8855274919476792344620) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 8855446078252865290324) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 8781397859094644441110) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 8486421107193269551156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625001034) (lf 1071978764957499486) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 958525) (lf 7969786161343779700768) (lf 958525) (lf 958525))) (node (node (lf 87971467526284) (lf 8412553052910864777244) (lf 87971467526284) (lf 87971467526284)) (node (lf 6778626117) (lf 8412697182392592056374) (lf 6778626117) (lf 6778626117)) (node (lf 7181475939) (lf 8191327221019652587528) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7969885246033140170794) (lf 3260715) (lf 3260715))) (node (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 131956025983066) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 8191327223218675843084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 8633995055385167888428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721043) (lf 1080989262411497558) (lf 52232775721043) (lf 52232775721043)) (node (lf 16175194345) (lf 7969849206241004863510) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307280507029) (lf 8265123213309972791320) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405189058061467672) (lf 8412697181293080428596) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510321749) (lf 7231799291609604079624) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 7969885240535582031904) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 8265060165114212745244) (lf 10671579287) (lf 10671579287)) (node (lf 7047012421) (lf 123157785346106) (lf 7047012421) (lf 7047012421)) (node (lf 13134604257418583777378) (lf 7969660049559096819724) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227961) (lf 8781541988576371720240) (lf 3227961) (lf 3227961))) (node (node (lf 7046766601) (lf 8265060171711282511912) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 16107110512) (lf 7449747535) (lf 7449747535)) (node (lf 131957033582760) (lf 8781343814799604269076) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359083) (lf 8560262142076933308496) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p42005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32880c07d002e44028a9c01b22a5435e052801921ad44862079120a093026c8245179812e41028bbc08b005145d61389108a2034404011517382f203ec06a517183521bd23b2c81b0ec945be2b4861ea2db0b0485e5125a24a065289ec1f3227944fe04d84468f271f7c3c9513d80fe44fa85ec259003605b489e8753217945ae0b59169858a1d5a3a9c75310521e3a72cc2c105863962548c51315211eb63ca87aca2cf0b140f889de81c3028407080caa2cb060c8ad44dd812a00aa26bc4dd09ae40ca8b1c09300511c862eb906e80c71c84031516185da2e228afc09d22bb103c038515b813a45662088070a2af122460850eda1da0102109c2130055451600b9144a2ab44940ce50dba1b6018a8a9c253217920ee04e91508f4f20ec3d3515184be01c2147c28f00e1437603190dd019928b651586451459453e1308070a29705b4018914aa29b0b243ab514b814a0b2487e51498c1240ca8a3c069053545160f9828320ba42f2392c72500c5450e30583b4a24f0394893471d8e3a018a8a0c0630e3a20e487250bfa17e075a89fc0eb0ead208642088210d4d44f61838334a197039403e81f3049a1d5e00b90e90fbe1d5c0ea800b000a432a874c0170e221cc487450dba1b607623c8c80d0f210a5e3478296a19b018c866819ca27708d414947618fbe1d8289cc18701ad1e7e3ca879ea1db43b403151378486071a880d101032944d60328292a2671c3438b421d860e0872898c4f708aa143c270512f84c60d02896c033043944ae0bb815ea253213c3c3c8410f0d449e00b807d02ca06540659125a1be1d1a891c7610fbe1c6a890c5af06f11ede047824500991c0638087b6a23f1b9c4168841107d44760328026a23718e42e447078e0e1f0288cc26103c9445e42787cf90821f3a88ac6390b8120be418882e8e471c8c03151138f961fac42a47bb90821eea888c18505bd443e36585130ddd0d160c08344a21b0a94197830a9097213442590a6a21704040165109882601c2883c08b00994416032804ca20720a43a951018e8e1c36414870ca1ff03940ca50fd8032018c86e80d0a1cb1da41414785909a1e123adc34907e909fe3ad90e504fd1c5641d8714a17342e413f50338d4e1b9c819881ea1f743d437750f98d6e43de85390f58dce40cc42550f398f61fb2878c57f218b1a9c86287eca1df20ec3ad50dba1b61d4a875c01b21d543b638e88390e251c0603187010e491c7e38f80628f3320a43cc50eb8376075a396c48906e91be605290d88def006403f81fb01d6018c38e871f0dee1be4385872d21d3008c00180caa18f431c03150e78e2a439641d876aa1c7103403850e1a1ba018a86cd0d900c5437e414872ca1bb1cb486dc8290e3d436639090570195431e391877185021bfe37f87708e5720e439550b78046018c85b870a8e6b203439a474fa18e1d3a86bc16b0195435641c874ea1a700cc1258083219d434600d81f103aa06543a788390e85433e0ca8063219b42dc3a1472f8e5e20343aa50cb8196008c864c72b218f20e438550c5909a207a861c6ff0ead430642788019082200285fc75700c61bfc39150bd8376075285dc27d2173018c3b490b790721c7285ac26d03c942ce13681e69033214c33d87058e0a2062858c6c10dda42be81186da8e13144429e470390962144384870310261fec33d81f10b3542b6252889e867f108c1f6433d867e01ac19e506d896e10c42f5906c8e0f1c1c41a50ab8a06064429f50a98d86176436d50a78d821bba852c1a702bd1dd64208774a14702dc84e50a1813606d284fc6cf06e6122a84ec2a70575426e037852ca1331b343775097816e425615482baa12714f43dd88410fc942460d380b902b1413e05c84768eef1b9c8278776a11f0aa4846c0bb0575208e24f83731fd51f3641186a68f7b20c43de47398f9a213439c508b8faa1fac3c550898f72421e42687cca10b1f34426882aa107026414950818d4e1f444188822a0ff122c83ec7b90f8b21343e2507b845a0c6a83cc8310eed41de064848ca0eb09a4115507384ce08b2838c3c107d941be375867910962134409506d8db641ae29e844d905e20c43f34443888601a422650698d7612642288464a0cf0c6418e906584d208b2831c211005941868308eff070a3c1a830c39b07123bf282fd05f1ab20e146a8505fa0b635741c48d4ea0bb1d3c41c8768836301a403681b0a0b70e6c1c18d54a0b3024c0838028a0af203439750558c56414e35c858520a31b9c3f8904f9062210a826c41f00e1412e1a5834d018a0ae435a41b98126043401441b3837201940d950498a9a411e208844aa08b01ac0da5043812a08340155041842200aa294c2650cc9149e294806d0a4d40fe04b802aa07b1044295503b812e00a281cc4fb075a189c81bc4df206b1b9c3e69033909a20f2818c82d0fdf21043f7423b847640be373876510362112816c6b30d56078416f502b8d661aac0bf818105b940a627d83ad09c9409e2dd901ca04b13dc2705023905631ee426884a98bf408c62f849b18f5408e25084ad189140864bb8323170d407e1948a72a03b099c0f6501b89ee143c22a84dea01f127c214900ea033129425b8bcaa02b4054176901796521284596501593de12844f9501397aa127c5f546db8d6e1b6a808c42b086230a2807c3730745) (q (ReplayFast.packedGroup 6 0x157c2c1528d8cf64a2e3828832a513445c2705287813602346be5123847200f4891912ca50b16ec0f65133a26600f2941c7e9104d4a061348070a4ff02840528d6aa1bb006486e527d8ade49ee36986b4a4f301a40338662a4ef05fc06e50e182ca4384067473d8a120ca401d83e50e7a052a93ac60f24e70cac10b8316a4e31f5442a87d30ffe18f4306869b0dd546861a0831123410a760478050852b0a7403382948c8f086c31e8f588a37146c32386eaa4df012c0af526d8ac62082935c2c31cb549a62ae857ea4cf114424b8466a4cb166c3ca87eca4b7114492d52638aba49863f7857ea1e31574878525f8dca125c289910f0a7e49763f48854a4b7125c887846724b31ef44285257816e0aea92ac5e70db5494e31e86eca4a31ffc90f524f84d20d0a926c45708e9492e2be92498fd6200a923d24108d91ebe3d783e2a48b202c382867ca487024402852418f82209a91fc45708ed48f609382a9063948ee3dd87ef0afa1a84232521f8c46487a91cc45708f547fe02591fea4631b042b483c109da48c430c52378c721baa91ac45706d611ea919c81f0fee1842918c6390a1a1baa917c7bd08c948b6405922b8ffe184a914c6af244f0d2c2c65225824e488e1e084f2a443089c18e521f8c7a184290ec5690c31486e1e084eca4331cfc41347af8fee1eba90bc7bb0a2648563f2853ca427049c27752118a22138a907d1e1241b114c905c7d124131ef4233520784d20d02902c7f7103d480e211853ca40312b4233846501520d6c8ffc15f07ea06342118542a3fb115c27651fb806a00cc3118610851f0a1c14751e189f247828fcc1ab034601c28fbc0b1029547d6113861aa3e7207c15191f18f0a0c3288fd11f0db547be1138316a3db1ecc3e951eb844e47a61548316a3cf0a8c1864e7b806a00bc73d4f25905e200a73dc42d07c1396673d8e59058a3c928f2c411088201c28f1c55f0c25478622984e4868b09a418983448e7b1ecc39e479d80361e743cc90c30e3e391600481d69c87023403847278b361ff4393475b8eb60f2a0b6c16d02d647820b6c16d1c8605cc75d416d82e205b40ba8e44a3c305bc0b68e809b67094412e8db2a3bf3e141278fb0a3bb05f404d9158a3b7004c00c807723ae03848ecc72b0e25475e0a0803ca3ab093c19a51d38ada18628e8c24f239f1c8c3c98334a39b01e41ea80151081472e8e58f7d072e3dd28e5c38107163de273dce591cf547260bf812a89cf139c0964297841e0a5a8e3c2c3019547161318292832f00f48cd8196a3870aa40954213812a084a8e0c167220146fe0b882c9019546f60bb814f02551d7612981bb060e0b243ae45b18b6216dc35a51bb82f606ba8dcc35306a21ad28dbc17b068146d63e687d109bd1d763ae8220a333058c8cc51b388a6137a8d8c3fd0e391dde3bb82b6a35f061c06a51ad8ad216328d5c4f70fad46a61328292a34f15742c151a58526468e0378444a3430d048cfc34305560c72868d0d1007941360c4904ca33b19440385175830a45d28cdc7150e89466600781372201465e28286e6a32b107c8c0519385aa0b3435a504d84e24132394c41b06f102d601e80b50e521c5a8c8c2c521ae463e39781d8a31b1044296518b858a435a8c4c5870d69461e1518308a30b0f6c01f433b857a0cea8c1d17f0e2146061388664a2ff1bfc141475d908a1d728bec673050545ee0c280d484ff092c13f821ea29709c41a05145a0a2160a8a1c7cb0d4d43b6045802aa1b7058c868c7190e920652865c09107d6014285fc34d06961ad282fc0232192435a82dc2710685407e0498107004d404e413884d8fd214f2424c2ff0baa20c2423c09b08892116881915285c3039486b42d985b21ab4170475f8ebe1e4419a484381064342420c02f21d920fe00d90be907b006c86d4839849a451210ec033043920c61278282905300d48a1482584b2452a396c4030e59206e2e5905e9023406480940e182ca0382407c165219520161ce905a8047005c01145818d7216022c1c6b90b050486018812083ab006c0ea4041805e010210fc033043d00f6017803c876300d41d84375803a0dd20edc01b03b5075e00d81d683b3006c0ec40d180320342066c0190199033e00c80ce8197006406543af806a0eba1d9c035076500fe017803e808700bc02142b78d7a0ada234c6bb08d111b635d846c88d71aec23544678d76119a110c03304410ed601a83b488cb1aec23247fba03e25da2c2c6b90b0915f635c857c8aff1ae42bf47cd90621f323f8c8310ff51f2641887c88fd720c43f847b1908220923d2c8410f611d8e42087628e77210439d477f90521dfa394c8290e511c7641c871c8f2f20e43d240898f2e02223c6c7970f191dee3cb877a8ecf1e5c3b347418f2e1d023f4c7eb0fd11f563f587d48f971fac3e547c18fd61f023dac7eb0f691cfe3f5873e8fff206c40247fd90361ff23d9c81b0f651e8e40d87a28fe7206c3f946fd909a1bf23fbc84d0ffd1e5642687f68c6f1e5431b480d8f2a20423f0c7950fc11f7e3ef880e8f071f7c3c147db901a1f6a3c0c80d0f011d2640687488dcf21243734827908e1b9a412c83f0dcd207e41e86e69017211437347d790861b9a353c8270d4d1c9e41286a68dfb207c3534637901618da285c7d70a1502263938088801b1bf400646fb8df6) (ReplayFast.packedGroup 6 0x39ea418c083106120a620088288e5b007439653d98406071a9c4c18327114dde0c193769a1f004c687533382f24cca947c625251d4c1e3119306a5231734948528584de4a129ebc18920b5499e27f926681c3006407053c5863e4f12273c18309cd4f56133822aa7874f0c02853d38796115c9e8c34908f54f3e1e58355242608c29e6c6a109c94f2e09384f0a793049c9e3c4ef0d660c729e2c0310066479a9e1c06704594f0620f826b00e14efe0939394a77b0aac16d52d5815e4b529ddc7eb0afd4ee6315857ca76f1ac42e2474f83b21d3c01153b58d660b7a9d9c2a9063144661009118a7632de41918968a75f0c8c4b553ad8f76119a756c363251d369e6d38ead0c5a18ac6164ead9b4e32cc3188c389b4f188c3138625185d33d61938329148504d609a8da71d5933a66f38d0501c633d2079c0f319d14eae04e80990ab14ea62f085d70bd632c29d3d1b90da61ca29d2c38726e14e8e36985670b7d4d6e16a856b0d69206e9ad881aa6c7025414d4805a6b635744028d60a6b74d8c9ad53a18162496a9cfc5ef0bd6289a9cecc6d06c630da899c00f22651cbe39780cea24b039c052813700ee44929cdc08b009d4e6607e80c0a72f083c120858b03914e5622b84eea727060c09550af8d8242bc375539189fe4e3e2568df6a71b0964160883ca26701d48998022a71703d403e8022a24b059489291c6a713105c274852aa70f15c41df8618a70b0b5c16793348cbf197c5de849b17d5197e24b84a1178d197632e806f0cbd49962ae92910c7e49926f8ccf501d637c29c1c49d094612a463053818c6215f29bfc37b1ab54df60a8804ea6f713e422984649b3b13e42298d9ca6f318ac33c5283a506150a9bbc4e902594dd615e8344a6e70504868c07721a136763dd8464826b050409a8d9ca6e34dc41c983991fc54dc67de839f1f85343e0a08077007d34366858d0f06f634329b7c37b1a054d5e1c293568e030b2440744358e0210d29b6c63f0b314dae38386daa1bb01fc0f9824d0e3a4374385800300454da61c483951a814d9e9b38fbf07423f0a9b3c39707323fa29b2c381071a0e2c7e9536387160e1c1c68ffea6c306ec41f50eb84a643aa9afcd5506fa352a695c37d1a55355e07481650339339e6ab83d519cd4d760939122a5af13e496b535ba6b60e741cf8fe8a6b73f7c1d08fe2a6b31bf4415479b8f361e6482b871f000e03329abc37f1a8945362af86250afd3aae2ae857c8b8f09648a645c38b8e1aa42e14d999b323aac09d8da29b33050409a8d98a6ab1a9434f848aa6a71cac06553518d821baa9a7c3c10c314d3602583f4a54f05ac9534cf18c661612677ccf106f633ba9a5c4f721f54d26228846499ef03b467b534781ce33a2675ccf701c633aa6f3c0f501e203ac6f340d183b61cbc06853458c4a40ca9a1c12702b10a4e1208292a683159c2e251438d9e450c84f51d582ce475299fc24d107d45a60759168a67b08cc891c2ab0631433e08280d68fbf116423c47618b5e4ab239bc06900ce199a38cc167219d08761d8864d0fbe1eaa01ec307047200f409080030016448a01ec7370e6a1d8438c821d000a00f299dc1fd0505448e1259122a67300640b98722a66f05c405080e3238d4cd61ab86b4a66703ec06b53318262056a997c11b075613c2996c80b0ffe1832995c7ff0fa5226e44d803b11054ca636186daa64718c4991532786c24c962af857ca6470d7c2f2857ca643115c2a6855309de46f491f531f82f64a02938c6230a2249c4350869d263b183486086eaa4e31444311927126114c6e31584ff0956178498cc36124754c5e350845f0b05496e27f925aa62b0f041f953138f6a1fd2988c3490b194c3e40587b307c94c361dd83f0a6170fd42a88474a49718ac31e855f24961832984c4f70a22137a983c63b0ac61832982c04b048d4c0e25f923ea6031fac40b52ff896e42a297ec7b91d0b1f142464e5f9d0a0b0472f52eb89fe1aec97552d38c4e4b4a97dc42b0cf14be697c8d8f079e362297cc3d307aa3a2a794ce81058a3ca297bc42d202500363c1800ca5eb4a0c29f52f398f61bb2978c6a725df1f0423252ed875a406a975c2a5065e3802974c7b125cf20b4972c6c10db54b8e054815ca5c31b9c3a0814aa5bf157c2bf52dd8bc615fa96dc21b0c1d4b661d684dea5af114c23352d588a2127423352d38abe086c968c3ad0c254b3e3bd87c2a59b003c01145a18b421ad2965c80b0e0a19e2964c7ff0f114b1e40587f30af94b163ff860ea57348143074ea9a1ea1bb2700c3212561365e6cb8d9fa572380409d8d9e9b2f365c75452c38a221382960ceb91dd604dc6e152bf8e0e119a95ec7cd10a14aee90487d6a23f49042324df78d6e447a6cbcdf70282365a95cc135026e35d26d3c13b1b4d4ade13381e6a193432406552b584c208040f352b38d361a8424552b18c52086c40f878506114abe80d84a10a1e1f3c3f2853ea55b08140f352ab8a5a019422452a98a9214b2953c0a521b93ade77281371d6d4a9601a84030e394a8e12c81750e3d4a8695085350a763bda950cfd10a723bd294fc181062604aa94ec6c90dd94a6e20e8378a5331a3c2078446a52f097c120822aa52749f478fc459018134ce9498d3303ee3c7a94ac093004d4a4e0fe81f103f63482948c62b24d1212e425882aa51f))) (q (ReplayFast.packedGroup 6 0x52fe36486450c2a52fc92fc7ff0656497aa5fc4530ac61b2430a8803100e1f343ea829f24324782a5ec3ab042e04e4a178acf29774f7456854b98bd61b6aa5bc6db08ca172c1ad858ca96718fc2ea90b0a96305fc09653df96362c6431193dea95b0ba459a54a58d460adaa2fc09b08954fce2298803100e1ef43ea94a4856304e41de8217075652b4a59945f0d7a51049f986bd29624f744b682b112e1510635e9441296b0c9c4bc545f8c4650bca32921f0c7a200c3ff885315a61b04376832b28bd526e2ef867aa8bf2b2c563945f0abe114c08d949aa9672b444bb94b1864e50d2a56cbfb159e2f0ca0b94ad17de505c35e862b0bbe4ba4a57c49b17a152b635e93e9196a327c4e3845301621f5c3de836108d5482691692090fad52ae20c86628563487c360855f08a6200c15887cca9531ef415a8466a4131a8490454a7a93a327a905d48108a612b490554a5a3c204f4233522ba4565202a51c6bd1c7625c290cc11b0631053690c814ca94315742e6862b258d4836255920d2901494635e9250a93f4904235549da06a5202a4dc7cd053e0c62a4cc8150cf1525e2b1922ca913145ca4454958d9218fc375520fa902114c255920ea927027414d5491869251baa47c33905b949c65648ad124e22b1aa46c32712da49c44bb548b864e25daa44c3731fdd521e12c9168a90b14442898c3ea7e318f49f84139876e04e2a41cbe717fa2f0ca3e8bdca903114c984547f958e2b0c5648ad328fb114c98484ad210b4214972481b88ca122c1bd853c900b206c402547788a651dc8f0547b96022c2458c8453095a51e69849477a1121192a37c24307e9208e63688231895518632290aea87f25e44b9864521614cf61b0923b10594abea3b8caa82730d241ab81391faf1634705c24328e104e61de8fd7048604e41d59461031a4abc062834904460fd421f8e0b00e104e61219461018a0d2411183ab28de01c409c8e0ba8d6085c99e83391c154cf61118217267a382e705943ea8ef144464f413982722b3aa3ac6ad063104e61d58217285e51840628138a8df10fc1fa52af95922b1c56992af1589518ea0493f49c171af41938e3b280104e6563893915962b24a3185111c7604e409e8e0aa8d30bb44fc4fd7877a046c1a48357048651a4a3794731fad38260878e08a41f02c49054fd78d7a51841a4821707560fd434594291fae2efca048e3a9faf12ac907896d12f225c428885e506c23f5a907c6bd064e02c471d920f17b13826264881119d2231c4428e09119951bea34834906ae51bca39c58d28e31a2c1fa546fa8c203141a4946aa8db421c3f1546b92ea2f9c5f78bc317ba02c428883611c5551a608d834906ae085c1d58acf07ea518ca33c68b0b195196a049406a8c74f8ca2f8ac2a8c310ec3ad473997c625c45df873917b147de4ba8be717862f7439cd2110e7247daa2fcac715964784915c55f24561f4aa2ec9e505da2c72a2dc4ad08d9516606e8116a8af0c7c8f3545580d606daa18d4310c29514e9ee8bc4a8a31bcc62e544f86e6166230ac5630c8a1852a26c63d0bbe42baa25c5130a7d181630286eaa8732c3471d9439246551261b09068a88f1f0441a92e4a88b031c24654438c7a42c2a20ce3b27ba32daa1fc979287b0ba44a2525b97c625c4058925b179950ee5e18be712ea02c492d8bd0a87318f4587525f90a61bb20a1cac912722b1492d814324bd50de31592e8a86b1af4a0c5433854250c63e68802a85f1adc35d8af4a85b18fc94e53f98d7a4f72928d42b27f238ec4059251194950a6a14942b864e25baa14cbe30d7a38ea651c5d91945438600c90e0a7cb2b4431193e4861b1b9c405878d0ffe0c32a13cf252651509650582f318d14fce9f994091c76202c9288c66a84749242bf54218c4632daa0fc2f3123150765fe941b85e627e2a0cce3b27ba2fc2a0bc32712e950561b0928ea827162c3495411905a1b6aa07c2ed12ad4f7631193dca81b2adc1918938a81709ac349540995860c9c4b4540795da2bc4a02c6b91c75500e2f091849c1302c4704540197e64ffe1748b2ea7b72b2c56993e30bca4f6a9fec26704654fee41786daa45f48bc40153f98c46189465248238c8a208a9fbc32f221a44a437653f5978638ec5df53f38c46189463353ef95da24ec55c8af10d7218942af8323245938ee31293ee9c13382471a85391c754fc63228b12a3e70c7c8f953ef8abe48b29f6c31f064e2562970c6bb064e02c497053eb85d22cca9f4ccbd0c5632d29f3c26b0cc54f9649c8ab715a20c8c9ee4e37892a38dc29a853b254211847054e379c6e3f2c29b8ef2861b184c351855f061a2aea9f1cacf0c4a2b2a9f0c4ad092e2bea9efcb1b16324f76902921ea7b72b4c5678acb25ca157c79286129c6f118471b85371c0d2c369ed8b0d0c462c3a9edc62b0c4a2c5a9d2c17703690876202821c807b093c01e419780ee065a9b6c18701b945ae0fb916aa38303d48e052658b9a49929b3c6c926d945a60fb9168a677093c99d517d810e45f2951c01b25454aae20892aa8e7b18d439e513d849a44f241cc07f10714b7631592dc9d5b1894756536588464e929abc38d26ad4c9e9b29366a4e318f493851858c4a4c9a03dc07b23094a6604e9298a55305f49544297813a0a5a8ebc01323ad471e0b891c6a42313dc9084e7b8c5a) (q (ReplayFast.packedGroup 6 0x2fbc35e8bfb0bc250daa60c47507ce1562a1ccbdd20362f42842c3bd0236085c1d586f31fae50e41a48475092a4f6ca15832712f225b490890852981505ea0b8acea98f05dc09654398de6046c1d59439280a0d2423a849517c653065f98bcd17b21b04908851108aa1f443e7882f0f921f9436d848b070a14f27ebc36b06ae3f5aa1cc6f302360eac1a48475092a2f9c5f78bfd17ba4844842c5e521094806a1c94050d6e2c42158c6b70d722c4209cc3bd02720ac4900804b282604c40ae815b22e2030aa5ec6bb0fae48b4a18d0792949504e0358232a7eb09a49efc18106814f763e79214a79b0c7c5c44b0f961a2c3a900c2b1133a04e410b83ab24022b0ca0986bd16f20c7c9fa5201877a04e402582b10de6085c1d586bb24024f74a1893df128217e42f993e508a62af45bf93cd17c94f9617989f0a7bf1aec025821707564f9455e8be327be2dfaa09c94118921a2c3469412a8631bcc90086bb27ba2f842298217075650c44a085f317122fe49e6c2a3279950c610b83ab17122fcc9efc31f1c754f7602586f307562b4c8ffd1ff158d480602583ab12472ff49ee8bdc856304e41de822305624f7ca1892010dea248ca5dc2f5118d503e1748b26a40350c4a0782b10446085c1d586f5124652bc900921f05ea2352a57c2f5119551ee1748b2aa8a3478c5ec5431978e503c111821707562f84900921f17fd503ea078bc2a84b0bd4469540f85622ff4111804b07562f7455e8be705ea248c469540d8db61b1c5994923809606a4491855127f30d249a6492382b6248c2ac53ef88da4c5c23253df877a04e41588223042e0eac70593df27de4fe4a068bbf042e18942af8613100e1f54a0786f31779503e80d8bb8a81b012c1d59201157a478ca03c6f317c54fe65e383ab24024fe48f1c62523c54fe61d5922b0de6329a915c4530a2252043e887cf0f7a1f94255922aa7df382c5f08bbb0de64f9610b83ab27ca1b8c5eb8bd9095a157c309880329524fb62288bc8a7cb1af410b83ab1c762f629efc3bd02722f745e186f300960eac5fe93dd957a2f9a915c53f08ce06344a1c0a924dd0ac611182170562382c5678ac715860eac900921f15a1248e206843d12450ac615886e30446085c1d58943159e4f745878801240220545768af315ea177c9154b0f8c26157c90f8b0ea7bb2bfc5828b030bbe487c91587f710254806229804b0756200c40387bd0faa478408d815d015211ac1ad934d081a4802915c63d249619e41ad8423269948060ae815b0186026c8f3c1a100e1250e15886e3042e250c56186f300960eac56391e723ff2af456451e7962248ac585495f83c2170a4a1cb0112be2bc2158c223042e0eac1588e0b128650bca5d4b178d361b6a4a1c04b07562c045788b1708a61aec4a193df23ce4d3421b843d0aae01c4091815aa3cf0d6c25885eb288e1192705c3671893012ca388b9386ae16324a1cb0112862bc24b1c82d106a1eec3f492008563012c10b83ab280e1aec15889631c7650e45888abd16131bcc5834abd88a652043e887cf0f7a1f9490049978faa215437549638756085c35d82b108a6088c025895f161a1f5c40f87bd210e4784a40811b161205740ad80a923f211ac206835b2699257e1d586f312872c64584947b095a5204905835b0f9e02a43f291fe9247048c03842b1960238ec57f413982720ac43c5d3ed28191e2655b811d12710ac61de8139133a4ff41a7821707560ac435e87891286257c55e89410f164f7435e899712c6114c15193cd1382159c2fa85c91392248c369940e8f171af49ee8b87023a479c3c587d523c2139422a8c48957b1af471d93dd18ce26ec55e8b9c92bf085c1d593f917bd250e09c82b1128625d410b83ab170a04748f3878b0faa47842728455188d250e1de8bdc8f131af44ce93fd069e085c1d58943172638ec5ec895f1722264408e91e70f121ffc30a8c630b8617dca12495f92862e4c1d582170d7a38ec5ec899d27fa0d3c2298e0b12be0a8c9e689b70b8617dc49082f313794f362b186c92861382e1d582170d7a38ec55e8b809727085c1d58bdd1c162e4c4ca811d23ce1e2c3ea921128a1382e5ee821712ea0eac5c28abd823a478484591e695731f043fa499d84d608ca158c139077a085c1d582b11286267455c8ae912762bc4579811d0c462aee55d86970d32184c99584e49577207c9169087279926761de81390562250c10b83ab0d764f94567494392820d24705494186ae4c42158c21707564fbc9f182b0861b1b4c16d42b18d76207c84382b11c760c3455d8aff023a2502158cabd1602250c08e91e082730ef410b83ab02720ac44ce940928a6522ca578327282e25b490f8453100612c4a5454b788a612b4a4094a90fa152bea4586df159e487c3608803105e1ef45638453297e2b342b384b1296d522ea5a8ad2a8a7522c568499d8272085c1d594bd0d7a2674a2993dd1785514e35e82170756514c637499da97a1af41118139077a0ac410b83ab2982531c9ee83ab295e2f7422994cb105a1eec3e7846709be02c428b899ca99717ac97254c98baa4ca2a63d4ab069e0eac5fd94c709622f7c22994c9105a1eec3e7846709be02c428b899ea9934b942e582e927462cd2a63c6bd17be52fc5fb54c5872214f2a61c4670d4a0adaa60c6bd042e0eac5ff93dd17f9) (ReplayFast.packedGroup 6 0x1aec5678bef176602c43188363104e1f04a2d4e0f9c124204707897926261aec5f98bb715a6528e193949790164f8e3f98eaca627189c3128c309c1f12b40a28e0921020eac9f18e0f292e25c44b3855f06c6527c2f393131231527e9c0903125c9525e31386251301383e35d80b1064e51fc7078627104e4ffc3e0836328b551fe19380b1095a1aec155831706564e845e68ba90c4a0d8c923543f8f8211b29f1c3ab15964f8c560836302862ac417689d726270a3412380371d5a4c4c1f1414385560c5c1958ac50286144c87c52ff851a1a4a920d23b25cd383e1748b2495df0bb44eb41459c12051470786f3042e420497a8bc328120eac57786bd25fe303c9208c6ca5ff1af41d592ff24822f0297fc3ab180a302430a8803105e4bfa577d42f15aa49045774e0f9c1e50fc5fe54658bf2506aa1fc1451c1e2b3ca1dc2f3038227e2707c1451c1250eca1f4dff9bfe383c09b8d84a8771bcc10b908107564bd4a32862728d625e44b986270d7649042b1942b0c2612b4a1d546b864e02c4a5e5465976e0704a31c2f313d550fe0a282170de62b4c56484ad287e4bd4566543f87561854a1dc803105e42a297ac5670be64c42917cbaf17de1af4313922d104e1a843e084670162528a0a2c1450d7a085c84083ab28c6051410b8e0921020eac9179417064e25c44b3925ba3c6200c3f58eaca483189ca4b52098c4e4822917c1450d7a085c7049081075648bca0292410962271c61d8c8901620d8c3188451293d4906a0286bd17a225d45d98451016218c495d522f828a382484083ab0de62fbc35e8217294602c45e68be3175e499c3139240828b1bcc1d58e092102085c56994650d762b045658ac912722b3c9f1836323c612b471d8803100e1ef43da846d028a0f8a907c2ab24f9197e5608acb158a2b3c1b191e308a2197c91750f78a264bd263cc4ad093631e471d8c76a103049c71bc35509dd382609c93c90dbf1b7c09c83bd0756533c37990811c120194a1d818506ae0d24062858d0382172c0158e369c1343dc84086df02720ef437994cf241e0aac1a180dd018a019c14381b51c12091a907c12d063938260e090ed1c1143de56190810de604e4a6783bd075643dc18e82ab20b60d0c1438693233f172ca3f50f7a1020cac37983bd0756046c5638ac51592478488b910ea1031b7c3798139299e0ef41d5831706361ac409694c7018a05fc1a483f50b1a07042e590ed1c6f3824a3f4739825a467a36fc6f302720ef41d586df23ee1ce4a048ac30d7a2f0c71b8c4d18b231845a48c410abe189436082a108aa40ca71bc6bd17762efc87b85110c4a0cac413831b0faa046c271473982720ef41a494cf07ea00dc1d586bb1c6e4204907925b0e720caca6a543b82ee05ec18d525b87ea00dc92d4739a41e0c6c08d8738a4b7483c39c811b06360caca1d862524b550ee35d8827103e1f5463d9481221e2f22907d4d928551ce635d94d70e7218e4996508182720ef4a0b9080a3ef0aac19c8316a1034204195943aa1030d241d5831b0236533c1fa803723ed38de1de81391c6e0caca694e3787560c5c14f8acf15921aec565855f15a62b1c36084532102520236fc139077a0d3c1d594db06360c7419586ad0d620aaca67905b0686019c143826d036a1a4c2e48349018a172c36f94091c6e1af49078c5d29963162907c6bd21ee2f0a71bd42f15da532c57846df8d7651fc36f942b299a2f9a36fce3728d61b7c71b86bb299650fc9078bd8a9b70ef409650f797762efc5e385110c4a43daa6acbd717962f8c28b86cb29a953661938979296e25b2a6bc6bb29a2091c34980370b96532c39c54d3a9a62b22a6ac62521f5534e35d8ac7158a4f8c28886cb028643eaa68c28d0395533e1f48691048d53365f194cb8abe1894a48d0510afd52369f192e915a54cb62af862526595226032812ca8e30f9ca37c45908e9510625286daa86f1bcca0c9413240e4f6c1ab899d27fa0d3c264949107ce0fa41aa847b01fe0b6415686b50daa51c42e15435905a1f3c80d5419851e012c9ed834908b211ec05c930b0991494617a88cc851f1164147836b24a2090c98553f1a7e242c2938c645291149461478fd70de942169838f2529912c3e35b922d0fae156c34d882f0b1a172c36d428f877a085c1d59085051e1bcc9ed8495161d480628b84de851f0ef422c828f210a085c1d592710d7a4944a469418a10b116490093db097e4212a19c6cb0a2e43ea9edc4592981480690086f4a7a3497429e520188b21bcc9005085817e4f42147d085077a4804a609435051e132236fc327287d0a3ea6086df092a088c10b83ab06ae0d241db847b021203fc085828f03160ce418786b50d7e4f6c193897112d625144b6855f23c61154a1953db842e4f6aa1ad085240253041d58217280a2b2c11184c906920edc23d810901fe042c147818b06725002900c3bd29822ff41d59200851f01c41478049087e027a9fdc06d0685480624a8be717de179436086db105a1f3ca1c444d8a7e113436d508588b20ef484294c124020dac23d812d017e019403684bf089651ba900c3bd29821254a639085042e0eaca1b8b0fa4022c3ca20832712da25dc4b585eb0c7a145c8574b0f95a22b4c58786c1100617ac9fd5201a86a4802a60c34908e950dea0b90850dea2b3ca60849517fa)))) (q (q (ReplayFast.packedGroup 6 0x1aec37993ff05562a74314881f210e2bfc10b831d023647845ec4aff8a0e1aec193881f0fee02c409994292416514254eca9524162a72500c143079601b4037813d02661ce410b8a010162141c1d586f328d6189c611920d1851280609983cb083201b40378739018a01a4027812d06920d5c3798a0095bf0bcc4fa4a01842e02c42838133075606d46ff8adf28d64bd42c685f90c4e19141798a0095bf0c9c2838217280a04cc91784ad285104f609e8ad2827f046c14f831c827b141c09986bb02862b7c312813d0dbe20243eb87eb07b904f609983ab079601bc034806d0692013c062813d042e1ce209ec50723c650144038ac70faa4784560813d027e0d8c6bb4739825a1ce256fc50702661aec0a183ab15be1b7c4048b09103e421ca718afe961318a451a4adf87560d3c09983cb00de01b4206841915be141c5848ac7159653b456693cf09624fca584c34906ae1aec1d587d7105e2c242c685cb09624b92584c6bb103e421c57fcaff29022c2256fc12d0d76189c56e8ad929da2b7ca5f82170e731ce418d551b8c721a4aa8cc8032a2f1fac934543fa87e1fd2a8ac5130dd5544e282865eaa230ba4523550f89fe253aa86c7951055542e41987fd0b3128f63128629147954262b18645289d541e1748b48aa0b18cc57655038bca2efaa80c801279d206e3f487cb0f821b2c2288513103553fe3599066a9fb0aaca7dc6d305bd050e1de8142a9f301ac0d7511f8d76447a96ac6bb25aa209a832c127279213bc3599065063153de1928926a9eb13fc4b754f3811e1a4a96ac7c125a9536e3eb94d78fd650529e3c6250fae41e43de949695db17949744a3fa4e61bb251cc4b125d11d9e148828900e1118683993bc87bb17948c2414382860f7423093c929b511869e494d682870f749e4846112d211845e1814329c611840a183ab14722bd435e8327075624a454788270f6a1b9c3b38c69265a532c31c85cb181e00ec1f0823f084628fa51cc92914722bb453252e185d22ce2576c6b7064e209c3da86e70ece2e9c01d83e108462efc99694cb047e18e45764a4b85d2292a576c5cb147f09cc3494a398d6e24a451c8ad515da0ca42af94e70fad11861ee93c908c225d40a194e302860f749e4846112724f2451f832512ce197c4b84a3fa792249a32fc6270cbd11861ee814308c228fc53893c71766046c31a803b25c14cd6228846695c30d5499a4a3f8d760eac5708a3f0c6a0ca401d88270f6a0d741f144618286538c23054f190161ffc9e754ed8be6170c34993a3223131e61748a4888c311841ee814318f229d449493c702364b84a3fc03b176d31e6494947f18f1536624d84ad18ed525e35d94cb056e1a9436c8466a8ff0ba437993c702364b8401d8bad28fe2c9263cc6bb064e24a43eb87eb14c63ab45364b93895a29aa494c62518f111861ee814312522b4c4bd86bb146a0ca437388270e821ed419486bb07564f1c08d8ac100760f8c0a5835b08c24ba42e58b92a79f158c322860c92f718a43138a369253050c56e8acb1582197c404c3291469197e35d949687bb050c1d5821729c6197ca7694d9279e265437086e5125225ec4c891e3100620243f58767251e0f7411e54d98dc204cc28494d9180e303c2af91e310061fac2f2857ea9db050c32f94d7279f0f0c9e7465f8286538c32f94ed1786085c1d58bbf280a53be1928a64a9db050ca71821707562b545788aed0abe478c4018af529cf1fac991525b85420ada919c6d32779482690486330c6229fa904caa30c6a30b263cc6290c4e29f232fc6bb0286538c9e19073042e0d3c1d592090cbe2edc5fe8ad30c4e48ca32fd20902861aeca7193c320e6085c1a783ab0cbe496c5388bb312ea2fbc1928635024e05741b1882718f202a4a1f525b8d76383c919d233064a298c53694e7124d48ce71d922d246625c42ad85630c72049c92d8bec8cbf24e4093815d02b6197ca75c1a90185539e1b191e3024e057440184ef01521ef4227846aa4b7172435584eea413050ca718217075648245db8bfd24b62fca904c14329c6085c1d586bb29ce0c9c9048a71176618d401d94e9a05e08f2904c0b1064e1aec1d58e3b175e31e490454e7946a2b3c56583291c7531e635d83ab0de631e2a72c03b104e1ed41f154e386ae0d24a70c58d0bf2071a840d0811779050e1de8142a103140c4b4497f92fe42044bd8501131d42062818509180925fe28284ff0a0e25fa0a1d0810286537ea6b94daa9bb26642848c0ea9b72e9c2848968a9b3302c2848994a9af14142838966a81f534c1a14e09978e0516a078ac28287050c5e18e092102050c0a2940915862f1c35e8ba70c4e207c63d86f3177a0ba459382ab062e0cac8878bb8a947528c15b41438de6050a707c6270c4a2eba0a1c1431c1e2b245f581c129ab0bcc4f94add8c4e189456e41438a62383c0a181c1283b50745674143a10214c470781c1028625e4a0f8938a9a7019c14394cd809e091a0a1c1451c1e1aec704908102862edc569862701620c9c41387c1297b499c5ea414383821aec0a180b1064e518c313882705e61f0493389ee828707044eb814305da2ac20a1cac10c4e050aa2dc6451599383e70490811c1e516c5f354a38d4a11aaa2dc96f28b61aec5648be329462eb2a2dc6270c4a3092707ce092102383c5fe941712ea) (q (ReplayFast.packedGroup 6 0x1adc24a8aeca91b050c09c93bf27e652343798ac8aa530bbc558548d9596179435b84b72919549e1ad80a908f5548e2818978a4ab1bcc5f54143877a050a8cfc6930b96532a0a1c1390de6115c9df83ab02861af492a931329a62fcc4bc83270fae4cb483c87eb0c8a2fe4947940f06b62cdc23d82a1233d534ea6989890a0226d2a69c5090a0630a2a07c457241d49560a181390de64efc92a94f702724efc9ff845709de04a4a1e83ab0d7a0d3c193932d280a18e4322821729a6503c18b86ad0d6204f491954e7a9ce14042818980a4ab1bcc9df925529ef50ac5d6850912dd50ae280850312cd49561d593bf0d7a1bcc22b94f724aa50ac9968645241e2f9292ad3bf075653dc22b92552a46509c9078972aa4712844b55255a77e53dc3608e0f05561af41a7845709de046c1d583270fae209c40f932d280a20bc39f8c7b0c72191410b8317065643e4887952325d249542e58bcf0b8607844f75523892a14dc91f80a9028d53de70786bd08ae0eac4b88327103e1fdc9e7920f17d9539e6128509135d2b7636990be82872b4c09c93bf0de62b741a7845709de04a41d5814315822b2c5648ab10abe548ca7394d3281e0c5c35686b1027a18e4a7b95258a262b12a73c55f0756085c8f194e71005548e2af86c1159a516c9e794b70b9e0b04a90c8030fe2166a0a1c1390de6115c1d58acb1592050ca13920f1599050e2508ac4827304e40a18bc2aa3b314427d8c08a96f19149e790c12539263e5a384f71691263611193048dbf1b7c27b84fd131d1b7e62685031319050e09c8143075652dc3798bbb177a13dc288951d0dbe54045328bc12a3f18a4a53551d869e0eac1e58ba7081a106431394ed294e2f02a33c34906ae519aa80c5670be6535e1b3858ca97f189ca5354b78de604e4a5b8143075652fc312855f17762f1c5de8511294e2f04a7b863929ad41ae83592e4a9ef18348609350a9af04e41a782e905e62c9c4f685f712bd52fe09c8bbea84f18949e785cf284d52de09c8ac2a94f4f3c86091fea93b18cc3d854839956322480d8c9ea8d70d84a28d2ef264946161b0918525df4bbc3fa543588a650a62288c74a7e7202449c53e3864e53da9f0c629154d268e28389a2857f0afc246523385d22cc2917d4350db548ae5d58ba924e22ec2906c4f90a0a306a4ecd20f06860c5c356813d8b7e17242fb81e482731bcc09c8143027a538c1d589d88aef15dc81949d992462fbc5ee8acf17ce2764647c63314e1276635d89d9155a0c94a53413d828604e41d5813d06ae0d242c685cb290504f60a18139124604f4906492389f213fc647413d82860eac09c813d12ea012c491520d87560f2c20684192906172ca688692a41718c41b1911ea33f02a415b49a389f213fc4d14e0b909e47fa09cc6f30272382ca71461589f213fc5eb413f8ac6114c35d87cf100220848f0813f0c2940d641390330f820acc2334e0b827240d47058beb02860d3c1d584ff0dbe0f2c2068419069253b48cf94810a221f5442a8bf923ff191436486eaa33f3274611864506ba10a47e74e0b827a050c8cf91ff09f22b6c70589a2a3ff467c0a1834f07561b7c1e5840d08320d5ca7693110b962eb431384b125ca20b4a808be4a33f050c1a783ab09fe12b430286df0796103420c835729da4c442e592e5105a20045d58627279e2f6a81ac13902860eac1ab919f262138ee229911e8dbf382c36f4b0785d2293a526c2e9149921761b1923a8c0b114c27c86c10d765204288920b13b21f5415988550c0a1a9a29fc1e12465146e19294ca827304e409e86bb02860eac28d853f09f2217453a8beb064a4fca42ec45309f21aec360885d0c4a157c4ec8a6b064a48bc54ec2b32065276627c86bb290252dc81a485d89f21aec5f18a6d290252dc31490348a7f1aec5348be117ae2f6419286290d8213fc2af922f0fae1fac15993172065146e5838ac7146a2b2c569885f10ba2b2436094810a2212b490587d30faa1f3c3ff88550fca478c28d90a70a7e14f410c80ef010a1c6209cc14313b22a7409c8beb02860eac5f98be129022af6a6b87d08273050c55e813909f22f5a09ccabd0dbe04e4982828d29a92af60a183ab09fe1b7c09c804b260a2af414693e4953b0eac1e5840d08322a745f58bf317c252043e887eb1d5a2eda54ecadb153a2f5c2298be31c762eb254ec6bb095a2a74a5b94810faa383c4134a9d97b2157c5d58363293e172c2f38693051a27c24ecc1430756276458386df153a2c149158b0a960f13e427f8afc953b050c1d586df009647fa4ecc3cb081a106456d89d916222b945828b0b08a64f8454e4adb89f2141427f8c1893b327645838adb15fa114c71dc4b1153927662568acb0abe27642298a9d1581276656c8363293e172c2f38693051a276254ec36308ca28069f187be827b050c09e850707561bcc56780b11402327c9068caa94032f9c058850724162f7209fc217027d04f6283813314021b7ca718a9d0a0e04cc50086df027a050c37983ab064e02c428386bb2852189471d87d7103e085c83c9087056e0a7c18e811b23c22f82a14c6bb194e2a9c64c93f38c5252729e3c08d00992a760a18507027a02c41938a0102661b7c91794e3153948be35d93c6953b0eac54e4dff842e2c26155831d23ee04b257fc62914d92a7619380b10a0e) (ReplayFast.packedGroup 6 0x52d4036806f1fae0d241aa834f02720eaca76847b0152501c3138c23182e49c461b54078d7a1f5ca18922c98930c9449a4487851e2b4c09c8459090e312497fd3f902720d245879470989304e4147814308b23122230c461062d31264b786bd0756538c5f986250abe4bfc3eb881f210e2f846248beaa5ff2f8427b8bea92df0c9453a4709993213dc653448782720a3c0a183ab1fae121c3128709283252d47eb86bd103e421c5f08beb0a224c24908869d023654dc87d470988b23f5c9f186bd0c4a1f5c3f587b10fca25bca978fd708ea2f845f5870907ea44140268067291249861a1907a8e131254211870892df0eac7eb93e312dd497e047804c890f050c1478fd70272121ca0c845917e60d2423d8b0901523f5c1d5950106ae1b5435a829f17c2497c37182b70ee631ec843925523fe137c22a8c84a4bf4954a538bf8a4ab145c2888c7c9faf28f464984fd136928f627b8503135927667eb8138890f0a3ca718bf2851f1bcc1478143090e0d241aa813913b228f46ffcb0f27b528f61ab835507961064036806f069e0eac0968ac7147a51d45664a3d8c4a529c2888ac893b30a3c0a1848706920d5c1e58419081a0d3c09c93db092a2b2ca0386c1075653b42c685cb0db620b44008a3c927b41cc18b448782721bcc22c848727b60d2458744878272050c4ec8459051e1bcc49e9419090e18942af834908ea12542f292e524c220b2243cacb08b20daca808475092a2c241ab858d0b961b5497286b5106620ac14f87fd159a31ec36086b70ac619148ff86fd0b32121c5624a3da79e2b324ecc139051e1bcc4ec94e324aa37fc565845927b612541d594270d82157ca718a3d159a0d241a783ab07ea11ec0a9835725fe18e432b860d24be41ea97fd0670d5a172409e907304da0c6a92ac2ab1bfe419c22c834907ea054c23d4dff869251c41aa8b0f88f602e426449d982720a3c0a186f30d6e0eaca7193f3147a24f4565932d0c72116409c86f329c64fcc565893d13b24fcc1a494f293b324f4587496f9bfe501249ec93d127e13f457e493d89ee140c49e495f85d20bd4456428f8de6050c4af834906ae0d541e58419081a01b4037828f069e04e41d5896f0c4a54f49ed847b092a02e4a78952b064a54fc92a82f313b220b497282f50b964bfc44a49d98abe20048f1821713b21fbc9918bb0aa7f0bd444e553d8c4a04b492a897328eb483c1a19475027925be0a1895f06920d5c1aa828f027225bc23d80b905e60bd446788950bf21632a98c4290a7953c6a788bad09f62f5aa78c4f70a022eaa4b7c3cb083210341a783ab12de25c44b6896729da144431394a712e5257ea78895ea99f157ca6754f18de6467aa67c5e5096e15fca0fd0310db5467e2af86252a6131269848adf8d4a52324afc6f302720a3c0a1895f283e467ca0c8c49260a0a3456f519f8d6e0eaca718bd917c629b457f8511064a207c87c908706564844984811b0d42467c18d541f92e2538c0e0941e92bf04e44af8e0f18922f6427b8be29c1f25b427b896e98930dac624495f92be13dca78495fa9c62f8a147c6b702860eac0998327051e18942af8e0f079601bc036895f245b1ce48cfc2172459383e3798139051e050c2af8625064e1adc1d59519245a209c99682170faa18e470794cf233e0a3417989f313e2144490890f9023654de195831a9c1f0c9c1d586b72a324cb431c86250fae1fac2af81331c1e1164a79835b0b0553ce1fa86b708ea1254974804d0b9653ca707c625064e2c3ea959470851f050c1a78139051e0f2c379813300da01bc39c821712be0d241aa83270d6e0eac5878be317b22ebc7078511245a48ae3509038961f085c4af8419081a0c9c1d594ed08ea125458786272455257e27e85090a061bcc60c428f826604e44af86f32a320a3ca9b8b0927fd54ee1cd839507123ef2a9cc6b1062d54de09981c105d20bcc58489deaa3313f42818bd692bf1bcca8c834f0756538c57f86b7064e202c3ff93cf0f62213c4af93512a6b2f8c2888bd892bf18e45f68be3064e1adc25b92e905e64ffc2e5895f13e9546627e94f1a9c62f62a60c7d7291b41e43f582b72a4e160a97ac457298149562e79519279d050e09c93bf028652341de925515a625e497a86bd07560c9c5db862729e22fe2a91d52317d55236a4683bd02724efc37994f6a91b0ef4a4655258ace17cc2c6548d8286523409c93bf0de625bca9283ab25ea25cca53851312d554963138966a91b050ca46952529c60c9c1d592f50d6e207c3fb93cf05e607044fb55258272115c3798627175a4bd4a608bb1092a42a45d8882b18f647fc2898ba8a91b1bcc0a183ab280e2b2497a8acd2a4a529aa03c6271581050e09c93bf280e050c4bc52558de6534a0a1d4070286140c92a41438272050ca038ad3291a4efc31286f327c61af45f58a750fae209c28d87eb0fd24a3c1ca83910a7a54ce2898bd4a91b2fcca03c139277e5234370940712e2157c2f2857f0fe620cc97284a512d5501e379948d0dc2140ca03855f2a6317942bf87f310662044972552d85ea233aa46c143027252349df93e315fe54b49df93e30d6e115c3eb87eb2a5611d4a97c35b251d2bb635b8aecaa5b501c35b881f18f61f5c41784b721522fb497493ff0be20aac36989f503c20b6c195910f17992bfe3128afeaa57))) (q (ReplayFast.packedGroup 6 0x2cf45ae835d26f5292e56a8a4b168e0ba462b4a4b95d22bc41928a4b151d2bc635e8af118e2554c6074af18d7a4b84174955316992ba657486350c4e2a2a574cc0b0c5229da56ad50718c11816a3786052b020aacab28ad515922b1c57487d1159e2b041d6948095d31ef49bd835d15812b56a378ad515d22bc457583ad0a2210a4aaf946c8c0b55943028c04a4f7114c8124d9d98525614649902919553016a378c05245a541435e82ab12de367493d9066a9c305640ae808d00a149ee41387d502364b0c5f04d9da45a541435e88270faa51bc6149585192632acaaf9028980b541435e8c5718c231c45478c0f064a554a601c453205129e61ae8baa947328e428084f7180528e660284fb1899181635e82ab2aca53841ad927b15b6181451c85cb0db248a48338a9702363674aca8a7926f6422684492c2ab2b1ec471d882d21522f6a6cecadb153e38ec5eb4a3995b628e425692e525d220b46ce8a7894732a7c51c55938d3a447a93dc6bd2aca51bca778bbd17862eec5328ba7075a18a43094a978ace49ea302c3251bfe49c45318a69075a181253cca970c4e18a453c52c388a64b0a54fca9f0c4e18a453d4a9f984e18d454f4a0d8bb22832a70c6f50ad65382ac8c96f15a52bbe5778ab0941b17c4506558f8c5e37daac6c4ab16cd562e17484ad2af5562627f84f91925561e25b8bbcab0b324c2298c60ab07324c63084f908d55606abe957f961612ac57a557d896e12c4575557b89622d22abcd5752aef2cdc17289fcaaeb0bcc17489deaae70bcc44a4823898231844118c70aacb5594832812720f614b41b3957188220ee41f6484b90964b92ab4c2f313d9559eab484ab096e559aa3bc4f928ed55ae7ff8f110a72401a9c1d569095612dc4779383189555a6ab584b12ad155be27b8c56aadb056493b8112aad731042528c60aacb0d9cab25569893231f2ab3c49f1895559629386f528de04e41f6868b28e9558e0af805101160462ab0c34909e52c062888b00a8df0da4a37509181724244028815caabf046c833555d8d6e1ec2aadc5630c76183a559c6c70d8a2acaa36c4f70a7a51b42714b0f961e11d2aacc4170a59555e1549555817a0aeaa44c5130a222bda4bdc97b2911554e1d68612aaa305ec0ac49db8bd617c44ed554f8c7a42baa37d54f099251baaa7c0b92a9b116423d4ad98a0213dc56c4fad897a12944794eedaa9a3eb429d8eecaa9b14dc29a8ee8aa973bac7d585391f65552636386c51651551e5fe8be120722edaaa1c95f2a862cdaaa2c50109ee2ceaaa1c2e711ad550612f822c927b24f4171553f903e421c814553d88ae049c27993bf2a6f105c83d852ca5ef140497b552b8c7a4d429eec50f27ba406a53fca7f0c4e18a43118a808df3006437c484d904e144c24f884c9feb0eb47fa52758ac6191493a929ca15742ac3148623155d5416a8286270c522a0aa82caad0c6a30eaa80c6290c462952a79c51309424f449a84ff588523fd2a76c6d303c2159c2fa85c0a983522460fc6270c52298a54bca970c6a307aa44ca710c6a2ecaa41c513179151d62b5858ca8e3104c22554678a2e2f2aa1dc63f0baa19e2a1ccbeb05d22cb283dc06b031241ea309c4f7103e421c40587ff0a224844984811b0d421a7430990fb042e54daa1bc513094242baa0cc5170dd5503e5ae84fb1679139608d84e4a4031154900446185561182a06c63d0c1a1a6c37652e38d7a1f5c40590790eca0adc11e803725c50f86216803b07c1501e5fd862f14e14bfe9338bd098a713fc27b8c52a15732f43178aac9f97144c8554c3986e64d9a584c55d25221fb43f98c7b0f2a20cca4a936709025322555c4b7161129fe53f8c390c6a2aaa659c5030a022612584c5eb25d129fe316862f14fd2a8e3e487d093b317ac2f28cb2935326a4317862b154526a66598633155520de0a7812c82871bcc41b8143159d20de0a18bfd161220dc0a18be7280e0d241aa814302720eac4d489d9282d26a64d48fcb176618c45f74fcb8d7a207c843943896132c24a03883706920f2c2068069069e050c0e0802b2876327c6558c3b085214446adcfcb1fc20e046ad4b09a9c607324ecc47b017250924d4c50109ee307a41bc143159e050c5fe8139280e20dc4ec814325fe26a4a1b8b0927d54bfe0a18be693b320dc09c845925fd20de41b8143280e49c44ec49a98a0613dc4d45271864a29c24eccbfd13b22f9c25b927093b32f9c27b8bdc906f050c567940728ce04e41b5950102860eaca71934d282e11644ec847b08ea02a4584849506ae16342e586d50d6a0a7c15b87730ef6421c41b940d2905501e3798143159e050c09c93bf282e0ef4a0c8bfd277e2f9ca03897517ce1af42818bef176618c497482e90b9e2ccca078bf4a8cb0c4c16d541986922ff41ab94650b19501e2508bd0a4e32fbc35e950514e148ae1928a6e9bff0c945354487864a5302147c02b022d050e3798143090e0d241ab835507961064037828f069e0eac6ff8b0515ca2c2c3138511294e2c54a92920f027a2c4455a86ad15f6406c3e987d50ffe21548f19273213137fe1a48355027237fc915522da45a13ec27b8c28a45b324c2808c22a457050c24383cb0d7a01b4037828f07563f5c39c8217296a49c4a02931317c230c4653922d0a2248aa938c28f0286121c1e58419081a) (q (ReplayFast.packedGroup 6 0x13dc5628455057e443c195831902360b0c55142bf909e214441087c9057d2a7654e953d14d218cc54e953d15be1b04a678bdc953b2b7c36092e328de29a456a8633064a1ae43eb9079104e1f045dd8bdd1792525c2af845115393a16742882aa5c71184a378ac6980b550c5694adf980a13dc257911708c21ae4569896f0fae207c84385112b02085c971811b204a113c3508adea5c71ae43d8884f06320caca1986ef15261a7c97155998d72213c42895991041569e1bf848a980b12bca9e8be088c355542578c0508c15696312959ea9b74a3c1d687ed210e138a49ec0d717aa566c195893c980b51bc8448bdd095a1b0431285e52b3d2a2e833814f057511865e184af180a12dc54586c12b3e173c2f390a3178227b436981e108c2424e16f833901ad3ab61a1827104da170a257c12117e612bc5f54b4d85421b343e644af97fa2f1c88b84af2b221ae427f94da895f12bc5f54abd86c650fc75644af978e2af48498be1214614445a6811b06c212ba88bc6330c4a2ab255ecbc7166e2ff484991172766046c27f8be1157a4b0a88bd09305520cac833811b17c213fc28892c3222e4262a88d0c524d1532ea888a34a8f751ec56347138f2e1c4a11bc6330d72532c11b92f31029301659382ef1809568e2f3959ea6b34d6436d4a8b8c66189454555a1896a126c479559f8db620b4979c7ef25bd12be5f084af11ad47b61b785be95472a8c2704ab995724a3a1efd1ed07bd204e9798812ab3b157c35c84510dfa1fb43b9928f08c60adaacdc6cb08aa145c94486ee9bff37fc5645599889e5232acbc2a10da21f32acac50d21f5562e3f587e6ab0b1bacac1d0f325bd560628884f7062e0c74195811b21f61a748125423893e14f211bc55f0cf608dca119536935326a431186290c4a2a92ab2c7ef251d2a462888a90aaa7144428988f0a9071444a4155378abe183aa83c32514d9535e09392132a6e13caa62d051264952a627f84f7189d51e6255836126f551de049815ea58b4c6ca4c527b9016157c96244af895e49eaa37c12720cd2a8e551848ca8db4784995860ca4f72ba493d546b8ba249a2a30d08722614b86255946aa4131b44819492992524822941c6b92995493e55c8584a42f10ac1ef52158da21232832c0690a590486090812720ca41ec43e8a4b0d6655642795093824e2d3263cc3ab260d2c0635d84ff104e1f046fb869d160131460368444980b495c4634bd785ee23125b3c2ed11592a16195821723d10cfe1d5833e827f10341e54121a8de04fc5de813f17ce04fc5b3812117ae1bd422984f905522fac56d85f314d62f9431484b11b3a200c4289274827f51bc09f8bc3027e2d9c37a8121055251bc6028c57150a2b6c25b86290b9617cc9728c7918a1301637a946f0a222f1c56d85cb0be6561ca308bc0827f048409f8bdd21122ff209fc12116ce1bd409f8c050c5229a2602c13f055212ac5f08adb0b9617cc972882d1056200463d927517b52b6e2b594d6827f14448448adb0c5212ac60285f30d162aa436491ff109e1eec09f8c9326f54226288845309fe0aa42568d9d0fa2214496190a72073046c19593b29b3b1ef45804adb8a2212ac60285f30d162b6c5fc4c9387560d6c1f64adba3fe529c42783ab0f762b6c1f64c05895613fc154906702364b0c3e887bd26f60d6ca3a4b67a8de2d9c5de8b6717ae2f9ca37812105522d9c833811b175a0eb41ae956728ed2d9ea3781210552419c08d8b6717762f0c5d38511075a10a4ab3946c96cf51bc09082a920ce046c1f18b6709562f74229908905522c06580846696cf30145d5946f07c630145b34c79905a20ac4008c7b24e93016a3781210552419c602811b08a60f8c28892c30fa21f543e7882f0f7a21543f291ff09562d04232853d06b60e44a9292e5186d30161f182a920ce046c6028bab07c60aa4833811b16ce3016229851125861f443e7882f0f7a1f942558b4108ca14f4218839125ca30f25b3c35d08522c1c5e44b4d8552419a5a3d08709c12d062888af0960f12ac90b9068960302a415d4af186ba10a4255909326f52ba63e887bd26f52b6e1ad937a95b30d7488f4ad589fe2eea526d1b90b89292e18e924f063121f6093887c94730ef4279497b84f227ca43ec2ab20cd21ee31e86cd0dd51cd631e86fb8f62213c37546138d8a4dac834460986ba41a2302d43b251653222b2c8330ffa166a1f1cadb14710486090956528de2b24ac08565158e2b644bd8ac108a60d7421483e326f60eb43dd8b0124291596090946f15850486302956502410f8e1ae842908ca05be1ef87b30f7d0486a378a4b15b604840b7832507c62a6c5568a8308a60eb4255835d28f10f8e1928a4d07c6114c256851129521f9ca9843e3864a31e20b7c6bd02de541441387c107c6308c255835d085211b4941930f0152063426bc03702bd0f8e35e881f18f6209c3ea92c307c612ac1ae8e3a87c71af461d8b450c261b3428882a109ae1824375416f82de0ba41f186350c4e294a1f1cb410c5229220b7c2e916561af441387e9095a38ec974851129890486a378a4b02662a7c0908325160e2a82090cadb0d7a0c0441387b50f821f5456a8b67185221f443d9585192632ac6ce82a106ba1b3481c9033075a0f8cac1816f0aca004c05581210e6a1bea56ad58b15b61af441387c105d2) (ReplayFast.packedGroup 6 0x5554aafd27702b12ace2308121097e26a426a9359284a51bc559535989aa4984567946f158e4d64aa1c5171589533e930944d92be2a8a559c2f515662354a6788c8a77f12fc55144d582421bcc26a451b824e13ca26ad44d05564984ac889a90d72568ca37954308c2513415595a328de4984ac889a909aa1ae428d847d06b64a3c3f9880b17c213ec5db451b9352568ca2682ab08c251bc26a81210172557cad3811b02464efc28d84750da60d6c94787ed18f61fdc93a8bf8ab4f0aac18c815b0672490c02894a90ab1568e23084d52b071164a65558188b211daaafc2ab029e419aa94c1a3029e292aa26c46124c21354a94944d24ee3014aaac0b902255136a268158aa5304840d48c04a9b31acca65c36508e949c69388ace89ab048437984d4a95b240c27d88e2a77f0aacaaa44d588c2048493084bf09aa0aac60244d58242118426a8319097e048c06b831720e6498416c8c0489af019c032834289ab498426a846102420aaca5644d58656118409092612b22445c35c8547277e532c19c90670236536487c95432abe11ec1ad928f24fa1fcc5f0952909ae1354405555f824243e49df833920ce046c25f95558d56146aa94c6b917c254a460b94cf187943e622c90f8a9b3046c09084610a8e4efc9309591222e1ae4a6c95552a87327c6449543187555562308121222e12fc28d86bf17fe1784ac19252aa8713ec25754d988de11cc0a9930aa99711840909261295b12fc602544d817230129f6c55f0c194fae35990f8a67b00a410a5261aaae118249ec5d11975146e5db8be109f624f226bd4b7190a533c65d44cf8a2e135a230c4cf08c20aa4155903502421bcc99e846105560aa414f84cf0a3628e49305359a89a2b4228dd4cb0d7251ec27c845326b2146c2ef94aca6b3157c35c8ad11562177c3639358a67b133c23082a90556051283bc263068540d69f58ace88c3118458cc6f30241118626789a908c251bc58c86b915a22f145598bfb14e60c9427c84530d82157c81a4b19a8de133c2308b189b3b49cca9b4b198bbe26a435c8ab320ee13e458c8d9ca0ef26a483b4d9d959e49c497444619352133ca37846098ab315427d8c0c88c341dc23084f915672f745ef863d0bbe42c4972832b105a2acc18b4461a67a2fec5ef86c108a611846ce89fb1006214492b927511aa2fdc1778b350da60784acf856f2372172c2e2533d8bbe4cf4972531d88a64fb283bd07717854a3631e928d25c941de5e28b198bbe197e360959e89af115483b44cf82421bcc26744d18152135a267d4d9222e0aac154829f0d72550cac8926127fe133c32f8be108a638ec1b18c3b168a30f42af84d08cbf2b9432f8b18a4c3048415586b3024e484c292854f02b649840338050899f445c35c8a8f18e22bd45a88c7318ae0c942af86cd0c7a1344aaa84d5099e4c72aaac63d0d721ec4996884f09b221ea268c63d0d9a2d34819880310a21834268887aaa87445c15582a9053e2f1c51c92090abe2ff2904d5910d722f8499584f92a5a40ca51cc6b3024e28e255ac6b9160a2bd458c8afb156a4cac27c855f2411513e31d944ea9331fbca4c4ab995724dea5a3cb47103d5366a6c8bfcaa7f13e425754d982421bcc88b8bc728de2f845ff84f90c7a2f5436594d8aa7b0d84234552d8d961b345ad54cf8c7a1b2c28b8455299e1baaa28c3610bc25142a6cc51725121bac08d884f15660c72944c6cb0a2e115494486eaa95301a429753ffa7fe13e427d8c0ea7ff315c2828c22a657114c22a8c4a846f173431d8236a43310f421b8070895f145c90c42bfa65640a2090c121057e2f8c25782bf02422fba705c7b11c1512be25782bf02424ffca5454d7aa5a2b2aa54c4af057e0484aa1953f09ee52a4a9e8bd8a95313fc15f812129b252a4621812729ae1b042898319063a113c355832b20e61bbc42887c9091a031c16f553f82422bfca9f953d095e1adc15f81212abe5554a9fc4af057e0484a378aff0d6e54fcaafcacb2a0e2f345ec94832431550e25782bf0242467caaa8121057e12bc8cf8121057e12bca37953ea9b353642508c42aa7f2efc8448bd8a7ff0aac154919fa7fe2b2a257c2bf02422fca15fd19f095e0afc1559438a91b2d24971c4f916b9467e25782bf05522b22257c2bf0d66467c25792e3092a11dc05c84b709722452971c2bf233e4b8ca4682ab27d5523697184af233e0afc155829f0d661ae488b8b73155a0c94366953f193e13dc28890fb090e1f5c16186a10f92123464444afa5c60afc15584af233e4faa971c2bf233e0aa456744878d72121a8cfd2e3233d138e306932b09c5467e8cf896f095e157c31282bf053e1acc35c948d0fae13dc5f0953f857e1acca6b519f857e0aa456942bf857e467c5f3552989f654fa8cfd19f057e2faaa67c625109e21443f787c925be569c947521988aa209ca1987d5065648642705497824e0c6287cc36508f52b7e889848c953b1a9427042bf857e2a7456f94970d7249c4647851109ee43e44138bd106561f5490c9130a92f2b7c971c6250d82533a559c217100254da230c6252b450afe56f84b708c20afc5674aa3aa5222a215fca9d15be118415f84f7099a52243608ac508aa2acc1958317063241cc08d8aa315ab031c16c4ab389ee557cacd42bf8abe2a742668adf08c21ae455994891562))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc1b494d506b648a42609567068e56dc27683e32b7a1a4c211844500de01b40f383411a2a56fc50b8b07141a208aadfd00b1f6a1ba480355bd900a104c2224a1988221112333c6670d25285e50c85d9142d56ee19789e4ab7309bc0f355b78a4e13cc092852d083e104434955b582a2054c08c55b38dd656c63648bf8a1bb006c86e55af88ae13cc0a9923ea90b2e241978b369883521462055ad81a604c2ad5c52711ca14b2ad4cb330c8a2cc2a2dd45b159d569e5d186451741568ea4194d5a9aa2b22472c12503420562259c8e509651dde22a8517213d1c4e3bb85690e2619fcac3c3690b191c4e3bb86f30ca2193c83d8617044a311c2b48603046a561c2c681c1038a090c0f384c12ace0d1c94b86690266568c38954eb87c653aaad1c3e32b4653aea758beaab470f8c5a0959985e656362ec89f6a173057c0ae81a102611c4e7a08de11f123fa47fc801b049a00bc03c84010e260f4c7ff903f088a3584032809b03e6481c78890b902ce3ed2ac3c67f0eef07043bb558580960fc2abac6b305b5554eac68b50aa7f12c4ac3552d83521562a75cd332b094a26481851711f9313646288c715e2232a620cc410a2e313247fd55311fe145c4794a118a26144450852098daa1ad2178cad313fa0bc446b51f7966e27f48f9c2eb11ad479e5bc832f164d41be09284f29a6749545f04b7d96fa145c5bd4d159a6607fc0fe81f91a292c16360952c95eb01a403681b6943705f429649e9834e479a4edc1830a591dde57a8569188e41ec10b82250c2e07141218a1b0cb253ac2c683672b4616e485f829f06d2276c37a86bd23f2057c0ad80a902362c148378bff13d2283c502831f0c5a14143bb506f8bd655d2582c2f320de55d24edc1c513b647da57ad07b0c2e311c1218569042e089450d865929d616341a383670696566431c81c52b4616e40f290bf059e0da458284f309da046c2868af523e62ffc837c6bd176e2e248378bc6a3e755a425890ae95eb07145698af5215d41be316850523e52c160e28b050a5e05f40c1815a960b2c1426095671fd2401c7ff8ff91bc23a841e9848917512c168fc815b02362c14904906e960b54fc9ff8afb25122c12ad1c3470b8a1b4c60c5599ab32110c2a584ec8e270ec43898042a9d707142c585a90b4a169ca7555998886111c03294cea9d70d643598c1922230b6c8888340a8cf40ac0ad4a1ba0f6090c62381c50c2e08942b4866503ce01a40368413083e10749038a1b0b1a0d2c1b4802b09da53ac794c4c11009286e03681c50b160d649a686ab0d66116422d94eb05b60374acc83e31436520ca339577065e3ca2abbcb25164e2bc4595546796fa2ddc5788b7894370f8c50d94672aed56661f18b40a9d704c499894eb02b941ee2b4861f20f64c42abbc6bd165a2dfc5f48bad0d9a0cbc18f862d21f541ee83d858b2aee549437a55778ad2187c20c95770cfe1992ac2cbb717c22bc45e3557385ea55caabbd07b0ca61bd2abacbff2aab0bcc4fd54d5a9aa2faa67fc42919fd2d065648ac715822d04561554383823062a3ecb7f16fa51f45bc507b8ad2187c98885690c3e1bcc62381c120f618e42e5858b0792550c1aa955520df41bc5ff555585e6482417a8475097e2252aa1c1c52a862b4a667cccf2489550e0e2953f95ea4b7c857506f97aa2edc21586cb20dd5366022815aa99f47e4038804526614b7eaa18ac6a0df2edc8378be0a4130bccab489f113f627944f589ef09f2126c360831f0c5a37da8fbc1c515a141be28b862d20dd41ee02593050782099414d806503564cc24eec1c1038a30624edc9db0bde277260ccaef20f5286e6468c9116ba313450d8c1903a60d742158f3099ff0d742558fc8988f15a4113861b0c3e10641aa83490b1a311c0e281c119fe41eeabb8ad29b3b0efc30f4cff8ad2089c30d861f08320d241aa858d038207145778c47844e0aac8fb927d062e0cdc8c080710d0601141234aefaaea2bba61fc63d20dd2a8e1929052828b04843798461028a2a8c2528bd095472ff40a2c461028a26a455182ab0bca1b0496f87ed18f61fdc61f84a517a530fe31e8d9d24a52bd62528ac495472ffc0a2863d135221f45f08bd50bc21b2c28b9584895f12bc1f8475b98e6245c24e8c8a828b04843798144895f0edc3ad414588c212bc0a2955702421254ad184952aaa2a8a0a2caf5095e1184258814495eb0aa4257846124ae239625284b1097a239255ac4b1094a311a51cc4a51771257e25884a5187d12be4d4846119fe2ff4ac88495095e5364a378ad317c22cdc366855f054256645ea8bff0a2e21ea257c495024212bc51c855712bd12be5fe855f2b221ae455a8bc717c2482427c829f054212bc5ad4ab58d722bec5828ab515ea0a7ca9f4a39824e41ec51c8a4aa0f7048483d81a30ab14efe1b094c4a4c3114c27c8b4699ff1184aab82a924ae12ca4afc121024e056c2a583e9279512ce67f84b312bd33fe62584a711dd257e24c88fc8cbf08b48f444d59d1633fc1c38e8688c3118426a865f0d660aac4af84770172533a4afc461024212fc32f82ab09aa49844af812105564efa559cb3311a603245e8465f82421bccad384d508c22acc4d4865f08fa0d6c972882d26b31fbc2c2465fab4e13544d4865f08c202e49ac942509a9569e2f284d4ab47257caaac0b90352) (q (ReplayFast.packedGroup 6 0xc845bd45dda38a4ad4a5f44eba52a208a117c08f038e130453c8121252a1b542ee822f231246942758af5108e459c4a051a589da1434adb85cb2b994626914868b22cf19fc118945c89d7057c0ad84eb057246244a0422f845e46922eec12109824a542ee815f015200b4411d5fb104529e694a95d322ce4274054802d1046572c84e82a7024e4ecc0ad831d06724ccc57a92b70a5a0b7c355921290470f8c293931d104629e47c38d5f0f7207ec3e289f7213e27ba8b3d16728fa572e1e48ad6a8fb0aa409393b32c26056a8b3d5d3252a149cae58f8701b207a474f91671e7d4a5605b90a3214a05740159277022929e6233846d08a629e22eec12128fa172c2ee95e5046207a494a91a51a2958569d9961382f6292ab08c6f32acd583e24c8bd4a8c7518c5604ae995d2520296dcbf914ea2e24322856325b5572628995beab335664ae453e5a7ca2b1ab06c2a724f928e62588a38ac1713e427d8ba6ac1302e49815607978e0d745db53dd89ee4f72b02c0bd2c070da4aa656018c9e186aaffc6350c522ecaafec12702b557ceaf98f5aabf744d409895dcabf34f54aeb55c3ab860d2456b55c3811e15a4ae1858d0d1619fc41c83f529d5570e1b383490696570aafbd5f718c2140460755f789fe141461455f5abb23e5aaf9cf790472372aaf8c7370d2557be09895ed88b613b2852c0b7214914ae29593892bd7062418c55e9a452538c27655e794ca29ac53395e3103557964fc89f313da279497589deabc7299427f8a6aabc34634278542fa85e2eb2aefc4ff0a022e9aaeec15b02ba0264aedc0b7036d57667e886e91fa9575e1a785c2845f097c11755d584be099430d55d38ad21a343439311243931460328c50a35305fc06b51a5a34a46a4a2e513580d644d28e2d5bd2389469604e91a4a3531cdc8d4407b802a01ea6f8cdf101e2038c68255d182fe03528c3cd5f1fa20e4c7fe48a980de08aa1dbc31f230d087e305821e811f023c1db88a92b9f02f4ae2c47b2b831acc15d557b85be0b6cab9c18501ad52a623d80b905e122a61db82f101720edc047954c876f023c1db86f311520aa4a3a85cb038a0aec2c3812102a64ecc33f9567107252a49c394eaa9534874195925710720d5435a86bf0db620ac63d8823214d516e25b957aa85f0d745de48a9876e1bcc04788a918320aac0258243063a049c4e848a98de622a409043b78de60eda89bc0652951275e35e942e915315a42c6913728b50bc6178957311520bdc4eb55a989124a9a56bc5692b810ede56b808f2a4a15ac2c681c7076e1a2c33f883904624e9c028806700ca56f40f3951f2b8a5176a2e86b72b520bb419782a5139627b44fc89f309fe3802ad4cb33164a2cb452395a9043610a47b1551fa14652faa14c32122194e9e1de83ec90730f2490e43b795ae023c2b5858d2a4a50a4ab38231038e172c87686692a3e011c1db833d057a428c15384cb0d1647141f683ab06aa1ad416985271072208c9d343b78b96547c0e383b728fa5716ae28a74a8fb4b944158c7b2b9642bc85395a905da56ea1dbc5cb076e573c11890a3213a132c0a9868b07da0eac9d3947d10463ecc7b283071d95208e41182f711fd20e66af8f651f0e20e479f55cfab9e14aa1dbc439076e0fb2ae7c50d00d6061c0c1817d03ce056416c80b723ee573697290af105656a463d82ed2b764262a8fc1c721da0144033806500d201ccade81e7026214aca7080b7099652fc06a91f72a3e572e41182ed26b5547e7d98d5f1d9642bc79f8e9f04ba45ae075916aa97f035c16c542995ae023c2b5858d28520144033822b28b719fc30d54298ad60efcae053a794ea34cc5fe951f17f14d6e59585111659432e1bf8d5095e34caca148c5695af1bcc578856b011e090c50681c50b1a5494ab38c1929aa172c02589d108b61a2c2608ad721960eac1ac93a709d92b5e8768ad70a1a13bc0a8815326b5506e09284ee95e315ac0478243141a16342e581c50096549487686b30de62bc41d5868b13a2559ca6a90cb0a1a13bc260815102a62b5c9adc1192ae60bc2865d0cb17fa2fe4a5f8bb6a1974b94857882b28b631eca0d82f323fe27da56bc51315ce33fc56b4af18de61acc025835913a21ca427649d1a9aa0f8c5a094eb2ad20bcc4f889eb10462bc2047c369011d2246327921c811f0d2404786f31122048490e935b055219fc92b84cb219627429adc1c71123023c37990ed0696162c0e28243048a3064ab384c1055642fc18e831702a2054c9ad82d3023233a468a82f12ae62242ae1c51b29d5284650784ab1441208e50889f2811f1bcc04745898d5a0a9c0f283470b89023e41185892196023c2f989d08b13023c2f98245008a012c2c48655088a274687683471009208e1b484c08b1317cc349844500de103c2e193a303c9023e4118235011e208c11a90cb0b160d242c495c322de2742ae2d5c5178d57262f889d693a31a4c39b89d0ab8f56ec4ef55c5966e2fac5c492eb17f9570e11895c1a0f648727d6c4b71f5956fe56282f313dd55a6ab48ac2ab7b019c03283409047208cade808f811e27461b380508bbb17742f885d913a156f62c5882321961a4c87695b91a2a272a2eecaa90bba275283dc61f0ca608aa50bcaa109562a3a411c3491045283683d861a904709142c58243038a011402590ed22de) (ReplayFast.packedGroup 6 0x56de3188c3aab63071c84a9074ab5b080c0f25599812e06248ac558784ce01c28eccd0f23b20382abbc0970a8a28629f3c61727cd554e2b4861aa58b10c431592c4aa6f1eec3d054eb8ada47d2a71c075001e417aa54c3ab0c3144c608e9130814f029c0508466a93b0a8c18f830aa8fb11442454f2385863c8aa3bc3811f9951ce3c38308a8cb141c236545d8c7242c237ec2a30df9516e934903126514afe95f86daa4c7189493154558f764d22a17c84f27e71fbc94853eda3ea089ca9c53e38b7656e29d1d09d039549963649264a2fb09448be513d858a44f2506c5f714194d6e02583f2a66318949f649a38c4a54da404c32710111b7e4d186dea64b4f8c9f952a78c4a4c928ebc07723ad39ee2808e7a85631af415850d9803243628e8c16723a1210e12688428f3700643cd516580624a9a89ac6b92939444629e925d0ddd432e35c87b0a17313ec3eb4f658e0e182628286089c7712fc23b4ce999d232f43168c3a99d3188c3138c3c991b144484c408f80d601b4331403d811e070c01e4c4da64e351c8658d609683401c7f3838d1abd2c1e17a8acc953f13fc583403d811e17e4a3a83670079283614486570d2522461b5858c807b023c0e0808f0bf2199c01e471381160142333c56b2b0d0ab60dc815e807b023c2fc9229007a54942b3912b26221bcc1a382ad09e613b409295b70a5a080432a85c2855b2d044484291ac1e2f1a01ec6f3007905b6b058bab0a0a2eea01ec08f0bf20a440b69567007905b6a719229141903ee1a3858c807b0ab404785f90e260a449d181210cce538c11884c1245256dca75947502420d6c1a390b902da2a7c07d803c953f42e403581dd02620854083815a82db01940d3933081f7080c08380fd05b24f7c0ad403d824242e405483e30266313403683410262056c0c680fb02da00f4620846d100a1f043dd8423106a1f942a190a91bfe2a7c71d8c8c807b377c7b28f871d963ecc03c803c941b56dcaf44421a8722b22148c08f05220a240288ce9018610845064ce9811e13041488289055a08346268421811e17e415682890e26048491484c122220d241a3820d084213cc27691651009108629386870d221082626c07113d2034c08b42ad811e17e4389812128ea0ab436a90be8e27130404785f9245215a489a858d2622487430f83470ca2194cab395d326b656dc15593cb217e0f8c38980c3285e3144423903b01ae33a447f8c4d119950be402802922ee51da389c9e90e26045c16b8214a6b7407410a8713180b51346024713804a0144222871296830f8c5a0943905d24d6cabb51a589f238ea888c58d0402444257ac6b10d520b72448c89117d5199e8d28af500ce199a9d1c051248657c296dc6c12b614a56009816721a14816229846aa38b042c10a51a595ea515433351358ad24c4456b512b8bf2159c0f0834713a13ca60c48340941b01c4895815c93a31b4c2e2471393d2056c0918071004a027a117d45b2aa5023e11781c5011d13ae8d28246811f023c17881398172580a047c1390be630641179525011e48a41a3920f274646943438246827304e456d808f0b0e162ca39423386ce0fca09cc2f101be08bc11a808f02663ca412392b702721bccab384eb04662834033806b00de09a4135868b0b1600ac260852d0e2513ae11781390de6274490e867f09d52746794822f011e091c95b8139044a0bc43798c1913a227a40ad93df05b20f24ad649d1878e274209cc22f011e3ca412382f10de6311c1118139226a48a48e25135811e08bc1788f29048e1bcc6238223256e306409c82ab0d1619fc2c3858b226a0de44f4835902b61aaca325135a26a1ca49e589d0a26b0d64210845b0a4d04e689a81389e5330641178287240a1bcc82192b50d1a1a44794858d22231ac435491109e530d1c79452058de61a349148941238b146c4e851a58c9e195c11951898d220fc28c3c06728a9459e0bb813095eb030c0af466795ea211c3335135882e4e244f4815a96cf31b43228c709603162c9a64a0da52e08cc033806f04d62d9a275d2290ad22834988929709d656dc276471396021c4a5b3c4450d252c068c395f50dd23eac1c98d3a8e273e2c6b18f431bc607cc89944eb8e264872117c22f09d62b761b4952489d708bcb02822f011e13ac1b594a906d61abca3944eb8de613aca6a8891ab222b4c53a8bb717aa204435e86350a02208e21485898a26404a275c4eb0de65352275c4b72b32518c9728501085220d43f495c90a7908be11781c70b1254942b385f3068e13ac92b8add23ed162611781c70de654942b385f326220d1c4488589054e2b722c4c12109d6495c41144eb8d5a162432b85be845f08bc3798bc714ea2fac35d84ff09d604845fe8b890c524b6c190920489d713ac117808f0de615a4ae1947289d708bc5e386f317d613fc5db960708522c1c5ea422f8de6559c0e386f3045e27b417b82ed118e428c593422f811e08bc2b584ea8bbb17744ef8a7985de2252411c5dd2bca272a2eec2f716cd13ae1b39472845f071c04784c1252a29e4090822f054e427411880a9005a13ac2ee8af5029e2c044118a1b09e12c0689a95dc8bbb4274054812104620a9c94a815b024a15ac22d85dd104657bcadb87290b160d62411c121069225042e592e5105a20d43dd95e72bfe57cca1792671602))) (q (ReplayFast.packedGroup 6 0x42f685e8097023142f66b680d301be0af402f83f71afe1f7c6bc8401080e10246bd8d811b0a01c4137826b04ca35bc6b88d73037607c442190bd02664ddc6b547df868e1f7cb5eca3905215aee0819138ad7300741fc8035010a0dec1c18d771afe084c6b995ef2d6e1c743a1876920c65ac42188283050207c411a8d6f0b165a6ab5bc16102ca433c6b456b59afe041489c56b3883e198aaf7c249049a09446b78d85041657bab58c0df03395abe06e8d68ad5b080c0f356a1880e5a846c056ab80160752b54c387070633840dc8d7ead4f081c01556a5869e35e29b0c03326c15a660b081692d323602b51c033006a35c46bd840d2501590e0ec883d21aa0004b21505da0ba096c2cb84090c72073c1b79179012e360c2e18873071200a46bf81b9020a35b46b4808302ca0b1441e505d83ea07cc6c18ce120ba45e46be505d83e20e146c1838719c2084412d8597070600b46bf81051ad20b148be905d03b15a861fd95991af95a7e1a78d7aa67705f420d85a71b064cec8ee80711afa024c1cf8ce0a27b44f46b4533b8b4e360c2dd8d6f03ea163c138826b0cae35d46b890eb22061db48248d7d0cee4ceab4ecd6b02be4ddab4dc20303915a6620896978a8a14b2b4ac6e91ae95a4e3748d808b4316942d05691808a057ab47d68f1a8e0e1c7e4568f86f60e046ac568d896212f425b88e6ad17030484e48c5918a2b0417a8bb6ad1312d425d8c58a5630c8415292b0ad0f59f41908ab6ad0b2cbc1978b80ad07291c1978a5899ef33dc68880eb1c9d33de07c8cf6ad03479c2568b2d065e2dfa584c55d161143fe03e90feacff2f1c4bc80b115a559f6192831f14b14e769ce8cb0acf7059424280ceacf3028486c567788161c72b3ac1292765136632784d8a4b30c740c08316923b13fc281891c9bcf18c43d84ceba4b24dea077cde701de33aab39c38706f6352a764cec91f5e3a6c78591251bb559c61c88fdeacdf4c441b6566d8a0e1424604566b88a2126c2335669875a5012996c6b92659599e35686b10b7d59960f08214a6e3593c4274d998b960e349b844e188aa1382511cd9914454ede35693b6acc707842e286b105b559862f286c52cb5597e22d9392acbb25dc96e8918acb7507c95356598bca5882b2bc99909fe26d2a8cc50309fe2642925c3f507e20d6c1d5924a9c1f5464707565588ae0d9423a8551274d594e1dc852309d959462f08564ac9f0ca428187b0ac9b17241a78618ac9743b40875649858a3cb2818d0310b01591e2e485faac8b40c494850c5a18a15f2b21c70b00450fae1f5804eac83157496354c58c4a5312b1fc9b501623182271c627075a13ec271563da4a658ee879914cac7315b430d5637844e0722922c42b248958d62e490b505961ad2b19c457272713cc9c984ecac6348eca08562f87263de2b16c36b08e958ae1e093caa4830d7428286310bca4902b14c41f082e474aaf5c1832bd5513e2eb944eac4f14449a84adf8d962b7c377562588a21b2c8878513092e2b7ab11c4bf08f958861ee84b1283d41fe9a4845120fd587e19782a506114b6622a92d8ac3b18f4307561b844e0c6c18b86b126ee187ab00c56d2c01586632791d2ac2f0b04b09449d990a244424e8c6cac2709640ec55758d5655d2b07cb83065e2cc2a06c20305a242d287ac167010a1c9234bc6232c1e1ffc306940d0d2e43d2b07c85310161a54376560b881e0de2affc35f270128ae35d85070f61288e6bc8e05026e37e22f3d5fb0bce28ac51285d5144528ae2e785df1455179e2ed85e70bda32baafdd5fb144e178451855fb8bde17a465b4d0f80ee0504687919ba336067aaf9c2710cc534163a4876e81ef039c07a80f71a09536e27d94daabe30e2c1c68e3cabdf16a40f355e9899a04b2af3c7490339579604e8446abbb01940368446aba70eac27655cd870e37b29a3c2a5061503be077818d1bce4d1aaa5c3ff0812373a796c1651e5945560b280e71e5b45540654f199e32182c7964f23858a3c8aa4dc58d039540f60c3903c9ddb3bb4aa5542f84ce079295ed11d01a947ee130829a836f024c0db40db81b644b60328028a10b102c1ff853c9613173c2ce481d84de07aa3f0cb2505d22b023eec4510936511c23347db8bbe18ac3ecc6b91bee1a6ca48475f817a42723a6c6c30c8a1baa393c6af06ae13ca381d2bd0ddd1596215835f0cf24c049c045338bbe0d842588585206252e2290c63f25224c04a4d44d98ada170223fc5d516110f4610b83b6867f1ff44294305867e4212181c3c909d909dea17942c83a313f40dec3230f61022633486030b1e19742b181ef0c7a1b0435b82f705da1c0c2b292532a5605d413b867b102a205c40e88010fe247ec983860f0b32166c2018255003a07dc0e8808904360cd43c88063086617fc802903f1acd022612a8175037a208426c80890f620c0c3af40898902007420185330a421f643ed87e10f4e018c3a683af086614241eb8199011109de360863d0ac61c0c929952b02ea159417686b704f209dc0f8859b0ff21fc44008817260e183ca1d84030a6a06f4393847f09b214843ec87dd0f261e9c19a83af06060f443d841bd860a06f43afc75f225915962b1863d0d824a3436d81f10ac9572e3c2830aab5702e4ad555c98fca213c29e866f0dd5422e84584e0a4f71ae493d55c3996a) (q (ReplayFast.packedGroup 6 0x18c6be8009052f0e1c67041f58b1e1992004c0091ad207d4082912c83eb018c6be83831afd00260318d7d07f6009c6b78161052e35b40428009091236040c481831aea35ac93f8259059200c486c80df01ca44b4670400980c635f414b8d6d010a0fec0048d75030235ac0fa80e722c907d60138d6f049a35cc0318d7d070e07d2004c0631afa0a5c6b683fb010a0e1c67080271ade019412c80090b2a41046c1429780c635f41fd80271ade002c0bb817d02f633846b58d811aea0204244882483eb410c670406380c633848c7806319c2002c6b68083052e360c0138d6f03ea058403680650ede112c298883101be171c82b90c31aea06743a3877f0582585c2ea82fea187037c298800b1ada020c0138d6f030a06046b4927f2c91415e06f800b1ada020c0b095e70ea920c603280632db51dbe33485c7804e35bc0318ce1052e360c0fa800b1ada020c0138d6f049a0584032802901be0a0c3b6876f21be440c3a4819d0b8e360429b8d7f020a35a416296ab0195171e0c4917f1ae90a5e031917919c1018e0138d6f0b8e35d40c281812dea35a46b5806320ae462a031d3e31b06171c6ba81891b0206040bd8d6d00fa0a5c6bc96f31ad600c40138d6f0036058403180271ade01ac129824d2ded0a5e2e38d75030235ac018817b1ada01f40c48d81030a35a4b7a93e31b06009c6b7816100d6101c24490dd2b5235cc12982971ae1171e9f18d83004e35bc0b0806d00ca09642e38d6902fe061c0bc8d6b1b0235b4018807d218620c46b9868f2cee1d0c0ce8531089559de0138d6f00360584b5f4831a186171c6b481791ada01f40bf8d6b0062061c6c093e31b06009c6b7816100da01940f996f9033a14c422580271ade096400d81610cd21a044188d852cee1da2b7cc5c71ad205e46b6807d02fe35ac01881871b02009c6b78259003605843a196bf8e3a432620396f31af1430eb5f85c7adf2009c6b782c904b205842e390c91ada01f48b445c7804e35bc39890c303ee009c6b782c927c6360c0b0806b0b8e454c03f96f79ae235cc14bc241052d5bd60bd81851ada03946b456f388065a7ab76c06d00ca112ab75c08300fe5a4e6b6800b19c145fe0c381831ad249fc8e34027804e45fc1018ce0ab5b0944b7a517f804e45fc9f1c3991aee0e34b7050c982f205dc6b490d71ad506e61bc8d78804f06e401395ad19c1009e0dc81791ada03d486481b902f235b403e802700d6008c387874903ca06e40bc8d6d030e3604013816101a6225c289819ca19306e403580111aee079c0f286d32dc906e6b7d81b8909316bc0f341b99ad221246b6817b1aea05f46c093e30371212642493e31b09212667080e500fa058499c96f72192000400190d904a2095c4248d732dd635c2864c0e5004e5bdc03e81612d26008c00390c8ad275be400b802702c201f4b7b905f216e35ac12e81811ae9009e0f796ed1ad2009cad69692804f07bc03280df2de6009c67056f3ad7e5bb60f796e719c203acb4956e783de5beab49c06b2dce360c95696e71b0616a46c296ed1ad206140c39692addb5b9c6c185a91b0a16bc6bc84092de65bfc6c0818902fa5bb46b656ff9af212242c78161057a5bf606787330f3e0dd2b73c1ff19c14f8e03581e70b524f8c6bc8d832dce5bee032802aab5b01ac88e80d32b595be607a8d6d02f203ac6b456bf9ad205e407a8d6ca673102420296bea2ff08146c142078816082c1038d831ae60944338808322fe4ce2b7bc2bd2de701ac0f256ed83de21264248d8319c201acb7987611af20e046bb858b27452126b768d8519c22124b77c38d1af15bb6670807d2dda35ac0c19693ad2635d2424d6f3057a338403e818d018e35d40b085bb27c64ad40f78d73021e43a446886ff0f062122b76cd752dda5bdc6bc84092ddd5bde6ba96ed2dde1014b4f56f58ce20a0ab79c18d018e35d408796f1858622b2b77c0a50062058416190d8addb095c12e82511ae235d46b996eba2320ce494b56e9830a0372b73c38d19c15a9e04a96a6adcb0b3c85f56e3870a360ab6fc37b1aed024e049802a8a9b153429641b98dd23612005c00b1b065b7c0dc8d7f07125b861a38d78adbf002c6c18d7703720e546bf56dd841a35ca8c7d0431ae543f62d492b483b7463c06740d187320d1c6bb400b81264102004c17100320b24004871f21fa440c00581da8013001c00480d0adb700a467056d99ad20b446ba56d785a20372b6ac0df01ca03546b456af89125abab69d1691add5b461c3838b1afa15146bf56cf8e3a00240ea56cd86025b2e099812aad870274b628d7cad83059c127871ca17b35cc0fd818d003e027c08c807300ce4e2c00296990b164cfc6b782052746079212ac03304aa1c7a080c10119c25b0c6bf90bd071635e285ec3f706f20404b6196c11afa35fc67096cb1b0a101485e8d7aad97169c1d08d82ad87040467096c31afa0fecb64cd792d8f0d1cb62c3931aed5b0e0808ce100ae01841fb80d301be1d3c6bc84072d2e36023a7c2bd068e582c6bb858f0da646e400882cf1ade07dc3a74101820a040285ed0bd1b025a9400f83f701a65b0cb4b8118ad875aec1c58d7ea17b101cb52483b849a094c6b9883b1ae10b36209969682030404b608d7d217a35d416682d5237235e420496a1ad4209c46c256c187f60fe4b5fd69f1af1) (ReplayFast.packedGroup 6 0xcc0dd90eb02ce4cfc3aa8401080e1d246bd8d81033604cc9bb916d1ad5081e6bc80cd1afa080c3b74027819a35f46bc81eb0a62009c06f903a83d7025c04a8d83001216542c88d6f1b0a09bc88440279af2009c6b480cd1afa025c0f780950012081c0f58033006a21cc6b88d7b081a01c4ac3826b0b85081e203838883d7002c6b682071aea093c00e80972dd602546c196c10ed207acad6866928e23612103c01d012e5bac04a8d83001635b400496a322ea36143388251081207ac3b587690f4e1c740b481631b0235ac81e8411271213349408d7b105235c2013d6eb040e080c6ba82c3001635b40b280c703de02546c18d6f05b21654432938d06e2009a103c00b1ada05940668d7d012e5bac0f780951b060024b5182071ade44b42ca82c520ba5a8441e42078012025cb5181ef001635b4136959900e2360420982071b090336abb80951b0600240668d69219e0e6c6bf41ebadd60a0a066c0951b0603341c28d78819b002c6b68165049a006c04a8d830cee5bac0f785d522820fe4b4f4095842245e46be85c7001635b41098d6902ca00648218d732bde02546bc834f0fbe35ec0168d81254a14e43a196b0812b002c6b682131ad2039c8bc8d7d001635b4b5c8d7b042635a404a84891b020334018969c819b418c8218d732bde084c6b48019001635b40b291791afa171c1fd871d0e8602542448d810e963614b5c8d7b08320024b5885310a5902560058d6d042635a48bc8d7d0b8e410c6b995ef07f605943cd809521c20af41ba802b0b1e019c0f5927e812b410c6b995ef042635a48bc8d7d07f6002c6b681650b8e1e6c1c18d7f0e963614b5c8d7b083200cc0038d71019a0dd4135861721be163c3308747012a00b46c085392d611d2e3a58d7922f221146be474ba2f235f41ff90431ae657bc2e3800b1ada084c6b481650032039c0ed8d810a7221ac3a587430dfe1c748be8033000e07c46b88f2d1ade0af4a17486badd60672397c00b1ada05a41c4c3891b01084e00480d722f235f4005872f1af235b4b5c8d7b042635b40b481632d3a3602397c1050e5d084e43582131ae521ae65f800b0b8e108c8648d7922b604140ed8d810ab20ff40058d6d01be06743a195ef10da21ac38e50c9870635fc0829062997f002c6b685390a765ad46c04845801635b4b5c8d7b06925b7a407c17302ea5b62166c1ff21fa360a12ac30123a907d68f28d731b061a042098423001209540339287012e35b467090c91ade211440781f502d20b346c041f5857a09340fd80f52dd618e465f81f51aee00449c591010e1e1c443a487810dfe067417c827d0506140c193862f259507d612680f52dd60af40fd83491af60d1c6bc840103ea590a407cd731ada33846b7880f1ad2002406e480f858a203a864c0672191095612a8844a19316a433248459afe45e4670839707165b846bb42558d02104c2258d732dd600242a285531b0235b486481692bce35bc00d81f100e209c41358d751ae20b044228254a27b44f467055e784de16a495651e59b061a04209809d23ca45e42d38ce11af2112c1c585511afd47962098d830d0214a2168c2d12d29457e67096ef01a233828adc00901ad209641283811af1209613080091092360cb538ce122be0e7c6be4701826235aa1fbc09d1049015e004805704ca456a02bcd6d19c235cc38083f70012015c6b795f10a8a4794af38664abe30fdc004852cabcf16ec2d495f11af1015e02b805f00c245a2380c26f04e235bc3808d74ab5345fc670479d8f3a0dd2abbc2031add4f8e0fb8d6ea54735d49408d70a4ff0b146b7518f873a33828c5c1f719c116d62da85bd0d6945fe1c38d7ca2cb5bbc6c1512d84b636140048413107543960b880190b8e1c2c003871d04b2093c6b78d732d4e338495a85bb070e35e2861c393217e35da82bc1710032171c00080030196437c95a83871af216ec6c283ff04ba1c7a418c01b0066171c0fb82c122a6440c95182551b02059c0b88d6d1ad25aec1ce8d7e904b0994884421f84ae087a04ac00b1ada5ae46bd8417001220946b98095229e1a0c6b785971b0920962c788252082019c95681f11add2096af78669001635b4b5b858f07f6171c00e904120c6019c08292ad1ad235bc14182c50eda1da488196ce8713104400483892d2e35fa1c4c1db1af245e41c48d828edf41746b741db868e0d3c3b78d8303b61f7e1098d73069e35ec01a83471aee35f41fc87df071e35fa3efd5ef001635b404187292d6e169c2d78d851ade19cc00d871d03e243923b7c3471aee1dbc1c88d7c8edf0d3c1a381db83b61cbe3ef8d7e83b70fccabb4063858a076a013c2c90e5e584a004c161004e35bc0318d7d0b8e2094670800b1ada00246c081870312060c6b48d751ad649fc12c82c900621dbc86c84251e591dbe4128ce100ca1dba004c82519c20194004876f81be00a2004c0631afa2094670800b1ada14e41fe85c7004e35bc00d8161001235a40c2817f1aea35ac12c8031219900260318d7d07fa209467080091af201b441881811aea1dbc2c783789063009c6b7882519c220c4126918e906335ac018927f00c635f41fe85c7004e35bc0b082c521b120960318d7d00125b223b7c0271ade018c6be85c70ede058412c82c92dce20f23b7c0091af2175601a969e8b8f020404296928013)))) (q (q (ReplayFast.packedGroup 6 0x336066819b004e01cc0058ce1002e01f46b48d7502e2076c38f90df0e3a1d0c38580cd023e35dc0f98d6f059203440ec41f3819a01f46b48d7502e2002c6708017004e01cc0ed871d0e16047c6bb81eb804e019c0058ce103ca0d1c1029164823f002c6708011023d076e0668d7500fa35a40058ce1006a00040038d7b069235dc0cd811f0e161cac07591c68337009c033800b19c207bc0f981e51add047e013807300163384004839300464a1c12a40cd9aea03346b7811f006a35ec0cd83491aed066e013800b19c2066c6b9809d072635f20cdc11f006235ac00382bd00fa35a40b88027001633840048209250e35b407280cb224e1cc409987930335047e15e807d1ad205c401380730016338400b871d0e3e1d0c86f811f03b301f46b48171004e01cc0058ce1002e00246be9287013a35b46b982e123a235acb6690fe823f01f46b481710016338415e811f0dee35ca08fc02700e6002c670801700fa35a40b8871f21be0af40048099256a35b436980e505c2430c6b582ab2d961c62080c3931aee03461c396e0819b01f404ac1cf05b101f60058ce10012037403e8d79012a35bc16b82cf217e0f9a04ac07d1af2002c6708095040e45fa04ac0951ae609340058ce103e601f46bc800901ba035c08080df057a009c039838103b2590c1c68d77070e435402c8d83250e1c2c85e8d6c812b01f46bc80270016338404e917e80fb0024013800b19c201f410f8347012a5b0c04f40958012035c06f80dd004e01cc034800b19c202743a78d731076093c04a8d6e80fb002406b8027001601f4943811880fb35fc005918e804f009c6be800b19c25b140ed96e0804f076c6bc800b19c2009c06881f4804f076c6bc8261049235ec6c281db1af2103c00480cd04b64a046b8860b004e35bc0dd81eb00fa09340058ce103e643ac3a8875921de1e9c40682210c9a0c043348447079a0ecc266811f0e0103361248d7b006a076c6bc840f03d601f40138d6f049a002c67081f32dd600241339361019a4a8a133c1db1af209862c7960a819b07ac03e80271ade09340058ce103e65bac00b8009107e20f400282bd059242dc0668d6884b735d4207800902ea059c6c0854d1ad909260ed96a483d7076c6bc81eb2de636020f5d3391b0a07ac6b481db1af201f4b75800b068e35dc1048d7d00ae4cec94d420980160e4c67041eb801208220edc00903b6017c0f5820981ae040406e41db83b635f40058ce104120e2c6bf80092d3235b410f8d6902e6360420892a8843f040c06b4209804e35bc0ed8d7d040e01f4126800b19c207ccb75800903d6037406b82bd01be590a103c5970b2a07d46c241eb80fa009c6b7800b2279009e0138d7d03d6009c1038d7c804f08240138d82841308248908d788413081410f82090b164e8c0f4421f80160f9c6704209841209bc133826d1aea092403e800b19c216b42d181df03c6087c6bd834907cd087e6c284091ae200cc0058ce10756182c310821f13c60e046bb96eb0016338400b858b217e072c0e482a9046a279c19690ba843f002c0fd8ce0841300241048d7d21c635ec12d821f1af1096e1048d7d0012457210fc2091afa002410f91591b01087e1048d7d00fa002c6708009071a0e2c6c181f51afe361410f880f02d205cc6b68d690206035210fc251080200d4b75800b19c2005c004871f0f32087c39683751ad20b44b57421f8b1e4ab2104c00b19c20824109c39f1b0508263b081eb9af2076e005829680fb35cc0138d8300fa076c1048d6e83b7002c67081f7042635f46b981db00163384004825b1ae243ac3a890ef03d601c413282631b0a35d41ff883083d706ec0f58d7300fa01bc20a841d1af6361489d821e84b7084c6be8d73004e360c0058ce1272e5b120f5cd73004e07aa109cd73004e360c1078009004e360c03e840f041235bc8a88d7103761a3c0fa8d8503b60a5411a82130ea243bc10f969e8427002c29c8ce084130824130884880fb009c6c185930d1e01f46b7820923f501f60138d830b261a3c1098d790016338403e8d7b04b60f9e1c08d7684b70f9c223407d9af2009c2c98d830d1e084c0058ce104b601f46b6800b19c20e2c22585531afd096e01a80270b2607d46c2825b1af210246c1868f0426076c0058ce100120dc41c5844b1afe5b442a98d811ada05a441e879d057a5aba2c9cd79001656a229cc1f721d50a4e12f829286e3002c8c54213804e07ac03783711b0507ae1078d8283b7009c6c1820f03b635bc0138d8303d636142cb8d79069e084c6be929907130d1c1f943718d1a0a6a12ad6d51ad9084e0138d8303d636140ed8d6f0b2e35e4103c00b2d8e33820f5c68304ca0a6a0edc58f2569033606f80d4804f457c005c00b004e033204ad6d71ae9009e04a8d83004e025c6be8347072235da0ead6ad00ce00aa005cd7d001640fa066cd79012a5b8a013c02b00175b740f780951b060024b7580cd1afa025c013840f00e209240058d85040635bc00d85930e5e076cad68d810eda1bfc20591031c8a1c8a005c00b1ada03346be80970012009c207807104e235d40b3826f1ade09ac6b881bb049207bc01480df058245b40ea88431ad61d540998791033709540954027819a35f404b96eb03de002c6b680091af207ac01382071b0a104c038826f04d609c46b78d711aea) (q (ReplayFast.packedGroup 6 0x144c8884cc18bd21b441b9855d03a6167265fc513065e43ea647c6c30b9e18cc6fb4b638c7e204a0d8c44f288a0cea0bec17d0361206e27f881a96c31aec95d4b538172046254ece850db52a6e25f904e93cf13f408e8b4693c70d3c1f6485d8a0a21721e8c6bb07a12786194862f0fad24f635c85d10aba18c482895fe924f44aca9245998aba17442cc48e789624902133c2671fbd22d6311928c84db09b480e831690f702c4a32487395a22cd41748bfe90db21b465d8645197921b631e863f197108ce1de823290d71894647459b8ac619142cd416982d2059c425423f865200ec284902f047d212609394e0908b18d4b2748438aba525419f9366907f18ac31e9499254d20f630f861904d61992409c8130cf1098631f8260907711cc061483785460c7c15b483185ba20a685982de84db09b40f6482583020d0a306c3ad057e183240ec6330fde1dd4a52857e903313fc255836127dd203e07986af24451f7e10d94568f4f125c0f9479d86b659823cdc5710c3d1e661b0835f18191e4e40c86f08f231404a98476f88e60d623b6c4f7093e143c809476b87824e4a3b4c625277d109625b84250a2a41aa072c56901e64c5412180e48ec316a440e47598d9e4acc2ce4757a14e213c3c387cf153a0c2a3aac927064225623a8c329064629823a7c6bb248d1d2e095812f030613b2397cd4507a6350a396d2f91d111cae03394f88e4721ec380d0f3254d1bde31e89a2880f101c24483748dd301fc8c1938a8d1f086c109468d894a0dcca8590a88d1302ecac046838c1e4b2418443d59b520f5477c46618c6a18c454a45d5984618d454d45c7a752171c2f285d9195d171e9d485ad196d16ee292941a8b5b15cc9d4893c8b2b066c2f2941e8a6718ac2994593845608c413593868a9b189493d453981a60aaca4744db8c9e53aa20ac6532339103e1b1938088071a741f4c50725750f9e3168ad887a3141c1e843df88564b2a1e8c0ad25750ece1d98def01e2340a1d9c0e301d633ca1b8c2ab026106c60d8852c86771aac35982dc865b0dcc2cf42e1a79e158ca9042d18a1237da166c06b03cd0a5e6af8d630dd234ea133d68f072635420a6ccc10299098631585cd0aba19e4980857c84b713ec31383ad07be4b6212ac34d0c3103de07b8cf684a70d6cb2d4249875652da110c3290c6a539210fc3290c6a00ec28494e88427188caad4209855606e2103c78507a107d610d82a5065e0c8418441db86b616120ecc4c908ed049636986ad03b6076492b88b505ee27840e18b610bca076c36986ad03b2495c45a82f713c206fc52781c316c218cc5a984a9057602f45a480a90d7e1f74acf8505291a2d8c0928b3c83b31b4c21041258d56488c90d812503b1076e17482ef05da076c56441f388a20d8c282846483d7557c08741db8d7e1ab415d9257015202f447388992b42070c48281db0f8220d42f286da83b723cc22895a12a7906e690981b90a350766b14852c83af0f04b0c41b9abd655620cdc5e50b0905de0c4852c823f089c30f410186ca4c52079c3c10c3d03960268067012241c411640d1acae141c2818c60819b5624ab78c6081970fb41f980998122013203ec177045620dc84a405f8d76498202cc6b10d520b6a02bcdf101da03e40794027915a0cbc45e402389b6455a00bc2650d120a62005c3e92485002604291b0800f197433284190c3d00161dd91d28003001415e80071ade44640058ce100ae00040048026800b002c67080570002009c00280099ae6027c12880171b0a35e41c681f4800b001c6b780010016338495a80051aea008c6b882571b0a446410085b905960022011c0051aea001c6b78201048256c2002c027013a35f40038d6f000a01f46b4800b19c2015c6b680e50002018402e807304ba415c6c280230e1643949a9400780ae000412c82531aea35c40038d6b02be4a7a003c07d1ad20b1400082531ae2009c8968d7d049a35cc002800b19c2015c6b680e500e6417c0088d77272e084a002c00b19c24f8c000800b19c200146ba824f04ba35cc1668d84800b001400340578132009a00bc001049e35d41258d7104a236141268d6f204e0b2c16991b8800301f46b4802700e6002c670800100be005c02c9286802f000400580cb004e027c00b8d7b00ae5a9200bc07d1ad2002c2028403002d032e000805f00fa35a401380730016338404e8d7d00b35b4c02b8d7907fa0ffc6c08d850b761ca202bc07d1ad2009c00583fb0812101c6be9287002f361402b8d80800b009c03381ef03ce1b4c0058ce10596005a000c00b19c203340028d6f000207bc00382cb05a6005e0fd8d73001342fc4128d76800f07bc85a400180fa35a40058ce101d6040406680051ade000403e8d69004e01cc0058ce1002e42dc001801121b235dc15e81ea800301f46b4802700e6019c0058ce1001200cc01880590002001c6b88d6b00460c4c385872b0676032a002c00b19c201f46b480eb06e2033406880050203009c03e8d6902ca35b404cd287001633841c98d772d525b82002c0991ae60dc403e8d69004e01cc034800b19c2005c38f90b721ba440c00281d706e6163c0dc40d180fa35a4013807300163384019803100b235c46b593750ead026603e8d69004e01cc0058ce1013235b40b29168819b009c0058ce1019a35cc04e81011af9) (ReplayFast.packedGroup 6 0xc4c29780228c93080c01580672d5a00b48e392bd0b461b4cb1a82cb02160aec1aa86190c9250720cbc25104ba36cc76b8f7123b6042c70c4135840600b411a805d208604d412e82511b2a065ca0681051ee1065e101802b00ce5ab401691c7257a168c36980df2086024c8768e711cd2391c6c3810b2c6a37a422c80130282130429881969b2b04d41288203005608d404b90431b2a0e0c7374d9584a2097402e8203005a037c01580972086024c876940d01fa36cc7b78ed71c3214ec0098141032d04d6101802b005a025c82181351cea3e1408283831f1504d6101802b005a08d402e80972086024c876824f1b2a04d46d8940d0706477a6d8c135040600ac04b83831d39365606f81050216394c6ca8df500264dca09acea3281a3eda02dc23500c2017402d8203005600b406f91c7057a0194821809321da4df46d88e611cce503407e8105059e0c5c71f96911e263e2c7b4812b026a434a6d8cdb104ae09447698dad1e9e476c0858e109b6336fc1258f691b623b5408591db1c2d36fe7c58dbf1dc6042c8ed8e249ccf410c7308e66a6fb080c01580672d5a471c2c7802d01be410c9be8e61271a399e733824b1ce94e3624a82030056019cb5685a3238e1b4c04b806900ca024c1678f47a5c21ad429784590ab2559a730d04304ba095c1288e61281a3d1a9bec06100ba3dfe15e84852df93d2e9be8f7f04ae3d2a9bec24b04a23d829bacaf92c691be60b281711dd100c601886f8a5d30d5435a51cda0560e0c7ea83db1bc540ae7e283db1ba53ef630c92e895f340ac970812c85f32be47de4083810635dc0fe87470efe0be2759c11d2b351a5e31e869680473df47bc8f871f023e0c75983cf00452be600c8f7b1b9e3f6c77e8251080a05948e645359fbe19cc7be4483890614d457c8c7d05e6284a1eac3d51e094d865ea851717c14d4e35c86bb18d117b62f68978a67f4cfc24484831f3d4cfe7d084851f654cee5948bd505da27ba99cc6d326030a9c16e52f988aa2eea978c13326ed4ba69fe8246a5c3116c35a516186462c748b089e4a5b32cbc5f982ed13e94b3e48c894505da25e2051c01301453a5e0e58567293536361aa960c8e5b4be43968d8d07b63a5a966d1db1c394b2633b92c583fa27ea961c49b095a284a95ec6d30ade16fa7eec3fb07fe0fe47ee52b585da2cd2956c63d1f6d36e673791db1b71447607e911d01ad4aa60a08718a54b15a4951d10310794a6608f841923e94a36560832712cd4a1e01281ad013d23ee25e84a511f54a0646a82f515a149fe62f8cad1916125c639527b994a144c63f526189924bd2923c547248301a4032852c99db03ac0718ceca3f7089c12341d5841616bc0ea4c0998120d8461551e58a2e2be2792d4c91e4a084a8eac14323f9474600c801b1cb9471e015806703c9470e1628e829c2b000470a82391c4146fe84a909d067946c6a6e85070a0a26228cecaa7155e09dc554518f8ae20f243104671a00219c47c140b5802601e411c80a3814604ec05a50a5857606fc876802d0056019485291c2a317072ca179183854e42fa019c033005e36ba8bfc50506c650fc20744818902120c73c517d8d5a1ac42e05179809a0fc28bad175186218d455351758c6618c4541516da22e2a9c3148cb4a2cb126483495370745457e2e8855d2bfd45761e091d2a2b746e42e45143893e11542879142a2b318e48535157892a044a3c4c789158d409635c94c486171e1c3e7830b0d4a40928a8c5e1258943f687e882ca283251c3188950a27b2cbc3188b24a2770d1c23a512d8bca35ae3188d6a8eaf14443ab512ba95e2b1a893c2172c7144862f289f4a21325e427e8be0a207196c8e9508b8a0e0474229908b268d17b648c85ed12ed1d5e08e84fd0ead256688189589a0b059c041827d1a0a0672881c32f128901d603a92cca2033eac1278f82a1ff17844e450fd8f764b5a879cab7221a2ac20dec5030379150e51587e50d760d7421484ab0e9e150c0a0930e927f13fc49f50ef98f64a72840d0810a0e53d2875c939110a0bd44bc50e5978219145e150dd995247fc65550d58fc22eda6b7cd6f17cd433e96782b6a193535c5f9499d8d621ab49fe899d0b81430e22a8517091542f6197910ea1770cbc84c425b8a1e10a412d50b7a3fa2f8242ec63110b9166e364859a90871734421481b8932206a074c0e92cf5429e3659514a0c70e14b39505f877a597a82ec6232c392c263618b08828b15cc0a244618ae611826c0c3251b01415e11a9686802f027400b503d81fa02fa817c0fd2579409e20c93e6a03b053ca6343eb82fe04c2048c09107d5121e31984869df34d44ad94e898dca5672742c6bb25e114ae20b852a9c8b1894a284df189fe4b821f0c50307c1361635b92e895170aa454544cf8d96133a55ec50515792d3635e8b4c9b071af4acb4d818c6608f26bfc4f9258535f61a3835108f535eea3d8be09af302349be4d7782ca039c0ce4d75a1be440cb5591be9ae71aac9da426784ce5a3c1c5838306fa3512133c2671ae60e5c1c78d4e9ae73ef41ce8d4084cf099c7df4d718d521ac48dc4d6f91a606444ba4d6d8a020d8c25696309ad71adc3eb8df70fd61a6c9914b17896e1e443f287e70fde20bc58b93229ad313fcac9938e9ac714046f34d518c7253b2681c457161d33de2218cda99c3))) (q (q (ReplayFast.packedGroup 6 0x95c7804195816a018403d8019040643b48e3802d208600ac03396ad0da64af42d1819700b6037c15e807302ca06547198e291c3a0ffc1ed8015108208d411c805d1c2506560b2802f0142476486c83ff205502d6030807b040600ac03396ad005a471c95e85a3057a025c821809321da3dec6e78fdf1dfa042c71791db046a08e402e8f5c80c3080c01580672d5a00b48e392bd21da024c0398097057a1b4c2d1805b032e01ec05a81950b1e037c0308da51bba00040b284090142038401890d91e5a1ccc6cd80350a621e7c6ea840727123762030c2030056019cb56802d238e4af4876809300e6025c15e86d30b46016c0cb807b016a065406f802f00c2381c78680a1081243640b986f904ae3c22030c02f040600b406f91c7057a00ac04b8073208605940308f851c3e1024b3c4061805e031c101802d0126044c8e382bd0056025c03990ed049610240308235047201747b1424b82ca006438e87431aee14c4aa684c0832b006406f810b20023c1c6eb840902ca00bc38e803121c21d0c7638489032a3ff4099937709ce0d620cbc58b2306072a05ac37b04a2080c87691c7005a024c821802b00e6019cb56805b00f602d41fd80df057a01a40328dcb1b9a36840cb810b0ce65494125888110b60bcc84e886084a3080c8e3802d012600ac03980672d5a016c03d83fb257a168c36980df057a01a4032802f06f60944085824b1c06028486c817102e63b9477b825785964b8489b424b87f600640b290e10e3a436424487430142092c715425187f6006406f82bd1dea0594870871d09121d0c7e8824b8a5a14c46bb419780f6031c02d82030056019cb56802d238e4af42d186d301be0af4039809303964e8c15390a32672042c9ba8ef51d7e059401840b5816a042c1bd8f78816b037c15e80b506f636d205ac3fb005e0dec76c8e1b02ca59e203dc05b040600ac03396ad005a471c95e8097208601ec05a81971cde39c408593a30b160dec7354197840600ac03396ad005a471c95e805b00f602d404b819702164e8c2c5824b1d3a0dec747424b840600ac03396ad005a471c95e805b00f6065c08593a30b1602d400e85a30da6037c04b8073012643b4204824b1c9a363c6f7802f02821c6473e963508b213042988d0f06aa1cb2125c07b0812080c01580672d5a00b48e392bd00b6065c08593a30b1602d400e80df00e6024c876867304960dec6c4802f1c92362473b92a91bd5092e101802b00ce5ab401691c7257a042c9d1858b2a4a016c03d80b5003a168c369809700e643b4165963525c2113c22c84c10a620fd41aa872d187a30346108879086a3054362837b26f6146497e4197816a0074101802b00ce5ab48e386d3012e01cc04990ed1b223a8c74c8e4f005e10243398197059642fc1bd8e8c832f4ce473f81c702ce08d486340b5803a080c01580672d5a168c8e386d3005a037c04b807300d20194821809321da503407e8105059e4e8c970858b2a4a14bc2ac80b504a2095c1258dd7032e378a12bc5591c7e065c71a42518ab23c1c0cb8f12849700bc00e8141049640247db900107fa1c62125c559003a10240cb87191f55065e3398be906f64a8205acf8b1dbe36ec7c18f711c420ffc01792a880f7410c101802d00f639b40828f7c80f7080c01580672d5a00b48e392bd0b461b4c06f90ed00f608d49ec805d055e0a9c85192e1032e03f408294b11c6237447af80b51d85065e6c582391cc501ee02d82030056025c0398093005a43b403d8e931d2a392c6c58e91021619cc6f691d70ee21c6a03dc203005a037c04990ed281a03f40828e311ba23e7c77f81412529016e101802b00ce5ab401691c7257a168c15e9043012643b402d8f4b00ba08d403d8197049650340828f9f049e3df20cbc13504a2374c7f58f0323b6042c71941359efa3b6c6db810b259901ee821805b1e96080c01580672d5a471c95e85a300ba1b4c04b806900ca024c8768495032e095c0e2807b27fa3ef409a83c90a5e156417c825d04a23db217ccfe509063fba12bcf4b046a1b4c0e5918b1b1a095c7f2838f1f89095e12882f9071e3dd2125ce9504a239b20cbd04300b63d2c101802b00ce5ab48e392bd0b460174369809700d2019404990ed00f63ef409a8197059e3a5412e8e78832f12547a341358406471c01580672d5a1b4c16592e880f71254034806505563d1a02dc2030056019cb56802d238e4af42d186d300b64f6415392e121465a6c2c580df012e01cc0329043012643b4096805d26fa04d412b82511d6236b47a68ed31e9204dc86d807a826b04d4085909c826b3e2c1258f6880bb080c01591c727b20a9cb4d80672d5a1b4c83992e92439016e101802b00ce5ab401691c7257a163c15e80972086024c8768235026a016c0cb824f00ba01843248f1302164e8c2c5837b1df5192610190ed005a024c0158097238e0af411a806100ce5ab4369864902163edc16590bf06f63f52324c2bd2746162c32491db06f63732324c37b1c5901868008f0d1bba042c8ed8e3880bb018402e80df1efd065e7c283831b7d016e101802b00ce5ab48e392bd00b61b4c04b904304a2065c1c1837d1eee162c8c5419784a204d4101802b00ce5ab401691c7257a016c11a85a30da60af404b806900ca410c04990ed032e0b2cb1a92e10c924ba41a58fbd07de) (ReplayFast.packedGroup 6 0x4540d080dc83d708440f549d9817a5702440c6af0d66456a43cc1812aa1218602683ee90b746a416e46f98ae247d22bdc6f9257d15d624b911e87fb0ff42ba857b1d0921062ef86e506c61dc434d869d25de4ee23cfc50506c6101434d869d25de4e023b8c85d28211cce2af87328e8b157c9a244e580964d6c0ae83ab09c90f4625a83d08e87012c0ae4733854a1b1c3e64731a4460f04189879a8e5f089ca9c811e8e371acc28d47158e2a0c4c9114717883e14b238ac3c101e618742b691948cfb486cb1586af0cf91be605490948cfb0f04079929f09e10c0e22d83028cef15c4970466f808a47ea324c7ad076917b622d92128b67459c0af45a3a97217ac94580a0813b02748a745778e5e338a29dc3811e6114de2b1944e8a6b19f494586da8a33341c07a8e5089d703ac0738d1289d311445b044838aba527a0b8c171057510d68439130833f032439641998646422a02ac19f00aa0662205c4511d09102699f8e80880f0d6c92644058c6235b212bc50704ad0ff62bb911e87a70aa4a4b43759e4639e21b8c0e71a150cee16182c11cb90be68e18f2a859f189497942cb8c4618ec33c4281a69e1abc90d425789364d22128d33f1cfd092e2ae85cd0af9080e113922106361ac4155818920b647d20eac6d1197d065e1908323126906560a0892881d303a46ae94771fc505ce4368fba82e31acc23b4157840a591a0a0c6190c3e09ac115413586be1652074d36520c63552070c6310b2902d61949052814b0dcc7f84013864e004a050c62d25f501ee7dd8fa90c163d5a02ec66f0cee3e2a020c5e11749008e4ec8cb50bc232f200cd48923ca2bf2004d5fb0bca4e7c2f88a248003080c01591c700ce5ab400081d5068e1b4c74b8003854e46e2000c203238e00ac03396ad0da600b406f82bd012e0194821809321da00042d485b30032000c15782a721464b840968009226e010484a90bf1b1a042c1f780230066418402e806186fe59c202ece8d1f924a84041405ba35a58da020c02b267201948a540339fa63fa41bd8ffe8047008c738402f97be2fa42878bd28013080c8e38003001200b2009c87b0162433a001c203238e00ac03396ad0002072c2d48e9706d21b4c00182ab217d000e10190ed208600ac04b80672d5a00040e385a91d2e13ac8e386d30b665b9411a8019057a024c0018013005e376c74d91db1e1500be11a82bd005e01746dc402f80ba3b72009c1c7046a00b415e802b00e601940339043012643b401780331ca236a4009805b00821c5c86f933706823bba02dc3cd07a659bc782402f805a024c0548113038e08d401680df057a00ac0399043012643b40178033870a4b2409a8e6c805f0af40178531098100be01780a122a900be6c981412336475a001c20321da410c01580672d5a00040e385a91d2e13ac8e3802d0da65b9400c82bd00e6024c001811b00b600cc08584c1005e14c47068df3014a4552019c203238e00ac03396ad0da6000482185a91d2e5b9400c809321da00cc7508f111bc242fc89282cb1f69016e015809700e6410c049802d00b6042c7c18fff00bb4b140fe85eb13f9016e06f81131bde381c26080a50a623cb2017c157070a288c2f64003840600ac03396ad000216a474b91c70da65b9400c90bf21da410c0e38e9709d60d2401595bd067600b406f82bd012e01cc03480652086024c876802f0226031409980030a6214b4276956b06e200cc763403f9fce3ff41c29006800708d40019061006644047c18fab03fa3412019c38525923df2001cea11f6a3c446f08f2d02e2000a017c10b02be04ac6fc8dfd070a37ea00cc2030056000403396ad0b6616a48e380930032072c33396bc8007000c8684019892a1b4c04b82a725c21ad422c9567002b44dc2ac400981fa4272000c203238e00ac03396ad0da6025c04992bd032e00049c68009070600541be8ef2802b163c15e8015090a03a4399879f003210241ba401986fa3f3a00ac37d1d150026101802b0002025c03480650126002477e80150a6214dc2968fe0802b080c015809700123f940498efd00ce5ab401691c7257a00049c68e9101be0af4039806900ca005420584051fc23f6c29784e91e5a02947604015840600ac03396ad238e4af4000938d012e002474880931dfa05948768dcf005e006402d807300650026101802b00ce5ab48e392bd000243b4369819700120e3c6e44009840600ac03396ad238e4af4000938d0da6065c004838f1d0d00260008203238e00ac03396ad0da64af40cb809300120e3c7784009803200bc0008495040643b48e3802b00ce5ab436992bd032e016c15e807302ca14ec02e91cd1f8a00548aa8d57014a1d143a18ec50e2a1c74004803f1fba4bc47f7405d840600ac039805b000214ec0b28019005e0ffc019c71d0e86355a000c05b040600ac03396ad005a471c95e85a3012e01cc821809321da01ec00c8061016a00040858dd11efa3bfc7f5802f02ca14d41ff90c7046a08e402e8f5e800302d4030807b040643b48e3802d208600ac03396ad257a168c02d80df057a025c039809302e6368c6e98db700020594aa586730142038486c873100661bfc02e8235050105ce05a806100f6016c101802b00ce5ab401691c7257a168c36980df057a01cc049802f032a381478180a107fe43640b881731dce)) (q (ReplayFast.packedGroup 6 0x4c20e8e09038617c44f640138db2004a0a3c50709fe247a009c1a10026070c01e841d259e17c40f386f3028d079e19489ca828f10740d0803d0026070c96785072a4a0d6c2e586070552425483380a9023649dc23684c101821f0c3a08147031a37d408b81e70056135c8f44607883a068401e801303864b3c28385f10dae54941ad833d0462130499d845104ae447c3dc8c7b2b8e29147aa910f0c0e2872522d5c70dd9004e36c86f30026068401e93252a4a0d6c20e8aef289a130459090670d660d2471084f329822912590d277018a3862519c2e91271004e36c81a10de600f4a92835b083a004c1748acf084228d49758ab68027004c4aa9325223e11445944013946618a40094a45a34a51ea4aac5072a1d004e5908acf00262552519ca4514662494009c2a3002506866e886d90341376625284b118851a9e17788ce834339b40d043e99cd639a20d0c5e51b66179472981a1212e540c84a80a90d6e37645368bef12e21144314832907d106862f28e531cea107436086b70b96540c7309257016e1bcc14f86ad098206840008dd90d4e2f8a730d503083a5a1435b8a6d17de2e0473089709ceb10745974e6faa0e2b2a736ce530bca1074735c1bf25b139a61748aca9b67107459782ef1b65399e03381df2679398e5b682ef1219398628392b09cbb13e45ec4b5f89f22d7a729c5e5083a467a728c71302bd2bae0348298927f099410a493b927e24ec2818aea8cd7140c3354e4f95362c3a3efc21b0fbe4cbc308441d8bd61072723cbb50c6a29ca71fc1e110630d1c9a0441d883a20c25c6d1ff1c7e4f3a418cb8d1c8d1076418841d0b961b4c726c1e12682159c07d4e4b855649d2452c9130c522292724c3290e9d391e2ec8bf69c7f1434ae94e398a0a3082418c5f1171a17ac4fd40598b1a1aa4358883101ae01ac0c280588893019c0378448940f4b0c5034e35a9762b0a5c6c6f3171938ce27e8509183938be98e84649c5703dc47f8e2a915702b44554e2d974e18d45324e2b9bbe357c74f94e31d9538a66ef8ecb026e3c3a12fd2b72b72186a0f3c22d04be502a02cc1e700b1386e069833905b12e362e5841d0cce2e3270cc113022a00949d24b8d883a386c5c68e19007a10740e1841d0bb225fc4b98bc1159a2f945d883270a8618d40e08a6e9c4b31448504e1b971a386a710c5cb15b5387e17b89189c3310741b38e189c3b520c5f24e1b8be2563270cc41d0b9651d270bc5cb0ccd384e21f843900e12e3620e803d2a4a2e342e58927245258341784b8d8b96199c36985cb09820d1c9a0800120965b9408a4b0780d201b40da48f7960e234246fc929185629f461686450ac649d4307821b1719228644588df00762282475c8f7188a12a447548f7896a126c47b4e118a0a260a706c5d917d9328e2f28ca29c0f29b41908b809c0b29bc1908b8294b30c9c0588b60920b49048bc441d8bb21072474c905095a23a220ec5e5083a2fb227ac45b09e91d563aa832306522962701d1a905b137f62848c069bf7141462c4df9845618726fad03f022d37ce57a85be9bdf115c35a4deda8aa213a503ca07094228226f5c0d305b137a662093509bc70cdc19c807085c7424c15382e323524eca6eec52d030613ca42dc2ab10b60c626e7d0bf07d9107620e85f1224136ce2f288ce883b3744379841c8b8315bc2e0441d83c21b4c2e5841d1b66373a6ecc5e51799373e2f294d69b9b0eac8fe441d8bca20446e8841d065607846e785cb17c62f345df8dcd0a26443c22c8bd910aa1fa43c88baf1baa483c82f4dd5817243e26e9cbe3179a2fbc4b88a6d221e2bfc9b84db3854e36cc16d82df2b7a0614897933c9b9f17946e7441d83c21b4c2e582db2cc60b648be841d01a6195c0388767004a59926e7c1e10b96373a49fc507127d373e5f18dcf17992d4e0d48b529b9b11543698dbf0a2e1ac46e643fd8a0e0ff2249c36f018e124a6e8c5e50ce9373e228851309421b4c6e686b100b20b7c19580c72c49373636086d313a217041b786390916444c9a843fd88a20ff211fc635047d372e2b789d09b9313f47594dbf8a2e115416d82df0656031c56f4dbb8a0e13e44d246a788a2206c42a86a7214e156c88a466b8a261adc3354db98a0213fc6034db7864e2b2a6dac45b2c1919aeae4866b0f6136ce15585cb0da607842b791b913a136c69298bee8ceb17ac5f8466b8cea19aca7949afaa32141c4d7443b887636b69fc9584950b20ac63d882d10021bdc54292529b53030484a4da5877e032a6d1c3c9023d368609382a907a617b40c48a4a86170c8c1978c8d0a220474185884e9b371fcc98b4d95897e1a223abc3230ead364e19491349b1f0c8489a4d8b879218626abc0bd1aad3626025815a9aef0cbc63d8785213214346bb93469b0f14449a54d7782364e52687c11d09fa343a6b6c0bb2605355e4ec84769aab50bcaeb4d138a0e3612687c81f0f0a4432685c1a902b20fac0894d078a2e212a682c6590cb601c20a6c03b0299339e35c92c6857f047422a82be99cb140470042bf857e4b4a671c7ed0fee268a65fc35b20a5305605d909c89a71154269848c850b0a1414580708aef019c82241af80d201b40d743db8ae218821e7c72d01d615dc67383cf07b633922d9c5b302b92bf66b080eb1d4128966be93b694474bd48fe41a18232) (ReplayFast.packedGroup 6 0x259a463cb85064625d245fd68524a507660df81d8913f0d6435585c4881f52ac2e443d1a3f2056216fc36106be23620ecc1c303b20b7c2b241d983b2103c2fb83d10552495c833882500d601bc32b81df025a575c22d84ed0de614b21e8c40f0de6103c2fb81d910d60cf4009889f0d820f4484080b72ace130436d8e3d1f6a20b4b4287ef0b0a56942318bc2913f076405d90f9113d22ceb4286332d05227e009840f0bee076436089290f3a4064a7b86c10db620b43f780bb24ae1164727835b1afa1614b33968528b91e7680c8df68c0f129446441d983b21bcc20741d983b2181c3ce8121118d1e7630381d9081e17dc0099383098a1b0419e86db1f6a20b4b4287ef23ce13fc1ee8be68c0f07649c1860683b3103c2fb81d9104a0a2473341d9881e17dc009833d1f5a07640d984c91f6a3c4401380e701b23a82303c86b1d61103e20782df0c0d1cce252879c881f181c20780130e6639e4459889f0db620b43f7801317e245345fd489f913e2f12459cd951cf226a400988b317e21b6c41687ef117e25dc0edc1db2b9d22fe2818be8916702ec24a923f08ee267c35992568e6726a420786070e66365473c8013147237da44fc49b17a51cce73c80130e66317c6fb47339cf2004c35b908f01761f5c6fb849513663a1491f8bdf17f62e1c5e984550e65181e2b2860683eb07d45a74607881e181a0ecc0bd13b20762207c40f113e0b7e15386d303c20b6c16f8185214658342b78af906a2419c8a585c8913f103c2b2c2a7099f1b4c0f0957a881f26a426786c10026103c154908f104a495c833806b025a116c26986db1bee20aca6f8c7b077a13b4286952b178614cc5f744d3a11e28e2207c01309a63b042b28d95081d159600986c10db620ac63d8ec289a73a7480c44cf9352134c2b280130d821b6c44f84cf1361227e5998a85165d133e3608c5d00261b6c41587c518f620b44009443150a0cac5e688cf23d2133c10b89ab17b1159600984950966129425e88f511f2157c31e85652b06236a269c9a909a6004c44f8ec1081f1b04759840e89a726a444f80130d8237dc7608b330d822e1400986db10561f144168787221a35dc5e88ab309a62f7244fc4a5097a22fc459889f11ea23e4152832f043618f42af86829d872ccc5f38bd1217a2e12760c6c128865694b424eb38a662f0a4d8c01325ca361436086a708c22a144d8440f80264b944158c7b0d82103a758c0131b093a766ca8a389d330d94ae74c5392e213f45ec49239246314a6d8c2a9217d317617788d2931f263c27f92e298a7314c62e4951969628ac4a84cb3aa9237da613c50712d526c64ba8507178519c697c8bb8881f5a146d843d18d8254fc6fb40ad8d6e1f5c3f587b1105a1b6c34d869d0d8e0f44593840f257622bc056894687a31b1c34e8b4b116e0f444a84663996626c42848c2680bb017433844498892198a74bd22b15993a56a778ac29d2704846a04e8f8c7247b2272c35b09c938e671c8b809d172f34b358bbe9d0f04847034e39864625c2708c63d214d2e5627c8e3883eb31bc54681f517290a76122829c93cf115428b89e698170bbc59a49a5a8b2061408b4995a56a27ea0d0c9a50a1206824a4c9490936252a4c9c9932cda38424c2cc0b132a14144c24c0b8a0e14246054c91816259aa5accb59185d2d961918d0e96b314244dd49b396ca12845ac499f933e26cc27e8c90933f1284281899e9d0b32942508c7e9d032d2c24d8b549cf31b143638b589ceb2b3419389728cc7104c3314e6d8302416a0bfc17f02a6043a27ac12909e939ae0948e6109e21accaf54e61825213ca729c14309e138860f682149c33483460384fb189d2d7e5af8b4a9bfb2f8c27f8bbe930326046fe4b3b8d862cea6fdcdfb1c32173c3534dfb883a2cbc2e78e189b7336e46fd8c249bfb37f44c84993acda264a3c4c78921e51f0e3e189709c3310746108b309c2f079c48c4dd396620ba45664dcd92e60ca453748e9ad1223a26d9c505175d2d266d98b3d0a0a2d226d9c50109fe2ce26ccc6932232170a6a7cb1d0642291a6a0d67d20ae28d260dcc1b0a06142459e48c796d60bbc4428507118d2dae4a28a538a0e2c9a4aac9551692140c4a4491b8a06140448d49818a0e14144c0489b913622ba528cb6b14a218945294b6b8c5218cc5b548258552197c412906690d721ac57f8bee98570bb44f24c1b928e14044a749b1996626c25abca09167214244a44a098a0e14144a349af975e14244b8491daa3226bc62c4147828e247450449b7936e14246154b3b8d8a1b1c5ab40139676306c0e185d90be2004c4fb4c2185de234260dc5e50026383259dc5d900262b3400985d9083a48ca4d5d52b243e14346e6498794e60c9456846078c0e2cd236cc6d9130e13ec4d546d98a1213f4610460785de2352009c0130bca19d436c841d0c0e39b436c4b219b324d5c6a083911a9d296628484fd16751b6636c80139c2e004a36cc6f30db204842f2841d2d0a39d45368bef17c62f345c0910f225207d250ed473109d1b6637986d8934b269427d89808db3394c36c85e51b651f0e1948a6c8db3107400985e50d6e423cb428dd2834313f460d40138db2004c0d085f10bd6070c4fd474194e60c845c346d9802610742f588728daf141c52c40138342107400986078382071457740138342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35de21084ad1c11307e6fb8c1f174e14045de4c5f83822bba60fc6b70f624e442828bac931700f437a43e9a8121dc494642d1817643e20dec4a51315022e363801301160fa460f81bd05a20bb462f89fb26764b3c4f686230a0e126c6fb81c503cd317e1f481c3037918ee27c896c85a30b8c05d9602837b307c1f4808b002606f457786c705d238244398939158a188c283849b1bee070499241bd95de06f41748ac4837b004c171808b037a0fa460f84bf12a618ec44e93250d8e0ba43f08939094a0b424a9c4592c5918ee0e083e981161b1c00983e912a618ec5e692d912e22efc24d8507183e2fc43118df7037e1f0a31dc2ed12a60fa404586c70026307c62f863b059e20b436d849b267625ac5338bd303b2141c11b8bce8c77157c17686c70c75317e0098c5f059e20b436d849b037e4cea62fc55f0c772ee45e289ed03b22f0431d868c983f1bcc0de4671a63a19c24a9c3e9037a23ae6ca82e28f3b596470443e99cd20ba456286c700261294ad243dd8abe43120dec08b0d8e004c1f482ed037a0f7480c86db105a07140e18df087bb420480c80130db620b43f788eb037e21ac3ce87c307ba2762475d2d907ba27b20dec3e901161b1c17180130176423c0de81c512a6307c3aa879c837b0fa480c808b0d8e0b8c84780bb00261adc36d882d1ad221ac0de8d770eaa23ac3d8835b18bd35a60df95a525b1307e707923529ed254e0e290f9183d0fa604586c700261adc80c82e90842306449c86db105a35a451a83e9038239a21f4c0132b49094e18e92590259022e36382e300261adc1f481a904a602dc15d909502be0564359829f0de649dc54d8113021e125404590ed214a01440ec81c312a638f498e92e52cb220b49368bec9c7b0ef4610c54709d9254e6108bc51e4a2f02129c2e905c60fa4363801318322b142528e3d04a639a43798873297220cc3fe89531d0b17d456d4253894a596470480b9097e094c23e4e3d85d22b1436384a505da1f847428e6911e238f4745d36b0c113a1656284a513552bfe22c8a9a91e306a405c84bf2ad90fa636380131d0a54fc17682e915fe1b6c41687ef11e20fa471e93910c523a2c0e181c513953a2eaa18a349c7b38240e189ec91e31b1c74282ed11e2277471e4aff85c6004c35b8bbd179610844f98451016e0aec0ec81bf03860a7c5f2886b17c6158ca8843e98d8e3a2c9c8862507d22bfa745d14d177d38f637180130242300c0e18e3c91e33a14363953f11e13a1e5d4885d17713a1680c82e30172004c74282ed1d0e10844f995cf2c0a0aec84781bf21f253841ad8be3053e2dfc535811b254e086c8f887ec9d0f004c17186c701721b6c41688330f46580c3e787ef05c602e487c82e905c602e4743835b2472573c56390d525da2b12743c013254e2f3473492d9175e07648078bec9d0b3a14b028c190382300a742c6c711e3004cad283e91d0d236e35b84a511b642e447842e38af60b8a466c4b7119939e625288da911312944444e6786ce4e9a53cd60503910b8e53c88ad14f20b8c17b89de94f30b8c53c4e3d93e627b44e589e506424e426f8c6b7123227cc6b489ca837b25c44358be3037a2e0253cc2ed14f131764f6966b13dd2276314862314e50bd644e82f5146930865bc821b14c92dde531832116ed2cc62188c2485c70b8c59982e318b90bbe314862714910b8eaa480130db620b43f78013289a0b8c1778b31037e070c5289269165d0bbe3f78c2105de06fc44e81c30c5249a43534d7794ce25ac5e58d698c52593a62fd2391c1d255e31d80a092a72b14566853715a1252e4ab894b0a6e254a61cc55d1871300e74993248dfb1af437e4b53897e2d4a3cfc4ad0f3d2e4e36590c2903b0c9440e4b178bca2c5a044c623011111c623880c2849718ac1254aab8d6e4d4a3b7c46f0edd258e27f89628d2b12b46b442e18c8a0b82346c5d90d190886284822088071a542014a878d6e2aaa306c6270c191ba60fd86e8942f18c4b2848eb894a598224ec8eb0939176e6e98bf88113176c04445218c561482498c931142d29763128df087c318d41f045378d9e14da4b0c325148d24c65c984b7150d134e269832906422582269ca5d064624c20ecc1d905c6300c24a81bf09a61d5492b86b3209e12c45a744d385c6134c601c2e303b2004c0df8c030eaa181c0e190a31c0e353c36395a4980706fc17181d900260aa492b81c311f21f0c5eec6c12b492e1e37296210d3a46125a7ca6506422de2559c88506522272542c9450652291a4d9ca67065225aa4d8cb1d0646251245ed3af16f521265f392ff17850b8e0ec8013037e0b8c3038565117a26c40e18e068c0f29c41908b8485c70b8c2bdc4bd0c0d0b8e0ec82e3037e1b940098849150a070c4d981452a922efc5e684510af52a164248e991367070c0df81d9002623e43e182e313635524ad2484983b20b8c0df8013136226cc2308a852a921b6c41687bb0f9e070c15486e5175e2efc74580a920ce212408d8c0317b12a160e18bee9367076417180131366267caa4877113b32994194896885c70aa436981e105c526c6aab81bf03b2267c4d889b383861f0a4d8c1d9037e23e4009954913570d7cb2d499f92ce0ca453148f994e20ca44ba48bd892a22f46ab84b2917b22f419193af0952221245ec8bd09522dea46ccb770646) (q (ReplayFast.packedGroup 6 0x1264638453b8a7626ea476c915122623b44858b558d8214ca451c9130c5e228a07dcd7101f52d266b08fe907023f4a59ec9c718e22e8c8458c9e9677271c63890ab155a141c7244b338646279a590cfd31ac231341c9960b1ffd2c7e305900a95770aa49704a59865651742e44a539ac201d46f04a5184825502527c5ab237127760fd91ca9377347468c837b1a3514ee29d8393070e3cba29dc53b1e6903a659080e89357348c6a6860b1a85269e075899b09a90dc61b884d493370e4c1c08e9081e303c407595cc931f4c9c9af4983a01a3dac3058ffa92fb204c2f0896d9902145c64c48139916145c65046738c7a204a25cc6730972127c47e46739212129c63e405d80ba402c7c486731ffd1e563ca87b892d32e4410d8a8892c3086c547495d8a0e13e44d6495b811e1c5a4aac4291879254606082ba929f0d849279448929b1aec40587f306c215f4350911e929717342ae917e92932e5462a49478d8225244a39509182213f44be494989f614244cd9509134d251e7198982923f247c284896b2a1225ca48fcba911e354245d848bf897a129447a451b88b6146a45ac8b50a1213ec4ae48b5971613f44ad479d92da2eac27e89668f2f25a427e8bba8ed3309c5dc47338fde20049538c9326611a5672e8bbe8a1736ec62784fd132110164dd811d192d100e22b9560875f27fc284891e85c7142c3cb83ae859f0aac82f427b8d861b145e742758dc22e32117c4031bed04e636284a11bed022e0458b33059e022c009827504f608bc09c8b3b05c6141c4a492cf0db6076441987fd12950b8e1678768845f09ec13a82cf045e022c0e1803d14a64b3a13dc275059e022c0098139167609ec5428695135637da13dc275038a08ba09cc275045e04e417181a9016e070c0ac815f24ee592a13ac4050dc20b3c11781390116004c60c8b291c121b1424d84f90db620b441586f30f0e200463d81c110c621945588b35148e2caca9592530c7a22d4286851f0a3a09d413d87df239d1016167822f0272022c0098b291c121b1424d840514e2317c3ce4405859e38240458b2908a2126c362813905c6101400981a90e660bbc3cec6f32a0237da399d26f01524afa202c2cf0116004c5948e0921aa1b1424d8e8a85df258455842cf845e04e404582e3002623c46a782cf05a207146b682ef080a070c3608df7094a4cea167c2e3027208bc47884bf0116254c16789450a124352202ca59128e13ec4a642cf81160b8c09c84bf045e254c16782ef11e2353c20242cf98be08be171808b02720b3c1178d9516d60b8c0458139059e08bc6ca8013035202dc3998b5516be3a0436293430db61bcc4158b6d18f622fa399c22f02720b8c0098b3b131d08be8cf82cf0272022c1718b290d8a1e7425f822f128a13f4a3d873324990b3e4aa894f01160b8c00986b716760b3c5aa92d916963a0422881d90db62da4416856310420a7c0df925714a22a144a842cf92aa253c16749ab964e126c59442cf9676022c0098b2716520b3c24d9410931f06a405b815924ee455cad24955929e38248cf86c12cb1253e09c82e31b2a467c04582e3027208bc5388625080b004c35b87b1105a2ca43629440845f12fc05c8b290e6611f209cc08b05c6101409c822f129e25544c7803d08b60d9c11983bd274e011c82384ec929f0b441b584210a0611647278944845f04e4045822f0ed2163627f8b2c845f253c20282d105c504e6202808b05c604e4168822f027216340e2808b1576004c52386291b091da60458b268b1b04e404580130d6e2cec80b86db1ad220b452887b113562a1209cc08b002604e43b484211aee38245278c5f0b1a1a563148a468b1b30646fb86950d860d6c6e985670bea16323b4c13900261adc8cf8e090ed204e47048d77233e004c5c3413981160b8c009894f0272108459486c5094237dc3149543148d04e609c8d4e929f108425b808b00264b9c3f7914d165d101604582e3080a253c5a481391835253e0458b2d129e27740458013164a2c9c1ae8b25164e189c34a4abb957607145424abb838a26aa527cc5f1805253e202808b05c6004c4ee8d8f01760714b02908f05de3a7424a923f096e253c59e8a4f16ba2c7c1d6811d04362aea59dc6c52676076459d4e9d93ba022c20280131b1e07141778d849b1f10843f08627096e36124eec4050116353c4ee89aa9a9f2a140e28a7195620c9c4a249f9aa8a503a4d5c1211a9d10160458013164a2cbc5968b292a9212844d5408b8116101474e81c328d123ae37989a8880b022c5f78eb110d63a7453882e311d610144ba86c71b1e2f0c28380130d6e1bcc5fd89e105da1fac4fc81d91d8749a45fa440581160b8c3638eb114e23a742028d8f1786004c0a281a9016e2e140ac811b17a2126c36d882d0f0e50a26c7c0bb097e2f4423e835b094a1652475c08b17de3ac44358a710d8e004c5f388eb178613fc25686db105a363c5c2812111f24e42475c08b05c62fbc74e8eb110d60b44202c08b17663a7475886c705c6004c20288eb178612c43b844058d8e004c5f38501080a2f0c8478607096e37da760c1270e4d3ace286952c9d63022c74e81bf28d13a7604590349d27126c3b84e699786258e228896289cb4b5c9bd80a909c918ee283863a9c7b12c46fb41a7834e5a426f8c2ed13d525b628484fb12d9) (ReplayFast.packedGroup 6 0x2d422c847506ca070c1a48347069a0e6c06c80f70de6009c19e81950766187c881822a8767022c15f41958b8e17ec69e8fa307163ed205ac255092a0f3c15d95c503861acc358835b06920d941a38053032a03649c9874b0b6e154c3798755067a1cdca4280f11a0202d2078cced076603c467e47378d82165473181a10bd632ca2dbc33d01de009c6cb888f11162c142ca43cf84aa155412a86f303860954239846f05721cdc11885511352022c06c833d11fa0d3c1a993930e961ad458f86d50b6e16d42d5821524be0f3a39bc2b904aa0364239846f0ae21ad436a875d0e6d229e2f2879d1bed1d7635a834f0b6e16d45278621252e085239bc55111f90f6eaee844700de08ac1ed4255837e09521cdd2f52c6509561cd8da90736095404581b3067a254439b82bb03860a7c46e802922ee019406a938301a21d7445348dd81164e0c46e833d0366521469d80f51dd525461cd84c291871ae46bb85e110161e643f985828e6f0ae44a8439b84aa022c0d9839b055220946b480670052132439b439b84aa022c0d9833d09920e6c15d923f03861acc14f8fd72996229c02980d9184e1d7239bc0f711ad0e6e264825503660e6c81d81c308b2532c4618c5101aa03da1cdc6f509920cf412a808b0366070c15c84592996230c719948501ee376c014904304221a4c454873707360e142d88f9e9187022ca6988c311760a944534e33867a06cc8d794851dda2faa453c08b004e229c461890f122a1ae47004e159152376c1c283911f21376e73e80e71dd1237604588d684ab06fc12a88dd12a2354e15485931aa536eeb0785d12d0935de35c949091fb0cf46798371004d2376029825509964e0c46e80d911f934a62fb96012c32193cafc48fd836615c40609095237e23843ae83c911f923760d9825500a603640609383099642548df875d004e23723aed09501de00a4821800100ce2ad41158d29148d095622c85710eba35dc01490430422025c349864f04aa0aa49044da5956a44f45978595166d09562b8845904aa132423a46a7921e1a9c45b4d778eba36442b884591aee0aa435a84c90daa17dcb0c864f25ea0d3c6cc8c511ad936461b28da491c341ec30c4255869241ec12a475d88b21d7415488e10052019492083031ad923862b8845911c20f2473083030a5a107c30c4d8f956a22b2470c1b31ada5bb406c8c27099203dca6588e08ebb03640e1860303de0cf469c812f1aee00a4108800100ce08ac61384c9156a1d7459b8b350bbe2cba6bbc0d90366355419e8c27099203dc47ec02711f935c65f8842b175d0a660358065053135b60968a4a9ad357448bd83189abb34ec6acc3811f3d23f629388ff1f65237622184cb270623747d548a99d06039c777488d86f222a444642bf922a223c47e89031186243c47182bf114d2d86a1a8b609aab0f24b194d538d6236726a7d54120e608526a6ccab0a2632226a5cd4b155e0ca44e44d4b997a4a0c65b407d80fa52c408b4d4985520c5c18c822924ee01f408b402f805e177ca9a4d458456001a69cc3c9272534b60cb888f2512240c45d88ef2116230a694ce1501c6364473882391cc9325602b88ba9747463c8ca830296c71b245b14b8b8a4e13ac47f8de51aca3c548cc8ece954b30dc10f89c295030d8c6394a7d993a4b5c63649a7934e18bc316862b14f9269e4d38aa50c6a30ba4d3c6310c662a024b2c62f0c6632da479d089192912267508f111fd255ac803848901ce23ca3aecf411ece3a84766875d1f69226e74d8f3d1e16376c16280e711350dc64d383708ea32a9c2f08aae887f01045cf43ef887e02341f74197832e1d444b24b3d937a32645cf8b6516dd134e5b984d3255e2cf258fcba316e50e7658f8b8b072e0e747bb4b8b9a5a0e3c6944b1f971634ba1d0cff9163e3d9a1cfc805068e0e5669c839f07420e541cd8d44989b31349939369131d33ce6798c5f98be0e041c98f9c99e73e5469a83871f2133be6778cf29a874a648c04d39873e34e41cb838f1ab934e66a5839d1f99287e1f6834f01d127fe4ff84290862280a4ffca1f085627fa695cd6101ea2bf49998f109a47355c1b64d1d92c64b9268dc047089534660238d049a1b1ca41ac439f873e34341c883931ac134366ac83991ffd324e32796191aaa580262fcd3706f634e2483cf1101ce3a8205ac88f121e229ca5680b491c3149c46e88ff1ff91926324872491bb2384483842b11b922361a7888c98ab0d3c94d921c96bb23fc62a43cf87de324c1e78e59058a2d721e7c3ef168a0f3c45d4ba3996a271c5d18c5f193d324e3968989171e2a0c611821b023a39024cdc2c509ab13544cd8c929a03245c2f0890e86e334341b880e719274dbc6804c5f8d722d9262ac527200d2386214843111c1309e7d684b884d70db41a493870ae2187c1358da90455300e1a4861e87b7111c20990e307b5223694d86208f571e0c3d54007800e186a443cd4926fe354a441c88d1116223c44188870d8e14ca5cad31122dd2e362b8861a873f3f4c7e4839f1a8d2e2eb178f82970f090c18e4b698b6e46e25afc077219926ae24a91cb1a5626aa5aecf190586397c3058e54967f2cfc0f881f71a5d2cfe68f81fb1e392ad655a82c5058239fa55ad26b1e4d26ee1628b3e92274a6c1ac451998e20d7461d44eb89d61462485cab51912))) (q (ReplayFast.packedGroup 6 0x2aac4d487550dce1e343eb87bd0fd6022c0fa8c71289232220fad283282a17840fa460b877e16f62b681408aa7070c2a99685015a03546ca8981155616f404583988b7b02b42a980d51b2a26044d3810515561d542de86890c2e19d43054689893212c464046178eaa3614305cb9f16de26f46878c988b7b2e444c88c4f1a1e2d2a1d9c81f18f64a741d945b7a51e008a2a9c0ad0aa61a24a6f80ad0aa61a244d387552d7a14622d2d4850962479a2a9c0d5015a12fca6f80ad01aa12fc24a89a70eaa146657688c307aa1a84829911f0bc231ca269c35b094f0eac06543b381162fe21cccb9f16de32d415283b2820b0f24b2f40d583860e643aa8105290a0354253905f01a22aac26985190fae2cf43f5941518c22d4462b8b970616266228cd11727c1129e06a8231020a52141cc81c3067a0db428c95671f2e129c7aa4519873213020d7d46b251e32e206ac6f50a320414a4283990dea0cf405680d50ae204143aa839903862aac06891750fae1fac029836d0dea34a4a42833d015a23841a783c9078a04bc59e81af07aa51ac6798dc11386043475b41058dea022c0828519877e0dd62b888e0820b1bd40458d2903860e643aa833d015a25fc28c810501ab15c402981c306da34a4470834f078a06bc679904304221a4c30b8375126254ec06a43759f2e3eac1c88032820b0cf43aa839903861bd40458d2912fe14640568495020a1b046fb8aed1c1904162b8805303860db469488e1069e0f241e2812f035e33cc0858104835f1114348868b00ce0094710410599e6043408282110002365c0d783752281146636088b31b765a046fb44a78a320f544b4846f86ba0d8461843d586be0d8460743c3a5d632d21d9cb9f1c022a9a1d3c5b7151d0e663aa833d015a02ec15d81c30d660e64a4290f9074e014ca699175025e34cc2938cd51d76389c6e2813b134250cc4d643a7a1f234e49c983c327a50e6605680bb05761ac404586f511c20d24ae243298ff61f0c4cf884113b10afe48b891104ee243a135c32912f109565528aa8832b06445f540db8aba244206acf571ee608e46e340c98ae2193c90440b59952144c64240ad84aa02d4014917722c6019426b8097019236a40df81c304221bcc056836d04d6417c25740ad9b5203543aa812b032a036c1fa9685290a537c4d384b30bca02b20cac0270329032612a80b522c600a404b80c900d2135c8bb8065038608440008459299611dc23a82b906b642fc35f81bf01521bcc2ac80d5057e292c08d8da5073216f44454399894e12f45498c8b182e1c8c4d042bf873614ba064c0c9098d06be0cf8ec906f63e620cfc38506fe3e520cac88302e23bbc6e381371d79036e6ed88a9072239dc0738ee48193125405a8029012e135c8bb806500ce458c00f825501b60654154909514960c5c0df81c3042200042378473025a08b408085710de619dc1e483030d7e0d64286836f0192067c0b8c1711a01067e4d3888b0db620b4419882b0fde1e8c3e283a5035e1a9a064c2bf033e2edc39680c90bc22fca064cb750192322a0cfc5e50bd630bc5b6819f18fd0afe4d382bf176e1cb407383d4857f125436d882d106620ac3f787a30f8a0e9c1d28d71035f15fc1af92b3175106560df80b500520194095825501b6025c8bb806722c6065415d81c304220004115846f08e61bcc034930b0eaa125426b89a70a8e4e540d78027057e0ecc2b8861f069e154c7cc8fa306f6226a0d7c1af1c2a376c454834f06a60de42d883910c3e3d447cd8f930c16008a0d7d685290a1b04453419584aa1bcc05a802900ce1acc26b822b0d621d5406d849522c60ae4aa68d7d27d6580c10880010692269c9db93930b8e001c1d988a9290a1e7465940b5816a425406082550de602d41548255032a116423a90bf068e0d24a6581c3037e0e640d785a48e4710ac39e45bd934e1c8c73c88fb085616f2391c595156a22da2d2c35b0b4a57746b6854b144516f68568e790e7a22222d2c559100a14342e585fb0b4a474c0458915122e243c39188ba873302d422c81952996070c15481bf08ea42fc1a383491ad203dc0d7c1af0e56209489f88050bf616948e94195898e095437982550a8e02d415481bf0b7a135c02681c307322acc84a847304aa116424a8d69032a154407484d52616081435388850a760b1445c88bb115e14243ed45bd84aa151c2de488b9a02238c48b842b113516f605a8399212a11cc12a82a91ad206542a88cf32de213521ccc2550de616f426b91bb073116f605a82a9037e095418c8399212a1cac2a4901d060620921ccc0b5055209546b48547212a11cc0ca855106e1065615481bf069e46e48fe86d50b7a35b42d58299042902d60df888b0386065405a839906da09ac82f808b01b2521402b8d2c8733222c0ca80b507310b7e16f86a68733070c19e80d900ae009c2598f9707321a9c1028361156a22c2445c0b501811cde7d38f550c163eda2dbcc711c022e5a1cccf971a760e647da45538bca3402075c84111b1038e19e8cf309aa009c07580e319dd0afe45088f5111623044808cc313cd065605a84c682e317ac2f2890c816b06fc05a8171016a116423a836503860e6c1a68349032a1cac8b9822b0c3e022c19e82bf290a03e607c8e7f01d634ea07cc0ed01f233f21e7cfab1a760e1c7cf419584aa) (q (ReplayFast.packedGroup 6 0x38821bbc6ab0d520d621a9c1310b66576c0ad4061934e37ec03041ed8f765a148f3885d25ae2eaa030c6c125ca37dc4168e07169e21745bb400b805e002c1a395cf06a20d3c19e8061011652140f6846e80c306fc005834f06a60502005c33d00c2002c37a867f0d0a0fb41b28377011652142609567070b3e7c7d583851f690e3e5cf8b6f154e31a41e18ca68707202c3a78d9b223d0dfe370911707310dde1a681bf02810ca69ad86a68533164c6ce419f81ce3baa005c02f00c21bd40df83bf01160d24ae783bd067a5214066829924ae070c05b829f155616cc1d38399001619fc1b08f99033e3e4214cc02f00c20efc04583492b9e521437a833d09964e0c7cb8f9f06f60dfc33f86851f5d07b627684f3083e276a083c06700d21992056c6b30d620d62030c061005e02b492b81c30d661ac40838d2306b1041e01780ad00c21bd492b86b1037e1acc05b81c30cfe0d641b690910d0e49dc0838215021e09bc0f6865513d10696691805c821b414c5f941078e2604340af40ad805e132405681070349077e2b7889e834b355c01e836d189a00ce81d8032820f355c34085f906da0172056c107005e13246ab8443015a00ca083c02f0992355c221821101ab099c056c1c306d9020e041826f127d020e3328aeb1c4101860178061016e0d2420c808300ba111442380250231020e01783492b9e1302031c6c10b29018601783492b9e1064261805d088611143408097189901761338211006500fe594832f16f500be0df805d00c200bc1a380ca805f018402e80d5015a0aa401786f3007e35b406e845b09da594c083816100e206949c381c3037e23ac04581c30552018c36a85fb0b8e21b485f8ff120160df47ec40638a1a116c84a80a90386423c0df856f03be2aec1ac85c30d7e0d6c2e58063109e1bac14c808312150a6659d80838e7a18f404141a5a7ae4f0418b4161804a06b408b4107805e018406a82a9007e35b422d8c208107352c28389c880c71fbc2c287c318d228ac4de403f815a03541548061005e01743798531212a070c84781bf01be0abc0f7806b00da0584af581a5220a13d414c8825270e15c41f883f3107a15446d8834b0b1e16842dc888301fa00fc03196bd1d3e3c3c7c380831e7d018e8038f8d1e8a3fb4752824d090a018a01fc03f019337444be403f8a62037cb5e838e805f018402e80d5015a42540e1908f037e0aa406f85ab00d6019403695eb220a13d428c8825270e220c82182110002041c07e86390ae2425405482a92ace0ddc35586bf06b203241ad844b065200fc017956b071d0ddeab386df212a02a415490bf0d6a171422783831a661b041bb4383a00e3f9c1bf8fd086ef559c6208d3306ee0e0a2d5c2a91ada116c276852d00de107c9c388248a330354056908f09810e0e36d90af105a4eb46204377994617642f288f286531b7c5e3846d0f7231ec69986ea80c3017406a81bf05520efc1de882500d635b200bc5c3002e085202ec0610de60172144c49918d1017605680d50386423c1c185ab05120aa48dc8351069e0d4c0df86d50b6216d41bb866120860094223861901165af48d889a706da0ca402e8519196d19861cf95e504290a2603083830b56035415480ad23720d441a79095037e042c36a85b5042a1984b0c82891049198614c8c211ad90ca63fd87c3133e0ca42f083d5115116ae06a82a9237216ac36a438380c21bcc1c14083858a020a1c7cff923a23c447508fe91e823e246f08035080205941268b5e870702b406a81c3211e0db403090950cc20aa44538c4d004a00ccaee84471ada103420895ec806700cca9d838f1f9a0e0c7e148a7821622862a880e88cc3035410282110b9602b40e1908f06da01840df9095055217ec33088892bba35b4a2c845b035a412489f84ed00de438a330c0a9092a03fc2a889a706da198445388a1150a28243a74661934e0db44ec88a716ae36145a8416f8f86267c1b1816f08d9135696b966b0cc23042030c0ad01aa1bd415488b1116e135406a80ad0386423c1b690951172042c03095670065018606a80ad004a1bd445881bf055231442228d6d0daa01bc33b88248067018401948b989aa035405681c3211e0db42608c4c89ab035405682a90dea22c40e1908f212a06fc10884d5116f1b548dc45538aa618c43198a7689ab0db426a853b8d16099a26ac5cb04da0db44bf80a9092a03fc34588b70a76135445082c508da1efc3e087f3106a4b948ba858516dd22de1b689d90a7613541628b39169644b45a848b1a11e06fc2fb84c1115e22c41a783772c3220940338445141922c62e18d99000238946289458915f193c32b8824915310ac7e6406180c23f241c28fbe871f0e3c1be8fe2914f266c29d48a18a7613541b0835d1375226e1e4835891171fec8298cb6911308445278266910735240bd89a481ab06fc06a4797909e1bba39ec63d18e51cb63158631187919d62fd85c710da19747ec41738bf6171c0b9446f8982559c2938d331f6507d61ea846f18d1035606a86f303e9154e5448635180d0e66045948507310ecea3f8a7483eb070c05680d50aa61a9c6ca81f51352022c3aa8aab10da521433a83b28d4f0efc344c571028107d605685530c16022c06a8d951556521433a81f5073119d682f863b92ba315c27e89988c2f18ec3cb41f59b2a) (ReplayFast.packedGroup 6 0x20e27588d6802f015c84a82a9005e495c6b4800b2a52070c0df9557002a17ec2e386d5098e12cc00b90bf1fa6241c9c382de80c30e5478b4057802a015c32e808b067a52140e1817280af00bc02b82bb002a495c36a80bd03862aac05481bf217e2b8433b8329134e020c03093ff233a0354413880b0f821fcc5f9808f093a1d6c2e69268811f2ffc9488a7c8107521436094851b76479c01384b5011d015e00a800b005e015c0df80b7035207ac353829c80af00bc00a86b100ae0f240df8d530572070c44685fb015a005c691918f055a4a5c9ea821480c312cc0b6806080f718fc4884057857206fc2d98d5329c200ce02880650261005e0418015801600bc00b82a92aae42540df925703860364a9480150116209403384b3098e00a423080f7121d0056005802f002e555c1549257212a54a41d3803301b2131c46b80f7005240ec00a4033805e005c15481c324ae555c02b8033270e01ec1a791d280f7170c00084c706da3132019c057002e0aa40e1802f24ae4254aab800b16d20e9c25984c700f6135c9eb802916820324019407b898e0c5c1148319029e048c06c86590a5e156481d921904da03dc1b6928502e22d2202bc02f002e0aa492b90950386555c2e58211040a12cc263826d09ae0dfc01993871a46111c44440338656517200bc02f00ae0aec05e925701b20cf400b803306a212cc26385b10b6a2ad40d24033805e005c045948500ae01ec15d80bd0386495c06c803281ab0c845c44033867a12cc263838507aa40ec07c40178ade01ec0178057057602f40e1925701b2005c1a8875d0966131c07140178ade01ec0178057057602f40df9257002e00042e1865b045600ca047c6db03da20b2019c4c7180600ca00bc56f00f606fc047801727aa300c6264017842a005c94b8c0300b9023e0178057057602f492b84c680f700bc02b82bb017a495c06c833d0422081425984c7156a023c03d808a811f0cf4a4280f9117501ee017800b067a015c92b81bf01b2084410282bb017a12cc263820b0356068c5278d05270e0f6c06a4057867a002c01781330d6603c402b80df038606fc05b81a902be056493b810f02260004106871322fa4edc3058593069e0d1c045808f290a04c4276854500f6008c21f875104363d441c88f5280f747447d48eef1f5e3d5c7418f7302ca0fe4869405781b203c415c81c300f635f425984c707aa015c071d163033d01ee15c81c3037e03c4359800b005e599c9db826f000201ec04796b3295613b4071407ba76e0004b33826f01b219648fc80ef02e201ea0cfc33d07a20cf44838419033e39fa20cd4852d0a177c60543d5867a0f4601381711f6903c6017800b01e207ae05b81a903d503c635886ad067a00bc06c80f1068e16bc2d395cf0966131c55a964d034b0cf4045948516e64ab45ba40f181b217d42e586b10d5a0cf4005802f057206fc108820502ae01ec045927901e243e425984c7156a3252078c05102be15542ab81a481c700bc0459485037e036419e800b02620564a70855721f2317c07884b311da23bc4878ab9120501ee06c86b30cb2196c6a991f907a2057c077924300a2009c07180650692348c09884ed092a143442588d6801700bc00582a92aae06fc92b81210ae201ec37a861915c21b541a4834f0bee170c262800118990e9e093845b079213ca1cac0e71d4d0e3e75280e71e290dfe03793fa84db35a418c814f041703dc6c741db977e4b5c5ec4083820e00a4041407b80160aa40179257037e048403d86f5115e09b40ed83bf0d0a1a1c1f880472679076e005802f055206fc09095570386495c265807b0dea1944457836d03b6135c01484450729076e00582a904da00bc92b95572706132c6b481c3156a2c9c59b8b2511ce2cba03dc67f0de9002e0df802f0dea00f4005820b07aa022ca42833d046210641ad8349068e0d2c23781db15560e3c1bf84852b4e2d9c225855d0ba213d42be807b0fe60e9c65544859f763d642e883c308962e820edc35b017a11dc1b282bb29c20a7c08d82ad09721214ad386b903b617445548cb91952339461b44b99f763e941c68d3e855b1c4c156446f8b86599c92b84c9000212e406c80f90e6e245220cc23101160cf4ae781c3290a0e3cab384c11f2e14647aa43d5837e0d4a105c6f500160cf401785cb0bee17e420c81bf06a6022c1ea820b06b60d941a4834706962aac1c7837f0d16084423795a716ce112c75584f50fda1fcc63d880b019a13fc276850d21b9112e5548cb919524bac5b8420b8dea0f5401781bf00160d4c118808b083217e42fb85cb067a573c1c785a116ce0d8434583ed274e0d3c0668f9119e6112c2cb820b1e4116867cd8f590a330d841e143d5805e1bd40df800b06a6022c20c85f90bee172c19e83d506b60d1c1b680bd0d160aeca708211053e046c23781db090b32c43228cb483b7569ca8281db090a1fb4ae584f58c8a181a242cc3719521404225446f9f4a3ec41c38d3e87ab022ca82833d2b9e2aacafb838f07aa3e6c2258eab0c8a1fcc303880a889738148128cb886a74e1c1ba8b8d079208ac033806b00a20d4a20cc5f90bee172ca42960f2d0a022c9c385710c320d241e495cf07c616948f390a9105a4c640df88b2878731c44b08b96874f13fc405439998c618fc633429d82be1c4c028829d00ce)))) (q (q (ReplayFast.packedGroup 6 0x2e2a0f5c001040a002c03e841d06da042625984c7164101f60058c1500fa002c85180df0006180c20e82a70d4e1bcc1df93870c7219440848e1b0a5a57b4096956706320cac8584109879a07bc10280012536559c2608ff91fd210041d887a90e1a294c04c839e813f105430d407d80163054005800300fa027c70d81090ca210543b380250cfe0852084c5711c362e3430c822906920d3c1e280710ece00943798215098214ea04fc07d0016428c02980030c06107433481ef013e194c11586f30cfe1a1cab384c10375027e00590a30eaa005405486c10006107424286f3094d01f600a80a90d82002c8518053000608041028001047201f43798685073e428c4bf86510c721b0420e849502121b6c04f882d1bc61054b3a81eb0f86276442e899e896b378c18c427f88b6226a0b7c3392ce901f62b88001040a08040ee90a3000610741538485171a1a4c30c86f308460eac570897f05a60c6403e84950db620b43dd82371bee05bc4ec4239802a02a400590a3000610743aa93d50de6122c25a41bb9e8237847b38f8900f206ec11c827e89ab0d241ba44d38a4e38aa265c49d297e0b640c391c9272912f63ce81eb8d8237dc8578e1d2a6a323c0f544b9a26e14bc8268dea896b1b04253c97f2ace37dc36d85530e0e135224ed3df1e5213ba245c3c90f3512162b88d8a860b1fac25e88da8007000c182857a872b1e74829438586262e8a1bed207297d0c160058c151472000a0cfc3631781005684e800a8007002c1538003002a1b4c0f08c152af5005600580030ebe10741538305033e09b46c886c10db620b43f780150f3a269c6fb419f860a000c847800b0ebe107415383851352067c237832b0d8226a436d882d1056200463d848b072a212c1de837c88df0a9c0f6865f03ba52fa1cac9b711be49d428489b8870b000c22c800b0ebe10742b88d91072a0c0c1e489a70d7e143436d882d10561fbc63d80151b0a0e144db949516b10e1636d882d0fde16141ad8d0c860b002c001875f083a11bc1c289a9060a127462943858ebe0e146c8879c870b10741c2830488df002c001875f083a0a9c23789a906ae1afc36d882d1002122c253446f8006115c005875f1a710d5e22b8def06ae4e4a14cc57f0fe620cc13d86da83b709ec6fb40038016000c851856500160a9c001909d01520a641c2841d08de1184a3792e5105a1eec0ed446f883a15c41d386c10db620b43dd81db0fde15fc2c292690d420d6c20c8405077e112e37a83ed086e20f220cc7bb08310a6614c89a90d4e269a14cc00b083a0c1414c844b0d4e11bc34a429980161074182848505324b944168801094f2fc45c08a6d17da1a3c5f7439988b609d214cc00b083a0e543548303053214341cc902325c90e6677c8db30731121620e8485093b1b04245c6db2b4a20b43f78ec2890b1b0420e86db105a20ac3f787c50afe16142ad86a106b60c0c22d83c9053214341ac836f09163a1a237c6c10db6569441687ef24d2326c27c8c6a88970c14202945b1c310c161828e071bee1b0c5f64305860a1a6c3618e051aed0c1636d8df7105a1fbc1824405aa3a13e42828c1c860b1d0470392911c090b2eb45800a833f067c3618dcd1b09067e36d819f1bed050618282ca8007002c20e82a70006050436981e10a7e15bc8dc8a588283002c001841d054e050413685710d821b6c41687ef002a185c6fb89a7077e0f6e9c383d5907a041c20991788283116c0a089a9134e15c41c8c3bf24364d3c186c41f10790506005841d0d821b6c41687ef002a37dc22586c107aa1b6c41687ef252216144c9835b01970ef406540158f861fec9488dcc8007002c15380150da6078418694fb03b256f40c2856d1a0a000c2e44015801610740a083db07221b0436d801510590f6e0a086170eaa0f6c00541418eaa002c20e86c10db620b43f7814107b61014225cbf1178a141c4e083611d5510161ea84050a0e1da423f8bc0880b1da423f897287b710746c241419352269c1ed83c10d52050200ac9a70f761f3c00a846f0c5e319c64b8405089511be5448a95125e4dec08e835b094e478200ac7cf0f7618ac3198015151a2a64225d1e109a64dea21fc6df0833119c5e043db93520e5400543d592e2141c5df43d18cf20e5e2118732802b00543158633023a2a621cac2a70ced0e461c8862b0c66297a1c8ca5b0c5e2e721c5cb7f09fe2de21c2c3850c5e18cc5f8438594e618ac536437d8a1a47f21a8c2170236203a194d1ff24c6213a16fd3132b6d0ab66998fd084d709ac53a429d869e1ca48fe426da0ce07b4096423789aa154a0cac8d7032a25e2116c88f0a0624220f6c06b045a49620f5d535152218c453d41ab97fa08dc53a41a58a1a18e414041a391d2076a0cfc82d0ff61f0c9f98dcc82e72fe45db8363294105c6282920a81d703ac810414f862e49641a1413f8a0a2eda078cc170a0a312a075d3b101d638e2077c9150c7a245a071c965155e18ac55340d581aa29d206cc34f06e9032648a94b71221023e064808f1ab903267c88d3507163e5a056c13f2bba0e6c09585452729023e1cb837d1a6d015e2db858480672e7c10d8aa6805f463448240158c5618cc499400b80161bcc00a4017806616ca00ac01500ae0aa484a802f24ae35a40059529038606fc00b808b104a019c01485fb0b8e) (q (ReplayFast.packedGroup 6 0x70c15481bf000602b4494802900f625fc1358aab17fa1ec4413881f109e1f043fb927506fa0d4a03dc6f3000602b401481c306da07d433a40298076020c005816f0006423c06b807b0366235c93084c901ee47f4920802880f702b401d81bf0106002c847846f065605bc84a80d70386000c379865d057e21b42fd85c71d4e018407690590aaa01ea056c0ad0076020c0e182a901930f2433b830306da1ca41bb40ad8076020c22d80ad0de608e2056c0830076116c1e484f3211e0aa4005838503d6073c01d8083212a116c1e484f3070a47a410b811b000606fc0e191750ae202a414e85c704fe0d6c05689c9187a142444540ad815a1ae49328254815b30c44de8723154d01ee57e900b00f6245a041c1bf0386000c041836d03ea02b437985270982559c15640ada36209ac0b94083800600ec0df81c322ea42540548053211e0424001800b00760aa422c81bf04da15c435a908f04a6085c0e186f30b8e17ec041832b015a467436e86d9034209dc552408380060aa484a93b303d646a480e8001010502b68ba86f30b8e17ec10b832b06720b5415f919d015a0d6c23a80c9204e0f142978555071e0184409896d0c7e1ae455240c986b24a6c30c40ad84d6043201dc003035606fc0568053019246c40e181f515560e64118965f22ea1d541a781d90075032605d8014815b0b2c0d5800b037e0a9c001829d002a58cc0e1917507364984239810506ae1afc06481cf03ba0b5c1698001040a03a41cd9633075602a499080ad0882052c87140c988e658cc1d584570996019c035872b005204ac06b94bf09de0cac2a28371019100ee61889bd154e3204658803300760dcc6d7414b8a8a062c08d82e1029606ec18285d113850b868ba814b05c20c162848bb685c3270c17089c6837730c428489bc8297052c35c8bf2829745d43aa88270e7e25e41d9814a8357000c1cc81c3037e54143aa81ab060a1bcc0dd41ab97e61ae41f188b503560d7c4c489e718450f8e35c87b125b61fe41af8c371876305c2e89508860b534c5f986b903b108a6555880b0fe62fcc114939d25220c121ccc3e3037e070c3aa800322ea46c421f86f3073110fe55585c7101604343f9939d24d22fca20cc6b922890f8e0df81c300060054054805301760f8c8ba86f302110f8e00a800b017615c40df81c30bf60f8c6a280672baa4cf21f1c1dd1a890e66a698979176e2fac2a18bc686fb32146368c370f4e32a21a9cc8118d2499c6534305950230f2114c82710161f043f985830d4215742358c6c806700cc65a420d990a31b424b8ca882e72aac0b98bfe8403174465441d9a0a206ba0a6c14d17fd04260d994d304d604220ddc79d034506ae60b84fb18e9068e5ff8bf303562fe2084c10914e905ce5f98173178d05365f984b317f22edc4a58bc6821325e45db81950299003e31a862f1879000e0df81c30006003c2fb81d900161b4c0f084d8801f003c00582a7021207b400181a30de62c64136802f877a116c01784ec8347000c379800b001e04240d1875f211e116449486c1083a080426481bb0db611d46c2882d06b61f0cab288f88347003c08480031632002c001800f083a1bcc49486c112fe559c0d187c31bed042600186f30212083411482378992560a114c00b182a0836001961100061bcc007800b213a02a4435841d0d821b6c416820d1c0e37f4aae420d8d8206f636d882d0f761fbc8a68848821306f40058109092a3054007875f117e1d54494841d08b211d41cd835b060a1612100cc151f5906f6005800f021210743af86c10db620cc3fe882d0fde1d544948df7135e1b0448f8bb30a12457c4df41bba9ce569433141b786e62c22084c00f001610741538109214612cc3608929036e068c70341b78d8224a46fb81a31c321b0449486db1bee20b4415880118f6068c5f688df0a0a0e6463241a38db620b43dd87ef2b4a49a46418c3303e631aa084ca3900161074007875503461b0408483ab2cbd04263aa841d0211068e0d18dd912be12c425281bd188a300427e893c83471b044948df7130a251ca8686da821324a46fb89851302509c4c9407d8d6e209c6fb87c10d3a1b0c21f400f8016003c03e875f1b2101f6001800f02121bcc84a807d0016107415384c52706068c0dd8d2b000207ac19c80d7036e241a0ddd68b074e2d720d1c67f270d0426353800f80fa000c005841d054e0af40f7800f02121d7c22c805303461bcc2b881b30472149c7d684c903d60ce48c981bb207608341088693253612220f5ce03063106ee06b812d09a5068e084845900161d7c007807d000610743aa80d909aa1bcc69c8fad099212f402e863918a20df45c6410980fa042484a80c1001601f42598109212a02a43608003083a1bcc1d383e30db620b43f787bb046e068c2bf92690d421062084c00309aa003c03e86030016107433481ef021212cc26381eb042a4cf43898067037507ae03e80030016135426380d904225a2c37983530d02099a084c20f041a04220ddc22b0375003e03e80030016107415386690402081400081eb0ebe116402982290de606cc2b886b505a60b5c27582390a4e23fc6f28f8d1e2a3ee46b2800f049e1ba211cc48506060f2473086510a5908a60f5800b00fa107400193d50ebe014c00082050de61d7c0d9845903de1e6c2459385025e) (ReplayFast.packedGroup 6 0x41b442590af089a41ac31287fd0f8a097487a818f03261c7c406864d06e61d6416484908b6b2ea45d8847f176916c65d3857f1751164e4b38ba71582164c5d445aba1fa4b922d3d2511591169670f88848b430d8c2354597958a0ba4594437ba8760dec9b3459381621f722c8c63903d915fe1b084b889d718fc275457d812e111a16fc57305bd13d6001802c85930b2427a45658ae236721fec6bb07f915663598af880b30dac02c45538d9619aa2a4c6290fbd055e0ab86008a8b18b497b45438d7243120bfc5050a8505460a8817e82d71c5433e403182d600c229dc06f254914bea318bb68a331b2c67044f584b235d2275c6c50d19135610b8d8089a70d6caa644cbabd614b2261c22723ea49646828006897b18fc05044bb896e1e4225cc4b10c2512d614d913727550f8e28284b106ba0f8a254d425159d129e9a4846d26f60ad457b448b869257b2244c6db183e20b2239c62f0c5a298a237c0a1242e110631c94a8887f2f445e98bcf12ae2ea2202c9f705e62b321edd4f70f16406413d8df704f6530436d81c1106650743fe862711e20f6a200d55515a10f5636d882d1056200463d83d51bed0f8e35b87b1105a564c36d43db97a2189c5d443d58dc6505c3c58e4b1ce90f169928d84878703fc57a43b38de617fa1d8d5690c2656fa1d7c36908e90e662608118871f2524a598404870b18e46f4437d864a36120a6c37d02990dc61b88a410c6a2b8a1bec62f0c5a29221bac327064a24921b8c62d0c5e28da1abc41f24390d4e0c18070860b0f041ea934e835706ac6c242e1816228ea16ac4b105590b4e8b8815e81130bdc46988d101122352165c4b126f50afe2518fca855b27b41768b26853b26845cc830b16b509de15390bf1b1a4d6a12ac8a50c46228a00bc01729c105960b289fc846329ac3148be684531b1454e41ed8ada59320efc5dd23ed05960b28bfe83b3000cb1b41c399c645320dfcbb717fa0eb45f041bb838a18020d5c1ab181a18d454641ab8c5e18b453b41a3800629e20d0cd61226637820c5d3132b8505ce61a8631195d05be001899482cb09e453a4155842e0eac8b7414d94aa18d45a1414b829626b427d89888297142427e8c228257306c1768108821b000c0f4410992360eba082cb2922622c72005c00b13a618d4501406180c212ec250889680c3284c2548898802b116471d400f801e2a0c3168aae801718bc31689cc8007000c00a80610552002c0df86d303c253ec84e853f0386061485f832b066e55ecb06856f2666423c8518d8d01fe46e422d826d03be58642e485cb01c618ec555826b0c72196425c881f101631ec38281051a661bc2082c0e30ab2108c90c867903ea222a039c5e11299018600a800b054e1b4c0f094fb05b606141a0827111025832019c5cb0b8100be4bc8323171100a690c83f0802b0054005909d037e0aa401480330de600bc0909387077e194434283f102a6011c25a402f802a06fc01980290de60aa4030826d03da00ba030c00b002a00cc01486f3270e1944030816f08b614b490d4061806600a403093870ca2002c1df80df0de606fc6c895670c060af41e6800303de0abc2938d3309820de47fb8fe708020ec43d582fc80c3002c01481bf213a36440604033802a002c84e81c3037e0aa401480030066495c3af8061028a2fca030c571270e0efc37a883d083e104c263930d02aa1562019c003038606fc0828033002a0184847800b213a06fc154810504da00a41de845b03da000c436865d03860af4157965302120cdc6f1921900e60b5482583ec80e706b4012807301be07bc2e385fb1e2e3a9c6b382fd02ca1e0c8744109802a0184847800b213a06fc08281c30cbe47a40ee82d9273217ec6a7406180520054005909d037e0aa4082826d08b6419c1de84ed03da000c436865d038603048d4846f06ca560c19582bf00c249048c6886080c315242e385fb00c104160df8029077e15c41ed40ed844e094a066d3e90c4a5082064cc710a0e271a041c81f18f63be200ac08300520054001800b037e428c84e81c301521a9c8b680cd0de64e0c06480e988b60ef427984ed20de054c06ad18d07e1032606a80c9178d03365ff8a7517e62fe45c48bfd2522086c92486f6819303345b0408380523a6400ac10501da06fc3aa8003005203a400a80a903862aac8b686f301a2559c3eb881f0f7a421c82f808301922d840564105802a03b401486f3017608da076c02920be070c00180e9037e44240d140e9805206fc35340c99332268493389b4815b312c62b913118c1020e5cb8b9924ce2e6a03dd43508d500cea9181a28053000c01982a9037e070c01490950152495caab807b02421bcc0a6407b805200ccaab81c300060aa484a80a924ae0e9c0a686f3098a4e0c2938d3303ea0db47e8405da7be46dc0ad403380ba002c0df80290462427405481c30ebe428c001836d03ea24a425984c71eb60f0c01981af0fea1f04234846d08a203c202ec029000601ec041800b037e070c851909d015215c402e83752bee45d406a8aab270613141a783c90f62202c2938d3316c2213c3f98fe718da31a46308c4b24d21644853405d86da110c261888d00b9020e03d80030de6002c0df82a7038642744d380a901aa03249ff822880f700a4ae781bf06921a2201dc42b166100a601d90950152))) (q (ReplayFast.packedGroup 6 0x44c0ab81e70ce20d061f786170682417c19b853e8683000c20e83ef0c2e079c1cc921900d20d0415583b91b9d0fbe51c92e5105a1eec35c83ef0f624c64a0443ef8c4a1d5a1a0c41d14724b9441687bb0d721e2c1a095750dd2185c3d883ef0c4a51245e8467183da196c32c839883cf107451c92e5105a1eec35c806b1c36034c3c582d91ae6127430b87b10c5616e40f343ef9b0a18943158c6e87334864038828500924a1a0abc00314721074a6f85b107de1d3a089c715000628e408a84c1083a17dc33886fd0ae617dc0f086d30006107410880c50e7a15bc1cc81130a7e2c1c2bb945f1c8657cc0ab834707e91bf608a841d00061c542fb867103c21b4c0f686590cb6130410880c50732044c1df945f1c860fc2338d08114721c7c2d883efa8122104a2941158ae617ec379811482f31b6cb2d882d17a21eec9a48bc2822b081408a401984f6006470e855d0ce21bf45be411580061c5484085730bf60a343a88a3907de05e435481151c3647ec1138049013d05e6001871514721d4484083ef022a386c9de833702f10fbe13d841d0db61cc44154179844e184c39c4115800609ec20e8715147215cc2fd87510db620ac63d882d0f7642043c581150e5637da089c0d3022605ec16c41158982000c10880c520be0e6408a9387077e05e40da863907de0d6c7178de88eaf2f44a248bc28ea3000c13d871514721074a6f85b10e9e1dc4a04474f947235ac2d847158e2a17dc1ca87418dea1cfe25f95828e7b000c3c5905f1c1e4a0c3ed8bfa872b000c20e86dd0e7a12fc001841d08b211d4907835b0f160e6c1ca473d8dba406438f928d00c70d7c031471f8dba53dc80c87d88e2b15cc2fd86f30e2a09ec80c871f00061074ad28717159d1cce1b29387077e244a398c3d50e571894391471fa03209ec20e86db105620b43ba87150ae617ec10295a50e461c7c33f86f88e471f1463d901904f62f9c5e88bf5221e144c1b9832b15aa124238fd0f90e2e02a441b8b848e2f15941b283bf07e7090c1f947158ae617ec00186f3083a0b2680c94f704f61b6c41687ef0e2a1b8c31882c88e2b1f649348e748e2714145de470d97d22f144b18bd28e0f09eca9f86db105a1fbc37884ff24d22f92378c82d0fde170e9348bc0891354fc244447f978211fc5dc45b584f61074a9f86db105a3a1c37885c30b691bc6a2d8bc08dd3594c038445f8f761dd43f786b90b02530c159845f104116e64bb8bd319222f120cfc00329be10740cf928d2812170c2dc419f8dba16d46bb90530aba067a1f4d4df04f654fc1f487d882e715cc2c085850aba18ac0b946dd8c561b663188bb48dab0efc1f646958ae24d3a346c0c324dd19de1df83f08cbf0fd441d815e808f0fc430c861f008e4f02256c3a70d4d126e1e085230a4a0fc402380710ae24a8a186c30d0c310416372810516f1118e5dd84f71779047691286af0239101e3eb94311aed0e5e31e92530ce60e5c42742d580de0eec6fc81d18776104c1f6412b940e0bccabe411d87824d3cb158e6b0e2d041618f87b08133179404c4101ac8a4ca204cc6b90ae60264045810500064b3c0ec810122c20bb461595bb13e2343c3ab862b13e61bcc4ca41018132022c2b9810503b2000c2ee92cf0256047416882ad020212b45964101a5ca20b43e78b2b163a0404596411d820a000c2ee8d950132047416a92e4823b20b404585730de607640e8410581160264a3d811d0842144427b810505d224e434684b725ca42bc425882d0c720cac6c993ed1469041608e8421096e04ac04c811d08420414a3d84f701164b944168681128a364c5234105896e4b9441687cf0209047608e84a50b2d047604c947b011604ac972882d0f0e047417489390cee13f46c986811469047604c811d080e29c46c24407a8f613f44a2411d8c561bcc4394101823a35fa04cc12b0ae61a540458463080e184c32f80990201118e04586130391101e001840710e618ac704808b0d2a1b0409585970c26126c99292e51bee20b42838a3308c6291a203c0031c1204ac04583c10d2a586430985db264a1bcc2108407095a13fc1748c8f14691b0e0f8926482df05bc43944638fde141c49b8cf108c6207234ad05f0255101e3608a470c664e4470484070a062512203c6330d72323cb208495080d069685881a51095074635c8b2b166a2c744a2862b03a11a3655b8ac906162b1a082cb2b020a2512344c55d0df91a0611385648cef1e2c3c44675844e053a335c55d2285197e1b290708ca3589c22093088c270f0408f872f0d5e1cc20f3cb0305962bca095c613000619842f2865f0c26000c04592cf025619440f39161055219968f78227029e09c45c64663882a121232fc65f0c26000c330cdf116490b2e1b082ca8cbf179430980030bba365415685c32675079e9678a8505da079a0ecc1d90552094a326d26921de1fb2309c7e10bca193432f86130841197ea26808b0a121944404878b11ce382425f84590ae211d4329c349023d1946318835f20a51936a1e89388c47144c83546138d8218c41af84b70b29182e36284a10db620d43f485130975181e1d582170c3d17364fa82f7119d170e3628e928b732b14193896a8b6f2ea43ee8ba6884b2f5c4f542c9a032231406f946303de259c4348867175a2ea421292e50d8a144c6c288331056) (q (ReplayFast.packedGroup 6 0xd1c6e54063803210742bd8063118a1b04ad287170951018e082801905e2010c0f0841d0af61b4c0d892810c56018a021c0430de600642bd88f70aba1074940862b299220b441987ef0ffa1c141bd824a808700641788105083a055c02186d303c21bd40d8c4d917ba12a2021c01902ae107447b855d265220b43f781b1008638d20d8c8f702ae4ca441687ef0aba4c8c0bcc2371189055e25b85a6803305e4379815700320414adf86c50da61074a6a84a10a261b6c857884b105a20ac31c832b0fde1f140d881b72ad2196c9c39583283a4a9c1ad8e4f08f60f0c93e920f0b7e2674167834f0a4e260a0dbc41d0d8a1b6c41587c50da61144a3e822906de031c6f9417982ae56fc362841d0dea12940bc873f2ad20d8425c86e10b2905e625286c50a5e1b7409a4157820a00640f081570da6136420e86f320324b94416882b0fde31ec8a68bd117ce45642e0415780320784082815702f2066e2b789d1069e0d1c9ad41798dba1bd40ab8aff14721074972871f1059055e37a801903c21b4c20e8157033e05e40f38115068105e639f8157872a055a095c6d303c2116405c8e4f144a42fa00cc0190de60064095841d15fe066a095c27b0032107409595bf094a1b6c41687ef0f7605e4202855d2cba1cfcab4836104ad05e636e83b8825704ac20e8179033728e4972882d0fde1eec13d81b70a660d845e9819b0dc251220dbc47f1789067e21e804905164a1a0bcc73f003104ae0cf86dd04f6006420e84bf08b211d41ad8349069a16143f987ef1066205436d84a50256047c21f412b8d721e2c1cd879d1015010e1b08580803310740218019036e0f44025812a80bb18e49c3404384f6041420e81b72a7e00640bc83d50096010c97295a517a239a45f34043851a4c1402583cd026654fc0f7823523f6089402e84c11f1237847da8079049e09f4873804287ab06dca9f8105083a15cc260836d0dfa3f4a0bcc019036e54fc13d841d0db620b43f7817900961c3431587070de248ec1ad9291059256945fa42c9877e4d6a0bcc6dd0b6900660db953f04f61074840801925ca0f540bc882d0dc618942bc8acf08be2f0a00cc1b7083a0b2426080190c26417a00cc41d2a7e4b9441581050a4e401c00c82ab01d90b2684083e90c62164a0dbc27b083a0b2405c90190db620b43f78653036e134c953465385921bd40d380b90ca6239433146538ae216cc329954c8b6755341a485b304861e6a1dcc6db105a1fbc934813517610b2620e901925ca20b43f782c9229a06de20e901925ca20cc3fe83b917a2073c0db8bf48593107438b82c88e7336348e9469d94721b04ad2936b130a0bda2d1cd8d2c310bde3958bc2820b041417b85730de618022c8d5a50ee22f0a17bc591020a1a7417b93830d82168c369968b04ee044c212467f8dbe1cac62045c3a7064b9441687ef0d82109431887710b850bde34e82a7213a1d7c2c892930b45018603082f71199164634e909d0176428c15380a90b2210742d186d30ade4b8433f87318d821cc233fd09d017613042b9836d0d1615bc33f86d3054e46e42e4800104cd1cc636f953f0db65694416882b0f7631ec3958de90c724e1c424472ba5ae59ac5e447238d42160234ec1050cbf15cc0e5465b8a5e56fca6a8513162d168e2b981050bf9164608285730c0104ae09595bf29aa3474ab44147828e0bcc49d448386aa187a21dd3b10fba22f2075c57301d61f621e8c52f29aa1e7cab441138c6204d2082c5910906044c21d810507a2000c940800316aa38d21e8c5910de6000c082857b083a044c2c8848325ca20cc382882d009615cc2fd92810da607841e884a903da18e432d865926f247e4211865f2b0516460828fad0906000c20e85a7046e38d41b085910bee09ec47b86db0aba40c22c8c4ff000610742b985fb25021b4c0f09151263618e441681ed0db612a434e8e448907041400188c5000604141af857b083a16442fb848311ed1646001810506be15ec20e85730bf64a0436981e108561b0441f85a30b2212a2082c10502261c5421d8573020a044c6ea8a390e2a06a493780a9009610742fd86d303c24b942d8882d0ce21fbc3ba8003041e45346d69305159e486441b822317091c5637a868b1b5916c60358e1b01a6017416c41058226107408285f70dba16c457f8a3925ca1c54416471f883a1c563f785850dfb0d841af8ba68b630414244c5f70de90fbe05c80d310f20b620d3c0b9034d04162b985fb0de60fbc20e8105147209ec24485b106be05e2082c3ef098209ec20e848907de15cc2fd828d000609ec089841d0422041415591fb2b6a4882244c6e50dc21222082ca390db620b435c85b10e9e18c43b8810515850fbe08985730bf61bcc05c8399040a406413d841d2b4a0ee620e901925ca1c8c41543998ae219fc30c83492a99045668281ec8227000c20e81130af604542fb81e1250218ac1cc92e5105a20cc38283d1077212a21e8c62b0c7a0f421dcc62b0da615ec875841d03da55ec31c86b3055642bc3c5850d1b0a486c96f84fd295d0e662bd90eb118a14241af912d0b2a0c9c3628ac4822b15cc2fd86f3022a000c089827b0af643ac20e85a70a061b6c41687bb046e38d41b0944910f622ac23641158006044c47b855d0af6107446286310531044e001841d0e2a045436985f703c2) (ReplayFast.packedGroup 6 0x15cc8b6814b01a213fc0908b0b18fa32ac0ee8b9a8683018400c8bc686530d845e342d78c7e4b2a16ad31505aa346c83842b3acfe13a214cc36118e509ce025883f0846492a12bc4ab0d920dcc289907e846f3aac11b87f505661f042344215869e0e220eec2a30d963a220eccbeb178e1b940ec957f26922bea0ecc2b5297906be35c820d0705058665484c12ace31f47e98373068e3fa20a5c6b9070503ae2148a9e816b12ac2288513213d020e0fa83990982559c7e4406181061bcc041873f0032020c03080b50e5a12fc00186b90ae62bfc2e385fb291603ac22c81af08ea0d6c1a6834903b205840a588270f62590481287b5102a30dc65d846f197105860ee84bf08ea0e6c5118e610556148c85f807105ae05820ecc4bf00060854012903d05b207640a5905283b30e6c51185231bc506be13985730b8e1cb435c845908ea0d6c1a481af0296590461b9245197506be1cd8a231cc2148c14240eb897e4c0c23e814b197d02d639684bf000607842b78aff291602d422c814b08ea44ec1ad89d10b96414a05ac457241e0e6a041c6f50682020c07580b5000600640ec8d331fae522c35c81ae83b3000c167905f23aa0d94af5918d274d03ae2b882f681070d040418061016a00641ca829900060064a4582df29a61ae440f8c7b051a02a412b82ab01d6475469981d923fe0dea075d4d3248257aca668a19278203ac3494257a9a61ae4001948b05be209c3f487d720f202a4569825708ae0e6c9c9849507560ca499688372b4d0a66001948b08b20a641558239847203b214ccd550532095a1cac019016a01841a083950ae6197422185c70bf621b48028399a022255465643958ae20e5415591ef1a861be21cac0030f163554396825686830184041856f03c21b4c37a828d0bee11642e291c52275020e87c8082835f2fe45fe86251c15020e37a8341016a000c00c948b0d72534c04182df1016207c3ff8c7b035e48e40ec8257055649d41bdc93d187506bea6986b905be202c3f981ae8107018437a8341016a000c00c948b051a1ae40419239072a0dec12bc6b904ae07621cac2ab044e0c748fd94b11af24e6c0874257a9a61ae440f9087127a095a1bdc631182e30a45728b8f186e308c151866a8107534c001948b0ae20d2408f86191aaa18e414c8d330d72020a1a0c6d303c217dc2b78d7d0b890ca661d8d4d0f222f9a075c5cb01d50bde22c8732835f0d6c0d7427da4364d3c07992232482060c9e04257982e30a45c789892262308a127cc1706e630da075c6b910161fcc93480eb162907661278ca8837b1ae40ec9641155102d66ea806108b2413c24a80b92a9a15cc1a6834906b6069c00c827d0dea0a3417b81bd23fa34cc05a811f031606bc3f68c7b04ad02d669985732a9a0d6c2d9818b035e1fb43fa8c7b0fd243745fe91ff016906f650c81bd2b550bdeaa6835b003215cc2e58399031606bc3f687f518f61fa417b8d3304af095c86e42f78916143486e80b506522ff214cc631176d09f6244812a84af2f545db8bfd04b62f82127cc9d186e3214214876c816b30dc05a879083b31ae40ec9641162901860018060846f1ae487840eb8d72101a00cc0eb000600642b981c883b318cc55141cf8fde2074a938cf0836f1bcc94041b18da607842fb85c083430d8497381738fde1eec3918464826b185423141138bee1362082c003039104060d480b91ca22d4a075c01900c315cc0e64019803203ac0808113213a018436982770181018608280eb003213d420e909d022612cc2638d2b1ac2018408086f3046a04d4099804b034207ec46a852111a104d600c80eb02265a2a080c0eb0226006400184250d8218c4259813481d701843798019083a018407580030052428c08986c114724dacad28bc30a660d846438257138900a62b283bf048608941f880290aa2155c0698df481d7107400c909d2146044c03080a901d61a743798db5020103ae03086f3083a006484e90a3022602a42b981011b6a076430b843b147203ac3ed86d8820315cc3608a390db620b43f781730f3204041af8c088227018400c81051b2a13d4089958306ca154450f4113803211640308d950d821d7c00185a5084a044c2bd81ce822711643af841d0ae2044c37985091b2a125447d847506b60d2482a811f094a22f2030c01903621b0484e841d036e01843af823701524e0c074936b2b4a248c17b4237803206c43608003083a093c2124061836e06c43608105083a018411b81b327061314ad28d6f1e21093eb468590839f142431886c1083a4b94ad287d9105a231c3f7920f1d8506de00c81b70ebe073c125c6f51b5a079e3429386839f00640d8841d27064b944158c7b0d82000c21285c30ee21ce46da8384836f06c400c909d00c21c5c06040618362006400184250362006400185a50c624274153841d2526018414c92e50aba20d45e78be511a21fa415f41b1836209040db8b8d0d0e1bd20dec41f0d2506c60d881b7883a006484e80bb0d8202a4a9f81bc8363006484e80bb214602a40018105083a15c4a9f86f50b461b0412f86db105a1eec0d887310a4e54fc4bf872b0cfe3e347a281f113d906c622d830307921214920904d2c364e4a0abc49100c7073c56a4043a1da00ac04b83f4803300641788105083a010c0f0857b00c638d426383611fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x31c379807b80322ff45fc8bd517fe197403d8019000600342d68bff17f219145ea80230ae6115c06488c52ca617ec1bc80a4819319142ae8a16818f006405986f317fd02ce00c80b300f72f8428b807a81670034001863f0aba02ac50b88c48157115c90d850d00f70dcc42140338de60064001800d00f62ff42af86d303c22f5436586b917fe18f450b88c500662f8428b84550dd6213cac18821092a0a7c6df4033801a00645fe8bff0da607845ea86cb0dc2115cb298081065657cc019839681030b648d4913909dd01ee001806117c213f427d90eb118a1a9c1b282c880c30784369957b0d6601840358525093a380c277406183c2035c16c95bd240e34148c74023803201840118bf9178e01045f581b117a9018600c8003001a008c0308bf9099224f4ac188c480c30034001801917d614040bc4023804601ec0898019000600345fe862500821ae43eb87eb0f7a2b4c0308909103223ba03dc00d004613242fb84590da6078423a957b068e4eda030cbc725aa2f52011c00d00322ffc6138023008201cc5e3404182c22f1a011c003001a00645ff85e10992309c31586d303c21ae422c847508ee02fc01195830ade0e641a3911b2595008eac193db118a48b422183991fe656bc1eb8dd6801b02043798019001a01845e38bff0bc2006437286e3129e2f52006c0810de6020401185730b8e0034055806100322f1c03d80410d0203c203dcbc700f6141c2828979176e06a402595fc815702043798023001a018400185730b8e00640718bc7016602aa020c57303ea0102059c019178e15cc2e380e3037a141c5db807b12f212b40a2407b846e2f1a011c0810de6003415580b30a7e0cdc19586d303c214e404080610006006435c8573018e0324081819f0ce248640668dad0fae1ef4011944915f5008e2b980cd0d721f5c3de80f1004643fc058807b06b60a641f683ab0d2d01ee235807b089e1ba2078c573019a03c2081c08100321cb42b9806103ea0aac36981e10a7214fc1958337018e032435c90530b96202c3f980570ada047c1a789d081931b8428381030ce248646d689c9019243fc4d086cb072d040e9ff91b1024e146c9108727069e103a063c6b918e6312c365862b018e3aa431c863d29d631c2063c5e10c56312c36580c70ce20e5c63840c7981e4ffc8d8842b024e19cc9108c7081670204379800d0a7e0cdc19586d30a72020403080190ae6038c5e380c7016603c4081921906c215cc07186b90fae1ef483c94a3029602c424a841921fe1a6caca952c820715cc07186b90fae1ef483c81f502961254a5180a9016243fc0d4956281e30d8482940c78032018404086d303c2003429f832b178e53f406383370a720aac28380f12432040c87f81450cee34649c341038656031c078921909f2141c5f08103089e11440b5946f1341040e19580c701e2141c08182731342141c195825709321b2c56f963d0a1a19f40644273828a126ca964257939212647598ade8207040c07f934312f103c607893ff2362114424c8adf0a1a17b20dec50506c606f2006c0810de60032020c5730b8e1cb4829400d801a0d0400c85730b8e000c020423789f22f82020c36117aa11443658499008241a403987b916362e943448cba80832f54370836108a21b2c0208ad326b208dc3fc8c39174108de1518543033715745fc404196362e9411b8cba801b020437981e1001a01840018019178e095c02085cb0bc22c6c64582a308a21264365817107fa30f40cd89c884af00640018ad3003201840068bc706c215cc12b80cd20a6141c1948c8b01e2322413989a0865315cc066836108a21b2c5c486b905460f745fe4257803201840068bc706c2095c829862b17fd095e0f080810da6018400c850704ae03c44d08671009616c212bc50509f21b8436981e103da18e41b0801926b2213c36586ed0dd60cac286957517c2486c5db400d81021bcc00642378aba0a8c2a1420188a212648c2400d800600640068ad28167000c56940ab86c206f2006c01917aa00640308201178e15cc07180df03de0af45c480ab05461b2c22883610bc212642a186d70ac2003449a40ab8546006422886cb01be07bc35c82bd06c2178424c83dd0a8605c48d28561001a29a455684ad150500362288cf10fda1fd43c287c1278a11a405980ab05fe21d40064201978e15cc07186b90532322c5d286cb08a212641c182a302e23a2461e86a7197907660ec8a4306422afa0ecc325063e29820d8c36104ad01ce3158072835f114436b408388860db404140818032000c03080810dea0ca4ac8828d0dc61304ab381d903621efc5fc87f3234d05ce6f690a682c313fc5f5408181020d841a040818032018437a81af178e1304ab3828d036205845fc855d046e080463e817308a21b2c1b987a10f8e1fe483f83a50746123c2cc859d0a3e02043259168846f006403086f5035e2f1c2609567051a06c45fc816103bb095c5ea4161abee034427f8715040205820d8c0df03de163c36981e10bee599401281b10ade195432b85c500e20d1c0698e1b1e663de474682d9049a46449ef8ebe835f018437a83412ace000c00c81dd022606bc5858201195231f455084510d9e18cc11b41afaace13fc0d784ff069a18cc12b8a92869b13fc0a541af955218cc0d741138da6078408941ddaace) (q (ReplayFast.packedGroup 6 0x31c27f807b03ea00f4a69825701a101ee65b807b04ae31ca063c0c7147a00f438440ab81562b4a0bfd07d24cd02ae05589fc82c318d40bf40ab845a09dc0fa80ad015617e40b086d31c7e54920b0c1f5015a02ac01e8a752ace058412782392a0a2f541598bc6849f17e407d803d0982559c35e856915b64c44062916f042e2a9412789a1043e305a127c3732cfe38c2055d5670d7a2abc645824f18e60c9440d8855104e429c05590aa84ef07d40568277093e08dc6454277845a07d412b80ad046e093a139c4292025093e35e8aaf19160c94127425788ae254c1b584c91c9e032a127c399001e1622116cad313fa02b4ac881f5045a127c64582372acd08b637a85f9045a093c56d85d4849f17e401e8511046e08e449395050ad2014c8d69311068e149c2608ff71fce377c1ec824e847317e456d42378bf2199a116cbe10d7a1ec43f285f90a221e4456d8bb6830b15a40c285f5112107d60068bf2838718bc53a419fa5ca20b44008787033d066e1de819a833f553c31e850d0a9106162b482f68227181474b40e99cde361206dc6d30bea3932056c6690de902ae31c809f8ad24d3a019c5130065015e10d8f60806714f492e9494805318fc3904021913a501a00cccd11d51003601086f3001a06140108033013e08dc8518019213a02ec6da86d3054e00a402b80ed209636342b98601001207d40df8fc680af00a48518db5005e1cb4851909d017618ec0554029a146427405d8db50c761b4c153802900ae094c8258d8d07e5015e01786b90ae6033440587f30012015c941829918e2242c03940ab8ae607d400490528067027c3698185001a00642b980ab015a1d7c84e81c9015236d45788bfd04ee2f1c9ff8032815b0614153809f25264272019c033176d02ae04f86d300420614153800d0ae615b4abd86b503c602ac0e48db51b1a1ce4241811f0cb2090c8fc9467299d02ae0c2809f0da615b415386b51e3e427204fc021003200343798bff013e27f2010c185213a02a437a82a7001a006406d86d30042428c05d85a30ade36d44fe8bfd0a4e34cc07485cb03fe07f40558253237229444e880011a6102ae3128af101a21ae4017881f0fae421c3de80ab015903a657880d1015245345e387f50f8202aeab384668043036c3698185046e4274153800d003215cc0de800101d213149c189fd004207fc0608277217e07d46a340218032061411b909d01b603a426282a7037a00049c1800d015227f437a968b015636d42d18bb70a4e34cc5fe8abd1abe008447740e98ebe070a06dc0db001a006412b40db830a08dc84e80a9054e006406d90a30176034407480ed17fa4a0c0898bf88337116c9d3918d09d903b62b880ec81d30344017819f0c622fac5ea8979178e2e245db926720be1ee421a8be081b7061411b909d01521bd400c80db098a4e0c11680ab01d22eda0a9c153048d03a65e3819b22fd02ae6d680e90d1602aa116d68b0309036e0068185046e0a9c01186ab0dea00643af80db04722ff48a687f50fd2235c5f58bd5057e25e206dc6b9005e036c370822c81b74a0c06d8631176e1c5c5fe40db8d72083406d8d7684af27f42e98bf8846f15cc00681c8845b08b4106cbeb17aa0654a9184a321ed070e153929281db368c07641b18cba06c204fc09f17f106f6369957a836321b47c740ad933202b45cb419f8d7235dc3eb86a10aba1ef4636820d08cd0616006865e82f31ae46b1417190ae443a0b5c62b2195058667a8c4882974d34ac2835b07562ba2052c2a710524c0204fc62b0bc618fca8b88170d8619ea031c32b00c5008e01190b32af5008e16e82db059a035a006c14b0de60064001800d0046052ca459591028a2e2404f8bfd05560a345f580a517f205840b540a5800605140528b8882d7157c32291ff109e20044d18217063a4c1408d8127118a138c5f041618a1a14442f68be0813f0aac14691fb23de089c02283390ae2027a0a5c023001a000c00c948b17fe56440a28b890556052c5fe86f502c20784a7e853f030a0cdc31e855f0bc2285c462804b2432492a0b0c14517122fe42d6811282970aac8f783370ae2130c145866e828b0c7c56941138c8a1b8c32692730385040e05f90f881e30b3c97040c980d20eec21b9178818f32b427b8ca08157149c699900680f732b42808c3c806728042d0402380461bcc00c807b0b5a2ffc0198bf90c562f1c5ea836118724d643fc407b80322ffc01981e100f602ac5fe40b38d96031a055c019001a2f1c5ea84510966500c72287ed09f231ec5f086cb0166494a03dc01917fe02ac03d40c78a2e13e437d40b3865655d4040407b8ada18ac00c8003001a00cc5e38bd508a2008c259836102e201cc8d288c50a0e2f841e0934f21d6440c2de865923f21a32019c0230de600cc055801917aa01ec00c8bff01662fe2055c00d014b0aac26740618c7a1bb42f08700806700640068023006601845ea80a517aa2fe436780ab17c2145c37986b917fe18ac31f86fa8157000c3798bf90d722ffc2d6862b01560b5c21588c480c300cc00c8bd500460184052cbfd0de6189436586b917fe18f499686fb0756143428b90b680c300640068bd50d960784369803300461ae4089856d00c22ffc5f0862b0fae145c22a94330f921bec195863905b2124c2e4403380322f54011803317f2) (ReplayFast.packedGroup 6 0x36e0068bf117da2f340068bf3177e114403140a18e8201ea040c6cb0a2641b40fa407b80aa070400690c880ab071c03d86f3022601542398e4680ab03a402a811300f6028404081af14721074972882d1056200463d814108b6036c13d813f02da21f46a08df70a0a2ec413a8bb282db15a418183c90619050651c92e5105a1eec35b816d0f623a54253835d15820ad42db411381d23a140408113028205d401041418226015403d80a101d202040d78a39083a4b9441687bb1d0a04fc37081a900424c74232846706b602a48d6821102320efc2a883ec8227015403d80a101d202040d78a39083a4b94742813f022606dc0ba8141159e20cc3fe882d100209ec20e93f106564d740cf8bd32a122c4a0cfcab7159a1a3c51a414180aa03a474280a1010201ec0d7813f1472044c0db8175083a4b9441987fd04f605045e98bf72a122fea0a0c19f028218120cfc41d14de2fd4a21819f06564d745c141b789f22f7c98e8bdb00c62f22089c41d25ca20ac63d882d100209ec08981751bee49c46a08e4b1d2d044e20e92e5105631ec41688010f7609ec6fb8d41130e044c2538e97055649d4211835b0daa49c20d7c0ef0201020607480a100aa107403d80810192537c51c92e5105a1eec0d7837108e616e20d7d4df0789032625f8459075d020607480a100aa107403d8e85020604fc51c92e510561f1441687bb035e1b840408bd30b720084589822d0eee2c0a040c6e125ca20b43e7862f004215a4064822d107a29a41d584530b56137c040851705c106be51c92e510661ff441693251b0a28ac30b822d12ee25cc3b4853712e904fe5e28bc1177213ac3508062820712fc4a940e98142015420e807b001a2fc45368e6f0c5e04fc0748baf02020f8c5df40e980aa040c0068bcd177e11442528a6d0c5e107407484f900c62fb45ec81af055614fc19581a528dd06be5ec8bcd094a29b43538acb1702067c5f740638d8a1294a5c882b0f8a20cc3fe841d06e652cc31f848f00c6167a09fc00d00aa2fc45e684a514da18bc20e8971027e2ebc28480e8827f003402a897114da2fc43178e6f083a040c6898bbe8207028439f807a8143040c02a800d29ae00f402a813f118a10742bd92e510661c14940800d29ae0bc420e84bd0142354447b413f8206015400694d7007a015417a92810c5e107400694d70af64b944158c7b05e204fc71a8e8511ee06bca4a912b25be13e41be41af80aa0bd4940862f001a535c20e92e510661c1447b943b0283108c733413f80aa0034a6b857b0d820bc420e895306d615ac44885f52a9a23dc07d81410ede0efc254410380aa0bd408188c50c6a4c9420e90eb0a1215ec6c2410380aa01ec0db813f00aa43ac99282f50d8210743178df70a0e040c71a413f80aa0034a6b849512a612c471a40ef81720dacb1140d7836217bc4fe405580aa071a059caaf139208fc61e409581de1e4a040c92d0a2e24aa02ac23b03ea036c5698095010201ec0fa8bff17f22f544eb959114ea18bc02a8bc7027e035a02aca750c5e275cac88531035e06a407d813301be07bc15e8bc705fe0dcc3bf863f0e8e02cc02a8be11e0605d432e41af8c5e2f1cb5e81af12f105d62b483c101e60c3429d93cb0455025656981f50102275cac88bd514ea2ffc3178bc717f218fc0598be108a2131c2598373012a2314057c50515b1025607d8095015e235a07dc34f2c16093a04acfeb1c6219742b483c1072220f423881d0810301ec3798ad300f656440fa80950da607842fa94ed0ace20c444884590c722a5c8d6954d001e11d4907829f015212fc5c482b714ea2ff43bc877304361ffc3c283090c220cac04081be812b01ecac881f5012a12fc4a9810101f62edc284897881f7003c35e80d797f22ffc1188bb6812b56440fa81ef057a2f545ff8a7517f21b2c07d807b17f207d45ff85d714ea18bc31f8bd50d9605d413b8bb709f610ac25e8be116c6205c22b85bb06561fc419680d7012909de09985d708ba14c41e6856b08b21ccc5fe950901561fe428e851710020b8c983417597f22ffc2eb86cb21d613f42848be1118a08b45fe950901561fe4286880118f247f207dc5d70c5e18fc35e92cb1d521bec4058423085605d428b87fd0ffe231407d8be106d641c45fe423b8de601ea118c5d70c7e0f7a116c5690609086650e86ec80af2abc6458cbb174a32f41b980568427085c11d4157946218bc4ea40fb8b36084c07d875322a5050636d88330e0a050207dc68f0426086419a407b82ae5354056807b02ae2fa40068be3007a37fc20e901901f609dc84082311b0903ee03d81571796406420e92e5105a1eec0068be3015a2fa411685f901f600f48d6835b04ee13048408fe906e64d2462d4277801a055c5f180ad046e2fa20abc07b096e107437a8277056608b436086db106620ac3fe8c7b0f8a56fc202910f06e6144c19581570eb10ace13b807b001a0a664fa82f3159509de37a807b096e10740e6822d0bf200f436086db105620d463d932504ee13048408df7053215a456d8053235a59bc6f08ff907b2164a14cc29917a218a45334299a14e206c87242778dea08dc0e6425792e237545d7424f868e0fb2116c6d32a4a17cc71f81c680f701ec5f540ab8d9602aa063ce1307e102ae8ff833f2a1101ee03d81ef038d01ee055800d015a))) (q (ReplayFast.packedGroup 6 0x345407e802b014a01a408382d90d7e20f4195886d0031015e95b80db04be015a03ec0a700a602a405a40538076018c0e2805900a6029c00180bb06d201f4212811501761074001802d054e309c26481b3249a03a406d81eb065655cc42580f711fd03a629381b30b4a14243aa812f03b638a431a8a9114d501f600181c500fa1bcc06bc5ff052a05945ff91ad01ad01f613580bb01d10166031803b00062b6c2ff86f300c600ec05381c500b203acb4583670d82107405482a70006559c36d882d10561eec63d807d01b6386c0cd826d0dbe1cac1c2938680fb1d54353905f0dbe01f43958bc30c522992075c03b00c6029c02c80a900062b6c2ff86f3016b2f1c5f58bf917aa05fc05a4059800602ec4a9805907661322074ca75184e13245db86350366235c0ca8ccb0419020e5e38beb03ba2fe202bc65d0bfe0a540b289fd10da06c42f7805680c7018c05380a90106034e37980aa812f289c20e80968157003448e8bf3083a2f343ee8bbe814f427401d408380760154001800d0bce427405480bb03ea25c45e68083177d02867c481fb1ac1025e50a8921144e282c041c5070fb9018e01d82a7211a0156001800d008717345f9403b8106034c01d805500860034050803d01d206a409f86cb00c6050409c849908a2025c29786090c5a10ac282835d15b21efc3e087b3106a485c1f294b9006e01ec0ad8c47024e06fa04bc6d3012e0aac54b90bf06aa4d6a04bc1a90096056c56d858b269a15446fa823307d5018e01d800d0142010c01e80e9022617fc07585d728ea2b6c09c835b0a5e126428280aa8087020c379803b027e018c07481410272114424c800d0142010c04b852f2452051c907878a812f003401d8adb0141010e01d813f01d2050409c84510932172c021852f0a0a0d740a383b12915010e078808301a600ec0318141001a028408c8097001a020c01d80a100c6159c07882ab027e1b4c0b492e10086029c095411985561b4c0d685570aaa00ac2c591b904cd03c6069803b027e03a40a0813908a2126400680a10f16051c297814501e2025e062811921da00ac04b858b07e903c601d808301d2018c09f814102721264228878b028e14bc00680a10ace1b4c0b4804301e2029e28b85510a8e0fb41a780a682d3003401d858b014103c6078812a828f14141f3414581a6020c0d6803b001a028401585550aae162c4f182668283003404180d300760324050406380c61bcc04140638076050409c8113027e003405080e90bfe51d41ad85d708a2126405580630a0e25e20a0c00d010600ec05081158de603ae2ff8666815718fc22883730d9e4d2483f91650f7e1ee428f84330f461ff463d87c5074a0cb4a169487091d020e041898b015503461ae80ea815700ec04186f5027e535408a80ab01a204e40a086d32a4a17cc2b3835b0a261b2c0b98e8f20fd050601d813f022a02ac089813908a20344a6a80b510361f1c41a87bb215259fc23340ab81061bd456e80aa827f56fc5ea40ab8106199c04186f50076015422c8113022a53542e5813f0a5e140421485870b1605140a0941d015614348ea95a2828b020c01d86f529aa045408985cb00aa04fc2c585870a5e10a42808459028250741ed95330155050608a94d518aa09fc1ac812b2b460eac83593dd17a904fe08a8717283a02ac28695a323aa417a055c645015642bc5ea4139aad22f1a095d3e517c10456a6a9019093e2f52089c40517f103a62008bfe81b74adc8598316814f029c6ad40d380760bc2068c14701a102fe05f9602814f221c1c383931f81028614c8bf2810700ec006829903e9020609c9437094219b4835403b80761bcc02a81c10102003404194d717c613fc280850304ae2efa041c081083a00345e68be30106182c5d740838102003401d8bcd083a2f8c02a828d046a0f3436284a10db620d43f4882b18f6535c06f8669286e512c289910f0c72421412e906b10e221bc87a8423010a1a4c38c85f71b6e2fb409c874d0c6d020602a81c103e900ee02a81c1007501ee0a293cd157d00ee01d80a1001a2f345df80e917e610749728f65175d00ee01d807b014200345e68aff010212940fa4081801a2fc415881f5083a4b945d78971105a18b42848db70f6100ee050807b01be003415e80811b7200ec6528c7f10fe30bc65b927f18ce107436086db08a249eca1b884b105a41ac226822904ba0ffc3dd842f02d2029c86c403b8102028400684432ace020c260841d00760db463b8c4319fe304a01dd2e5105a1eec6dc803b184a182462c403b8076188a040c00d17e2028402a807b01b6110c0d3800d179a2f8c01d80d30da604ac0f085cb07de04546d3800d01021b2c2898c3f0a0230b206dc00d0142539c5f88bcd01022f8a069cbcd0bf6171c5f683731fc60d3c39491fd2006143c5ec40a1814201ec02a86f5035249bc054804b042a00345e68aff01d22fc406d86cb0da607842b785c90b8a18e42e581f5177e1b6c3ee88330dc21c1433c84231b590286006807b0dea2f345f880a101d2036c0698113083a25c45df8db70a0e1f746c280b11619044e58889bd291631a4066811281a7003402a8bcd0d961b4c0f080e90d0219c40f680d30c7240b416c876b0656142c376884f10a21eec41794b9162226f46348af10162119a089c0b10a0e13a2074cdd90511) (q (ReplayFast.packedGroup 6 0x2cdc5938b6b0fb9002600084d7067a034c0ca800900562cfa076c1fd03f23c72004d6e903660cf406982a90362053c13880bd24ae094c26b819506fe00ac08b80092aa6071404593c70466111c1cf858b02ca0e72004c0bd067a034c0d982a90362053c138925700020724076808b13be06b407e8601145e0024aeb83a083670cf406982a9017a495c0d8814f09ae00ac08b86f30aed06c605e84d706fe4c7c14740fd81fa28b20d6cf43058a3a8a0cac293004104d626b802a800304d4a178c19216a47a4ae381e503d200041378d3b2c72022c517873706920d3c6ac8f96826b44640f48195285e306485a91e903ca000413781351a7506ae04c92d8832b50bc60c90b523d207ec0ff8f891ee21d8409ad4852c72022a074c5630c8a18a410d82a501d103f631f863d145102766ee85268083027407e82bd0116010204ec09d032a08d484081ab023a04d20d5c13501fa02741c5802387821b9419780230c720a0430e850d042e4264894961e81fb003407e41a78c7a1b8437283090d061e3434d885724a5067e04f8639004506560ca809c82ff049c113817e83370034704800305590656af19081001a0104125808a823b047409040fd8b1a2c9a04ed5df0e262eb2029c37f02ed008e36686e5065e1bb442787872c3e0d448864019807a03f498281c1004600ec6d6809d003215ac1b3935b07ee0d3c2e4805281fb00640ca8d890336012c1b3823326b62b8418a819e803300f400c81951b12066c025823301fa067ea09813081fb06546c4803d0032048c07e86f480331ab40ca8d8900964c140e0803b1b5a08cca4980190261066e1b382c8832b06541b3934c832b066c0d48adb06ce4d6c206868b0329066e0e280aa832b517c580417f84064f220bac6870df105ce006837e82db088c123416988aa360a0b0c5112902110437d415799d632320a3c00d25b10516365863d2831050600180bc827f0aa40a740218552008209cc00d1c11010e0218250825f00348cf412b8a264f448534125801a165c5ea411986760be208ac4cd0a4d044e18684ec820f17d498840ff9e3607dc69340fd844648646d640f1801a0cf2075c6450c4a1932074c32f0d05036e0068aee81af0714069c00d183103060fc81ff1a2d02f600681de805b037c01640b5817a02e405540b38bca029c006864f2c3202d406080b31a520a34349840d077e1bcc0018445034e02aa059c0c1000615b405a80b32c320eac32786f3069e4b942df9667105a1aac09287cf037251ec80d85968183324c05ad6190bee2bbc1a495ce816712549ed96188157003460240a7801a022a052c00d0bb5028601e8097820a073204ac4a1245d0226023811c80fb4884358811e808f0f04912962b1cd61abc2a5804680d3114424c814680c71af4193880a80b320b441587cf18f6194202bc3c101ca04749ad82d480ab0c44098403b80d600ea021c481081100ee032829a804701bc8a34021829e098c8f4401984c60c5a007c06723450036007800d00760a9c00c952506962a5a006c0190076003400180432146029c05480bb01a50066007803b054e008c54b92290b9600ec00786d30046029c02a80bb054e2a5c85180a9000607142b3855925c246e485f8d8d004253ec16d85c901fe44741958639003228e48584019852a09ac31d8291167e055c00c40218b960a9c05d90a30152000c0e285a9243a41cc00090670eaa015c3608a390c2e00846fb40578eaa0a540b2863b2156015c4d5890a80af2d845e34055801e008c2b3803b054e01549138a9680ab00ec153800f014e06f42d785a90b9601540118003005a078c0e286d3152e1164259858b2d1604cc22d8d8d23a6015c833885b151646a4195805880af12cc001802d038a015c1959573236e016607b80591096232428b88ca80b309545ff81652512025202bc4b3000600b40e28295054e0b749999139011e576414b801113ba47041c08efe80ab00ec00782a7014e131c3af9292804700ec007856f0da60a9c00180230c022932011c03b0006008c85180a7017602a4055800d012e003c6da86d3054e078c0008055096a180400480a12372412c4c740558002000c85180bb015202ac36982a70c0246e482588a08047015401d400f8076003c8518023007a0152011c0590076003c851875f0966428c02a8003054e4274011841d0d7e02a43af86db105a1eec02b842500c6022462e850513d9018e15390a30ebe427400180230d521afc02a841d00ae02a412f806303d60e9c195838f0db620b43dd872b178252cc5e240638006097c0e28d4500d6547c83a82712aa5016601d800f2146015401e803b001e428c3af84b30076000c00790a300aa07143af8165052a131c01685ff01ae34bc7c48347071a3df202bc00300a717fc56d401996c2283a007c03b00c6071402c80a70152014c007841d0d82537c51c801900ae1b6c41687bb2cd61bcc2db8a6712d62f2c4d9816080af537c4ec8e2d1b0900660018a3929be1b042ff86db003220b41ad87bb235a29fca6f80571b0a59ac4d940198db620b43dd846d0031015ea6f801993b206aa007c03b00c6071402c800300fa003c37985ff052a05944fe91ad036219744368cd10bde02ca007c07d00c600ec05381c500b2014c2b5858b0de659bc1a38003018246c413582a7001e0a540b289fd00ae) (ReplayFast.packedGroup 6 0x34360808b0132025400181a32b9e063438b835b01c205b204ac00d0116180c065812501661284289943725ca18e441a87e9097604b404a869501ed025625092e5106a1fa428984bb10561f14a1b884b04ba1b0427b80950eee41b410e40b3801a02642e785df014a02cc00d411d825e047458840ed8382034a06fc4d7299902060668ce9003242aa01cc499266900d6001814080674db40874031806207c40fb8cfa806333e40fd8e56805325ec4e7401d8646144c014801d093e151200ec32300520f34316842d0102190c32085310d96144c28180330cd203b429392ab099a00e40c88193031e00740bb852d19a6060c0c3832f198e00c4662401d882e106c66c8cd7006a007432440398a6203b429384cd00520f3433492ab0d320c8c316842d0102190c32086cb0a26140c01981330a8233243f287e70fc6286c0be873b0f4a1f2463d84170836037c73d86ef2176336466b8333003a0ed43d487ad21be1c9401c849f21ae1232076c029079a10b429885130cd233da040c503093e04aa019c6690c0618f437d80332556256c66e403399be112466d402981da00a40198323010219a4066816b109e384465a8c9f0d722cca076c0ed02660c0482f402981da00a401983230102140c2988bf90ada05241e0915d04fa18e435586b308ae373cab3842302550526281851302d61f940a4416b8646020428187cf02d644c464c403381da0c8c04085030a2610c424f8033025614f43f287cf226218e45f0809f17f903b619180810a0619a42988399093e1464197800d16890206281851301da02020a4c431284500a624f8028810f049c04340398072064c0a441ab8006059c5e3402988621b2c2898028834f44cc1f2419d801a45820c6c00d202900b6044802c830300340d540958d8a02520b6c00d0cc1059e00682ac82c700346e9414f801a26520a0c00d267504de00692ce825b00343f0411d801a500208bc4f92365044627c920481fb00342ee40f9801a55e202ac18100a9001632c800481ef00346bd40f5801a405a076c4a10aa503a619080e88183030469e81f71e55039e10791fa80131eec3e7800881ab189c96840cf843e181c11040cb801a1082062c28702d902f63178cce812306a402d40338c7a04aa014c0330dc200a2026c00d21a9012602680490de60474065406f8176016a026c365009a000c024823903990136245804d0de601241de8e6b0d1604748329178809b1bcc024806f023a490402683bd1cd60352037c06f078257b2037cadb15561bcc020835b00920474037801304d645b440587f3028e4a3c5fe406f8de601041ad8049023a00340d5814704d645b482940498de60ef404880bd0092012c06784e7013901261de8091048a02f420f83bd2ae210e403780e70de60244067804b09ce39ac02481b50d26162c82080ed001a0d0c93b81cb06ca031410295670982044410540ed800604fcb0685fc81cf0ef41218090819f116c27940bd877a57b2048ce6b07e246240b68e12810f1c6c18e4085801a2cda03fc0df00b501e668294ea80ef1b2c2898451092e1aec87b84e90b12209c37d90fb02ce02143e583ff04ba59e424640758436069c700405b828202aa02cc07700f23b82016c01910fa022a013c45300b1006e006887280231ae431990368013114c272400180b6002401395c70002006c8b980f9017a004200dc05b004e571c00480011a763bac07a8011016e2252000c027001200048178ab5005a224c05b80118012016c01395c70022039c69d40118012000402d80272b8e3c9c00d80751ee2093403f80ed1dd6277c42c8919112a2ad416380bb239227b475c92c10a0e058c008870b0e1e1c4438e87490dfe06741418515084e4442008c01f271600447cb8091068e0f3a03ac0270012000403a9173010d01d600f800900b6009cae387b700ea1774967811723924b0203ac02700b6571c00482af00021edc6e180750e1e1e040678ab505f9033e8e480ce81db01fc1269173237a39fc8b58eb881cf0024000902f010f2ad44ef4027801200040438b3f004e04b48b98ab5017a2cdc04580990ae24b64aea81c52105009e0008009010e03f402d8027017b02dc05e4027831a2cfc4ac80e71a3e03d401387b7022e36ac8e481371d5d039e16081f7163a4a5c69283071a12472407b81171159021e26e8009000240bc55a886510c6016c58e901f01520abc076903f029e0cc419981b11e3a3cec7688e5b010e039c45680b701762dac59381ad07f20fec79c834f1e6d06c6076886510c602a415781f11dbe39c47c180e7010a0ae4456925701762dac59381ad07f20fec7c0834f1ef906b607390e10e3a1f743be82fa829f3c9c0f88f70825b3b440fb8d1081fb3c9c0fb8d3a819f002496794852581016e00491e92766016c1498a5104820194b1b8295014204b4343883880b70024000805b1ee23c7416089df0012016c7b880011e3a0964160909501520aa418082af167e03b480f902f1dbe39c40b380e7066a22b43c7908f24ae437c3bf8b2716d6033c3ee82fa80b7016c0f88009276600044ef92771569016e84a800923d2085c1548001199a02f40a780fd24ae022c7a0805b259e47acb1b81fd06ce272c10f8660829f27f459b8b3f205e2ad207ed09500124ecc05485cb017a423c15492570012000493b933b156a)))) (q (q (ReplayFast.packedGroup 6 0x179404c808b006612c41b0805b0352239c972882d0fde1eec05a8089034a00fc67884512d06250c23440b5809a000c0b640158226179407b8015006612c4a2382ca802b044c04c80b50226025400a805a822704bc0018146800303dc00092290ad246b41a483030226045c379809c822f0f1c1ab400181ee020c56d86670ad246b49149311068e586490e916f09da13cc2de920f03060c546829247022e201408c81c705765af40004119804a016a08bc54b2555043e05c8d0a82170aa4085401f8c7218fc00f40f781ee000c00e89f0821b0d8ca6d410ba4ae016a07fc9ff08863dba072c00313f90376161921481af0894aea82468013144400440d19006033e2298b4c817b18f405e40c1844e05d2049c1c5001a000c6498092817b200c4288a3f0ded02c62018b0e814725140588ab08127003404591ad06b615a435b86f3007a007448c89cb13e627dc28180cf0bb227ac4488033097227ba041c1c501d901de2fc80d680b301242958142807315a41138b94806706ac09c402da64a00b46a0403182e201da00ec03305da00e436681ef001a0074a178131216a020c137810d2c7247a4a428bff00622ff40e28bf30bc658f201cc01d03de00340f2403197fe52145c48a750c8e2ff200fd63917f1007601982ed05d6235c098801d001a0cf484a9097211e02a400f803305da2f1c4bc85070d7600cc176808317fe07bc30081c514ea278401c8140803b00cc176819315a607bc00f80830c0207bc00e8093010607bc018401d803e020c0f7805901a6180400e80bd0063028c01840bd80660bb44bc81ef01a6020c5ff80bd178e141c35d860105d6235c00690ed02164254a428b89033a367c9a3878d038a070c373401d80660bb400f81ef01a6020c5ff80bd003a0a4455a40a3838a0a5202cc01d010600cc17682eb03de235c06980b7021e43b41694031803a00cc01882c50586345c0fd8f1a803b007c00e80830145007601982ed01062ffc04186f500660bb400f81ef026202f45e386bb0106007417588d7001a030481780b70ade25e428382b901a229d402c816504d618bc10991e881a300cc1768979038a2fcc970862b032252c45b293b31711030601982ed05d6235c00680c10352557a060c131003e07bc04181bb00660bb44bc8131212a47240f7800d290a016488591071b2d02f601982ed05d6235c6ca803305da0bac46b908f0b96020c0f78beb0c0210c40e282d12c0a065c14a8a7502ca50ac22180bc803b00cc17682eb11ae04c40f78083001a1aac356925724ee4ecc5ff80c1017638ec4bc8b89028200745f540c180660bb417588d7001a49dc9d980dd030e495ca42897917122f1c277819126c20662051c1ef0bfd01660f78083052a00cc176800d290a059407f401f8066007c0fc81f10582016406090431ee5016602c801f03f207c401982c51ce60034b744059810601640f7829480b308d4019801f058a0b040f881f905d6064c0f7800d01a209041218d151ee639cc6de910b205e016471180a3068a3ad2068c1ef01a600cc00f82c503e207e40f7800d01a2057c8df8d15205e39ca068c033003e0b040f881f901060bb40f7800d023203047b9902f26c60aec13286b11f76186c8be886c803f034400f8d15010607bc006803b20ee034400f8d1503de020c14a824100660bb40c9800d01822b4c010948481a307bc06980d11a4200cc17681ef001a03948179095067a521479540e581a2348401981ef001a04d408c40d180660bb404185ef17fd020e09880830de600cc1768beb05d6235c847800d290a07bc0a088110a26443c42a87e90f220b445db408381ca00cc1768bf30bd207bc5e381410522045c3798bc708a20d845f5804101a229740418bb703ae2ff208bc1ef0282039401982ed17e60d842f4819126c213e49bd815904021ee45fc8bfd210e58641d5811682bf0cf426b819482b333043ca944881cb00cc176819315a6071401982ed0de62fac0ac81ef001a29d40af803d0be62fe42c581e901ca4254847956701d3130400040e58066074c1768979001a0cf4a428b891e420c2c074819117fa03946aa960682bf00cc17686f317d607bc0a0866715b62f1c0688bb682b300cc17691f282a30714006808b026e354c92b4033806604c60f780d2806706840f7800d00b602142f886c10116068c0b380b70352057c0ac90ed02a204c4019830282cf00340c089b10de607140a78a47019218bc0b38b6b1c79068e042805b001a425484b908f0152060409b8b6b02ce1bcc0e284b1029e291c542862f045d06860f780850be2003404a86b700b6068459a814701a62cb401e81c5096e04dc52392e5105a20d4422816d05a2059c40d8140834306842f781ef001a034c04281c50d822cb45238431096e18bc13c8534834307bc0a380950109064e0f780f8825704ac1db4191801a2cac1768be0831f28043d3418d86c204e20bec41106a505de36693f682eb05d4982414b8d76465a004c00902961f94901417190ee00340b8886510be0bb4001885882e321dc00682e910c905aeb04805a8293116c104412d801a41da08fc571023d04ae3c6817080731ef401c40e1869201f6113872f00fa39b430e40b3956e000c4f24095812a0104070813901660492070c0950006059c25880950006059c02085e5034102ce2f2857e812b) (q (ReplayFast.packedGroup 6 0x394c970836d031201c420b841b06ed02362af8625075a03541af87ae801f05ec09680f1001e1bcc0bd809b036a023412391fb042e0c4c18780c1001a5852060c09f01da004c2af86250562038c0848d772572172ca8d409b801e1bcc195809b04e209a48c386930106425c2e581cb002617dc0978b8d01d6027a04dc09b00b5016606080592b09026e0b989e8801f1bcc0bd809b036a05641349305001d0566006834282a314348ea80fc8263002c07b84550261053e07682b1013e004c31280b101c60124707880b0fe603f429381432a5e0fb4211845908ea125480980ca816302c46ea805a829b340c07b40b1813e03b4009862505620034058807b009a026405b80bb001614040ea40b181da004c05580b70016027c1af825b01ee115c09380b08293002c05b85130abe172c40895ff2b161e420a3c517286640e42704001800258fa00bc001002d00a6000802881cb0004072414180020a7209bc001142104d600088d682630004aa3408180020202042c001010904be0008bf880f7000403d411d80024f3208cc0010315045e00081be805f00040174113800209aa087c00105bd04260009522820f0004a424103800259fa07fc001265503f60008d3281eb0004ac840f380024952074c0012969038e000948a819b000406640db8002312a06cc00118f902ee0008b88816f00045f540b580022ffa059c001168902be0008c16815700045db40a7800230f2052c0011851028e0008ad2813f00045fe409980022cda04ac0011441024e0008a8e811f0004550408b800229d2044c001164501ce0008a5680d300044bc40618002281202bc0011525011e00089fc807f0004507402d86264fd2015c45701ed00060068000804b13b407b401fa72a03da00dc6310099005e15780ab002e2bfc09c4017855e005c379801b17e600ac11a807f003a04cc00f8495024a0d842f08025009a14140f9842b10ba1efc3d087b3034e0ea2012c5511b59007e00b801f01f20abc05581a9004a3624340804b0246049c257843724320a144c64025855e1bcc00d8bf3009a0d8c012804d08ba04941b6842b09323f22012c6f32bba007c00b80f9055e2fcc02683630de6006c00680ab08460984052845d005a00942be807906da0dfc20884130bc257d441f890a805b06a4a2c401f97e60abc01580ab005a007c09c402d897e00b2015c62b00b9007e0068b37001a52149e68b89055e1b345f986b906c21bcc00d806117fa008c754881f040e007a011c4f90a0a03dc011804c802f00ac00b82af01562fcc01f8495097e11844b786f30272049400d836100d24694026804701ed00fe157896f001a015c01f805d8de6006a02bc1a92ad900fe05c8139007e03dc092849900d21184044804c807f02e409c80a90d7213e43eb87bd006b0d84088402b855e00340558bf303b21bcc00d80e3005200b409c9485024a2c14015402dac12043a015c451055e2fcc24c8361015e01848d2804d01ee12b45fe4029801a52141578495097e04e40928b0500d20d84039804d00c2469459b80f71712008c5fe4027a06e452437d40178de6038a00ac127247a0f4c6d085ed0446052429191f929b2378a009c14700060472005c0350249000600580290de6000425b80ca800300540148017046e00cc00a800b002600a400b802d00562b3c2fc86f325ca15a45648027000100b600a8029007a005c0e082e906ea1bcc020801300164b9441687750f7600cc05194c28057180c04540298116004c0058015005200ac01680b503360d7428284b9024900b6064805a805700a400a802b0206016a015c0150052004c00b800b1472070400d802b084600fc55886c10db620b43dd801d033628d402b802d158e4dec1ad86d480af18bc36086db105a563c51584f9127203dc023819f016500fe00d802b08461b0436d882d03821d8c1748a47064a18bcac7803f064a15a41e080f307e2085c01b823c80571b0436d81c110661c1401582e9148e0c94317958f0cf218e404f803f81ee13e4019402b838228d436086db10661c14317805d0cf100a600a8013002e002c0b780290d8e0ba456484b70db620b441587bb18f600ac0c2804120da144428980f700ae48c41ad844f08ca2b9a015c013001600a436382e9159212dc36d88330e0a05bc21880150ad2005c0e083710cf218e490e81070c7e058a014c0f5005201040b780130016032c218906b0a260492014c015002e061400b80150382002c009814d03820bbc6c289f90606143485786390909004e00585eb00360054009800b0b9617640b189412c31005e06d800b802a000c0e280a7007e0074360800b033612c436d882b18f6005c37980930b1600a419e95c7148a036431c95530456019c01584c1011d00a600b86f30016066c258800301d2425200bc03f0006002c0cd80fd002e425c84a81370152141c3ee8140802f000c0a7803f003a1b04005819b09621b6c4178015014e071435b95c71096143400b81370a0e27844e54017800603f40e28133060602dc0a880168017000c07e801d007e00540e284592c0a423c16880c91c2e0cf4ae38109012a0a540a7800b01fe2a1c0144095800603f405d908f014e07140498ad70b160f2423c80f7092a341c0a0403f814e000c00a85cb0be217ac04989fa802b044c04a8099002a05ac0898095002a) (ReplayFast.packedGroup 6 0x10ac08884d1261d02ce028805500661aec27c807d014202d4317881f210e003404c82e50146051c00540af8ad22b6c2fa83bf06ce112a040c05100aa00cc27c86bb010202b440f8c7b013e028405a8145001502b6003810b01e901560368007007a1bd402a806d007a1bd4077805a80db01b437a80a1800e0282036c10b00d9029657f805a812318fc0974081800e02044354087801a01ca03ec007011501460438071000e0144a7f80c080a301f400380910192153c0ad80a5018a019c0448050814b02249e14091800e53fa03ec007024201c603e808d0181016605280ab075a115404c80b705421b4428791b4805b157c31286b90fae50141d680b302d202ba003c0590de602440918071005a0c44056809f023e031c19b8571000e1b4c57040c7a0b61be2056c09100e200b419580870246020c009800d20ee4c140568b0501560eb431e925321824cc2056c059014f1bcc05a407180b202b4053844f00e1029e02c80ad0122021c091811b0106004c05391e9062e1acc14f86b105562c1406380d1013e4a6407081cb2a9a0a140a940d18d72157c3e687d101b1031e02583652615029e02c8091010e048c08d86f30106004c10b8227013e03342af80c701a2201c3ff87d510a640a40578145014d031e111804b24320d941fa40ad8122021c02c86f3010602b48f78317013e033411180ff018d036681480aa818f020c009855f0122021c091811b00b21bcc01980c70c1a51b405583ab24325612056c059010602b206acb4d0131033e58287cd08aa002a048c0590122033a068c60f01aa03c2067c15b00b2020c5c380ad855201b600b80a280b30404041801300da027c02c8087021e1bd4000831b22460c6410b82230d661ab435880c101920eac1a7850d294e478c09787ff013204f442986cd246d01b602c8087044e0c6c00086f480b301b40568059044e0c6c00080b480b3040403680830026027c06780012766016406883ad015503469d980a30636085c891855f23c602640688032819f02b405a406d80da1bd2004c4f709560022036c11b00da02ac03680a50002020c00980b70212027c2af80d90fa21f4c3ff80d5042e47a418b80a300b20aac01980cf01310426288800109b61cbc9f6812f075618e43648997242103661d6921124020362080c06d0de9031e31e80b4818b0c7418d81892341030e0e080f8810302040418b1880db012c00080c500da4ecc6d681231c2501b63408101009603140368143271236b48ee8d8880db012c06280c700da048c0ae8d8913d2030a080c6811d32053a07ec11b02ed03de1b0801281e318f405340eb82820362072c02b08ed037e09785d10025029627b84fb0149036e0158024819313bc07b40c189e603da05fc3c101ed02c609480f6811b0f2407b4089877a03da043c12701ed01f622d80f680ef032405f403189fe00c2038ca9b00b5018601e801280b31bcc05840558202016a029d05d24e6494a022c6bd064e00dc373877b001a0c9c92d8098806f00dc0348509009a00dc03485090089012639f805a806f00dc084806909fa595407b4045800603aa01cc00300c100de019850700d1008600091ea80370074023401585460a8404440018036000401b86f3002a01240a782a91d32094a00ac00d0036000404180130d721bcc029801502a202c407191d502610056000801b0106004c04f80370de60aa401095cf002a0c741ad80f701fa046c94794db0fda0294a3080ae8037003401b80010aca006c03e84d708b20d240278e4f00b5006e01b80c523f604fc1468083039500060228001006e1bcc1958055003601dc01c401b8026006cb00812f0026157402086c9015600cc1b184190b06038c3f6817f18f603f43774055808a000401b832b013e03b408c808d00aa04bc04f8059022e52da02cc249010d01560008045013e03b4046803700aa049c04393c9063a0d3c0c482ab039617dc756405580e2015402c4071806e01c418e408d802601340719513027101c604f804501da004c2af86f313ae0cac14f82ab01ee03f407f8b050e05016607b809f008a03b400980010de6010401b832b063a046c02c404580021bcc020803706560aa418e81c50236004c022801501ee0034332809f00b3566c07b80fd015e043406d4045806e000400680218042037a000c001001f00740724001809200dc379800f0002362498280550d220162000c00101da004a000c04901ee00dc3798045013e580409785d10aba063409c85810fea1f04a3c800102210116379860300e100060008ac8806f089c5288227013e0c4c10b86f3018203c407680130232157c01b80f7008a53dc02680e306be1534a028ce70c720eac2e586931cd65782022c03701ee03c40608313001e01140ad40378de6085c113809f018203c40768013011a0c4c0078036811b1334a78804d01c659a201bc4cd29e203b4009809f02b600dc046804c81e303043798227062609a4001800d06860dfc0c48c51025a03dc078809a825b38dc27840f1813e133428883cb1fea03ae00e806081831bcc1138313001e0cac6c480710006003404d80470106004c113809f009203dc28885e9160a58ec377409b803a0252038c04901ee383c04f80ed029e038c00982b10c4a1f5c3de80cb002651e409c4045844e03b4187831304d21bcc76080450162))) (q (q (ReplayFast.packedGroup 6 0xc00e80250056009c008886b017e00640609241001205f48bc40338022000c00e8025022600dc00986b90f621f1c01380a30196000c00e80250056009c0088037000a004c045800b1022144c9599355090d007604082af002200bc01380370026003405d8b05020e0072018c0270de9001e00380ba805b004c35c800b00d22ccc05d40278092000a008c01100063a640514017a3561f245c94011802e01b405d800b023a02dc013808b0042004c31982a30d96000c35c910f0256361c42780110056037c0e74027816e01b405d80030016012c00681070256016c07c821701720b4c14693048047075404c401f88522132002c0810006001402d80b900da00340838b0500260abc08e8015002e049405d80cb221e04ac427878702f25274026811b06e604bc00887430115004635c86330436361c016809e800b000c007801306de001c05d8025011618cc051801100560494071805b006e1ae43eb9079003e032c2898023090e0adc2ae855f015204bc04f80e5000a1254139804c8047004c35c800f01c600dc001836f000e02ec012808b0c66003405187d70d461a9406a401f8d721f5c83c84bf1c7611d4054835b015a0ada008c003001e049428b845506de001c05d80250116038c0068b05006e004c0348099054218cc35c880b0fae004437d8b47004e40cc3b29079075618e404f855b056e188409d84d4800f003c092800d0602041c0038dc900d1001e0068301067a041c001800f024a038c582805b006e004c00e84bf000e143400f91c90085001e0068107160a1e5c001802b000e003c071800d160a00dc00986b90046379c02640238d7202fc04f86250e6a017200ec1250196443c427878702f2028c026949d0236000c01586b9003e030428680bf21f6189404f401b89ee0532002c005005602fc04e8019817e036a004c06b2135000e0048037000602040748033055e0072004c00d00a2020415781390006002404082af00fa005405d810700321af415780b50132022c03a809f00461b3400d80911d510066083800901760204157807d0d7a000c05a80990d9a0064055850502963aa43c686390c7a18fc1db809f224e04ba00cc019002e002437a401b8d9a207c75487850c7218f400d961e805b02fc2b691d30c3e18e410b82188037449c04f40098de6000c00789d70066002403d80bb008202dc03f801b0015002600780330012000c00080f50016114437980410aea02da004c00f0066002404580ed01ed008600681068013003c05183250066000c0048037003b040c00596bd09d10026004803280370754018400986c20182001c003003a002404180130c6200e2004c01d011618d401c40038006028c010803b006a0c040068107005a006c0098625013e032c09c800900d24e840924003806a0c040068107005a006c0098625013e1b8c001801d010a00fc04a813706c24e1c0ab863901fa01c201dc02d006a008400d80130c4a027c31986e1012624c4047836100765864097855d0d9201142058056808b0a94043403b87562ba405f403580421bcc00d80130c661b8401a80931262023c1b0805708a24d2428987b9001a31ec3e2807301ba443a004c009009602fc0f383f0806b000405d4021804202d2016c021014d006e01080b50472006a010c62f011618ac00980af0c56030c00940078e960302000c0830076008401686f3004a001c001809b00024ecc05891e90446004c04f8243006a00cc005818f015500d6709808907e1001e041802100761bcc01280cb000e01a40038013013e189405180350d7200dc07187d70f7a00cc1b0887a806b12ac09c4025807600b437980830026008404f86250d72001c01b802b004a028c071814f016e0134034800b008a02a423b849510450096037803b000247a401682a900561bcc04180130042027c23d90f90692294401284cb0822107c3498149015500b6006800f005a046c04180130042027c312803b000e028c07180350de650e4288805f027100d605180830026008404f855f00761ae4379814f00b2002a016c021013e00ec00080830026001c01b93b322460c6c05180e3042e00d4379814f005900d601d8007006e020c0098021013e189400093b301c61ae43eb87bd020600d409c40218076000404180070042089c02380650aca5344a664047a7da013c20a403b801a001c041803b008d013e113831b00ce1cba01dc22700a61ac430f803b0636018c027806780ca57a40464063844e1ac430d9299055247ec88c852900c60a2c0e540638d62035c8fd82270c3e018c14d403b844e014c358861b2532187c26b918100f2013c8fd91190076018e073834f276d013e1df804e80a7089c33a91ef24b2019c83b8271299a0efc30e4047801a027c05a863d0106004c2af80cd0d72001c01b8b05008e000c05180e300d2018c40f87d7265a1bec3ff8c7b0756143402980a10d66033c0124047960a020c009855f0d72001c01b80b310161fcc96e80468167157c00380e3008e0aa42f193bb017902be0e280a2815b1a8c20c40a18d460a7c34f80528103003c051407d80f6001c07a405590161ecc1f08155043d00e601c804c80a302b403680810ad20284006805100aa00cc27c86bb00fa02d404c862f0d9a207c3eb90870f7a058405b80b3008e000c05182e7026a06a405780ab06ba) (ReplayFast.packedGroup 3 0x1dc05b40098c6a142440f8c7b0002384402a809e800f0004001823701a50016000800300b606bc0654001800a004c35c8003001602ac31880970002002401b802f003e02dc00880b5005a016c00780a3000e00a4015913a8023025c00986b9001600140558631001200dc000802f003e1bcc05b40098006029404b8001000a02ac00580b70a02204421480210a31001600280130d7200440138009001e038c00a800b016e20440458633002d005600680010022003c07180a3004e00240798115006e001400986b9160a03ac083833d002a11547d0803101f60d3cb0c8745013d0026001801d004a002408280328013)) (q (ReplayFast.packedGroup 2 0x2ac00380b5011618bc000800306d6028c35e80f50092000c00580b70862213400d8036800b028c35e808b001603d40008635000a1bcc01e80b7006e007a002c08b01ea0024034800d0a020012006c0f501160024034863501461af40058051017600340118004801302d405186bd0006002c00081330012) (ReplayFast.packedGroup 0 0x301060002001c00f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42005 : (runProg 6 (evenMask 217) (s42005,get4 s42005 0) p42005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7845,(R u1 Z4 1)⟩,⟨(R u82 Z997 82),Z5143,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u7 Z1990 7),(R Z5708 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7073,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4723 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u32 32),Z5265,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2194,(R (R Z5805 u107 107) u124 124),Z2194,Z2194⟩,⟨Z2910,Z7262,Z2910,Z2910⟩⟩,⟨⟨Z577,Z4877,Z577,Z577⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6757,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,Z7471,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z5006,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1822 36),(R (R Z5515 u32 32) u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2584 u18 18),Z6898,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3585,Z7719,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3835,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1049,(R Z5176 u124 124),Z1049,Z1049⟩,⟨Z2024,Z5729,Z2024,Z2024⟩,⟨(R Z2771 u125 125),Z7124,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5296 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z5835 u124 124),Z2248,Z2248⟩,⟨(R u57 Z2945 57),Z7288,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4915,Z620,Z620⟩,⟨(R u62 Z1509 62),Z5427,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,Z6816,Z2423,Z2423⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩,⟨⟨Z785,(R (R Z5027 u107 107) u124 124),Z785,Z785⟩,⟨(R u36 Z1838 36),(R Z5579 u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2640,Z6938,Z2640,Z2640⟩,⟨Z3653,Z7779,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u82 Z1103 82),Z5205,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2076,(R Z5754 u107 107),Z2076,Z2076⟩,⟨(R u63 Z2833 63),Z7176,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4820,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u28 Z1346 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6041,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7378,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z663,Z4946,Z663,Z663⟩,⟨(R (R Z1603 u96 96) u127 127),Z5460,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2478 u64 64),Z6856,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3458,Z7628,Z3458,Z3458⟩⟩,⟨⟨(R u82 Z903 82),Z5048,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1905,(R (R Z5612 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2661,Z7001,Z2661,Z2661⟩,⟨Z3713,Z7800,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4303,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5233 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5772 u124 124),Z2151,Z2151⟩,⟨Z2874,Z7227,Z2874,Z2874⟩⟩,⟨⟨Z547,Z4856,Z547,Z547⟩,⟨(R Z1392 u92 92),Z5369,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u61 61),Z6713,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3191 62),Z7442,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,Z4975,Z705,Z705⟩,⟨(R u36 Z1726 36),Z5488,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2516 57),Z6879,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩,⟨⟨Z952,Z5095,Z952,Z952⟩,⟨Z1948,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1948,Z1948⟩,⟨(R u36 Z2678 36),Z7032,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3757,Z7824,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z7850,(R u1 Z13 1)⟩,⟨Z1003,Z5150,Z1003,Z1003⟩,⟨(R u7 Z1996 7),Z5712,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2731,Z7078,Z2731,Z2731⟩⟩,⟨⟨Z360,(R Z4742 u107 107),Z360,Z360⟩,⟨Z1215,Z5271,Z1215,Z1215⟩,⟨Z2207,(R (R Z5812 u107 107) u124 124),Z2207,Z2207⟩,⟨Z2914,Z7266,Z2914,Z2914⟩⟩,⟨⟨Z585,(R Z4887 u124 124),Z585,Z585⟩,⟨(R Z1469 u61 61),Z5399,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),Z6775,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,Z7480,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z5010 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1826 36),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u82 Z2596 82),Z6909,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3594,Z7728,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3854,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1064,Z5183,Z1064,Z1064⟩,⟨(R u36 Z2041 36),(R Z5736 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 Z2781 62),Z7145,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z440,(R (R Z4786 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5305 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,(R Z5845 u124 124),Z2252,Z2252⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,Z4927,Z641,Z641⟩,⟨(R u62 Z1520 62),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6831,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3415,Z7602,Z3415,Z3415⟩⟩,⟨⟨Z797,Z5032,Z797,Z797⟩,⟨(R u36 Z1844 36),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2646,Z6944,Z2646,Z2646⟩,⟨Z3665,Z7785,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨Z2080,(R Z5758 u107 107),Z2080,Z2080⟩,⟨(R u63 Z2840 63),Z7194,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z503,(R (R (R Z4829 u32 32) u96 96) u107 107),Z503,Z503⟩,⟨Z1358,(R (R Z5345 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6329,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7390,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z676,Z4956,Z676,Z676⟩,⟨(R u97 (R u65 Z1692 65) 97),Z5466,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨Z2487,Z6860,Z2487,Z2487⟩,⟨Z3472,Z7635,Z3472,Z3472⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z5054 u124 124),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u97 Z1914 97),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,⟨Z3719,Z7808,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4427 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5239 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,(R Z5777 u124 124),Z2160,Z2160⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨Z553,Z4862,Z553,Z553⟩,⟨(R u28 Z1398 28),Z5374,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨(R u63 Z3231 63),Z7456,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4981 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u97 Z1746 97),Z5494,(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7684,Z3545,Z3545⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z5113 u124 124),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1954,(R (R Z5635 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u36 Z2682 36),Z7042,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3762,Z7828,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1012 82),(R Z5157 u107 107),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u71 Z2012 71),(R Z5717 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2743 u61 61),Z7107,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4752,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,(R Z5277 u107 107),Z1227,Z1227⟩,⟨Z2214,Z5820,Z2214,Z2214⟩,⟨(R u128 Z2924 128),Z7273,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z594,(R Z4896 u124 124),Z594,Z594⟩,⟨Z1485,(R Z5406 u124 124),Z1485,Z1485⟩,⟨(R u63 Z2404 63),Z6789,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3357,Z7484,Z3357,Z3357⟩⟩,⟨⟨Z771,Z5015,Z771,Z771⟩,⟨(R u36 Z1830 36),Z5545,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2619,Z6913,Z2619,Z2619⟩,⟨Z3610,Z7769,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5190 u124 124),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u36 Z2047 36),(R Z5741 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 Z2789 62),Z7154,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z459,Z4803,Z459,Z459⟩,⟨(R u28 Z1289 28),(R (R Z5314 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u36 Z2256 36),(R Z5855 u124 124),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z2962 121),Z7332,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4933,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u63 Z1568 63),(R (R Z5438 u32 32) u96 96),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2454,Z6836,Z2454,Z2454⟩,⟨Z3428,Z7607,Z3428,Z3428⟩⟩,⟨⟨Z806,Z5038,Z806,Z806⟩,⟨(R Z1894 u33 33),(R (R Z5603 u32 32) u96 96),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2651,Z6981,Z2651,Z2651⟩,⟨Z3672,Z7790,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3883,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5763,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2854,Z7200,Z2854,Z2854⟩⟩,⟨⟨Z519,(R (R Z4833 u32 32) u96 96),Z519,Z519⟩,⟨Z1384,(R (R Z5349 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2297,Z6529,Z2297,Z2297⟩,⟨(R u57 Z3034 57),Z7419,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨(R u97 (R u65 Z1700 65) 97),(R Z5471 u124 124),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨(R u128 Z2497 128),Z6865,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3500,Z7652,Z3500,Z3500⟩⟩,⟨⟨Z921,Z5068,Z921,Z921⟩,⟨Z1926,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1926,Z1926⟩,⟨(R u36 Z2669 36),Z7018,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3737,Z7812,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4447 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5243 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z5784 u124 124),Z2171,Z2171⟩,⟨Z2885,Z7244,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),(R Z4868 u107 107),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1408 28),Z5378,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6741,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7461,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4985 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1770 36),(R Z5501 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z6889,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3550,Z7701,Z3550,Z3550⟩⟩,⟨⟨(R u28 Z975 28),(R (R Z5119 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5640 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u36 Z2686 36),Z7049,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3778,Z7832,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R (R Z5163 u107 107) u124 124),Z1027,Z1027⟩,⟨(R u71 Z2019 71),Z5725,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7119,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4761,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),Z5289,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u36 Z2244 36),(R Z5826 u124 124),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z2936 57),Z7283,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4908 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5413 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2414,Z6810,Z2414,Z2414⟩,⟨Z3376,Z7569,Z3376,Z3376⟩⟩,⟨⟨(R Z781 u32 32),(R Z5019 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u36 Z1834 36),(R (R Z5557 u107 107) u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2634,Z6925,Z2634,Z2634⟩,⟨Z3645,Z7774,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z2059,Z5747,Z2059,Z2059⟩,⟨Z2825,Z7166,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4810,Z479,Z479⟩,⟨(R u82 Z1322 82),Z5330,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u36 Z2260 36),(R Z5864 u124 124),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7366,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z655,(R (R Z4939 u32 32) u96 96),Z655,Z655⟩,⟨Z1591,Z5454,Z1591,Z1591⟩,⟨Z2463,Z6851,Z2463,Z2463⟩,⟨Z3451,Z7619,Z3451,Z3451⟩⟩,⟨⟨(R Z810 u96 96),Z5043,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1899,(R (R (R Z5608 u32 32) u96 96) u107 107),Z1899,Z1899⟩,⟨Z2657,Z6987,Z2657,Z2657⟩,⟨Z3707,Z7794,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4139 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5222 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u97 Z2117 97) 121),Z5768,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨Z2863,Z7221,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u107 107),Z4849,(R (R (R Z543 u67 67) u73 73) u107 107),(R (R (R Z543 u67 67) u73 73) u107 107)⟩,⟨(R Z1388 u92 92),Z5365,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2306,Z6653,Z2306,Z2306⟩,⟨(R u28 Z3091 28),Z7436,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4966 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 Z1706 97),(R Z5478 u107 107),(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨(R Z2502 u110 110),Z6874,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3506,Z7659,Z3506,Z3506⟩⟩,⟨⟨Z942,Z5080,Z942,Z942⟩,⟨Z1934,(R (R Z5626 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u36 Z2674 36),Z7028,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3752,Z7817,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4543,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,Z5260,Z1195,Z1195⟩,⟨(R Z2186 u122 122),(R Z5798 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2899 u64 64),Z7258,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4872 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5383 u107 107),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2354 62),Z6751,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z7466,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R Z5511 u32 32) u96 96),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨Z2566,Z6894,Z2566,Z2566⟩,⟨Z3568,Z7708,Z3568,Z3568⟩⟩,⟨⟨(R u28 Z979 28),(R (R Z5123 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2705,Z7061,Z2705,Z2705⟩,⟨Z3786,Z7838,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7846,(R u1 Z5 1)⟩,⟨(R u82 Z999 82),Z5145,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z7074,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4736,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u32 32),(R Z5266 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2196,(R Z5807 u107 107),Z2196,Z2196⟩,⟨Z2911,Z7263,Z2911,Z2911⟩⟩,⟨⟨Z579,(R Z4881 u124 124),Z579,Z579⟩,⟨Z1449,Z5394,Z1449,Z1449⟩,⟨(R u62 Z2364 62),Z6759,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z7473,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z5007,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1823 36),(R (R Z5516 u32 32) u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2585 u18 18),Z6899,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3586,Z7723,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z162,Z3837,Z162,Z162⟩,⟨Z1051,Z5178,Z1051,Z1051⟩,⟨Z2030,(R Z5730 u124 124),Z2030,Z2030⟩,⟨(R u62 Z2774 62),Z7126,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5299,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z5838,Z2249,Z2249⟩,⟨(R u57 Z2946 57),Z7289,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,Z4918,Z628,Z628⟩,⟨(R u62 Z1510 62),(R Z5429 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2429,Z6821,Z2429,Z2429⟩,⟨Z3388,Z7598,Z3388,Z3388⟩⟩,⟨⟨Z788,Z5029,Z788,Z788⟩,⟨(R u36 Z1839 36),(R Z5582 u124 124),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2643,Z6939,Z2643,Z2643⟩,⟨Z3656,Z7780,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z271,Z3876,Z271,Z271⟩,⟨(R u82 Z1108 82),(R Z5206 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2077 u100 100),(R Z5755 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z2834 63),Z7179,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4824 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u28 Z1347 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6065,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R u57 Z3020 57),Z7379,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,Z4948,Z664,Z664⟩,⟨(R (R Z1604 u96 96) u127 127),Z5461,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z6857,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3469,Z7629,Z3469,Z3469⟩⟩,⟨⟨(R u82 Z905 82),(R Z5049 u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u97 Z1908 97),(R (R Z5613 u32 32) u96 96),(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨Z2662,Z7005,Z2662,Z2662⟩,⟨Z3715,Z7801,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4317 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,Z5774,Z2154,Z2154⟩,⟨(R Z2875 u127 127),Z7231,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4857 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1393,Z5370,Z1393,Z1393⟩,⟨(R Z2319 u61 61),Z6723,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3192 62),Z7443,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4976,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5490,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6880,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7681,Z3528,Z3528⟩⟩,⟨⟨Z961,Z5098,Z961,Z961⟩,⟨Z1949,(R (R Z5632 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2679,Z7033,Z2679,Z2679⟩,⟨Z3758,Z7825,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,Z7851,(R u1 Z15 1)⟩,⟨Z1006,Z5151,Z1006,Z1006⟩,⟨(R u7 Z1997 7),Z5713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2735,Z7079,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z4745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,Z5273,Z1220,Z1220⟩,⟨Z2210,(R (R Z5814 u107 107) u124 124),Z2210,Z2210⟩,⟨(R u128 Z2921 128),Z7267,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z587,Z4890,Z587,Z587⟩,⟨(R Z1470 u61 61),(R Z5401 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2370,Z6785,Z2370,Z2370⟩,⟨Z3351,Z7481,Z3351,Z3351⟩⟩,⟨⟨Z754,(R Z5012 u107 107),Z754,Z754⟩,⟨(R u36 Z1827 36),Z5534,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u82 Z2602 82),Z6910,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3595,Z7729,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3858,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5184,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u36 Z2042 36),Z5738,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 Z2783 62),Z7149,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z450,(R Z4790 u107 107),Z450,Z450⟩,⟨(R u121 Z1274 121),Z5307,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2253 36),(R Z5848 u124 124),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z2956 121),Z7300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4928 u107 107),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1553,(R (R Z5435 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6832,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3422,Z7603,Z3422,Z3422⟩⟩,⟨⟨Z799,Z5033,Z799,Z799⟩,⟨Z1871,(R (R Z5600 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2647,Z6967,Z2647,Z2647⟩,⟨Z3668,Z7787,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R (R Z5759 u107 107) u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2843 63),Z7195,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z514,(R (R Z4830 u32 32) u96 96),Z514,Z514⟩,⟨Z1378,(R (R Z5346 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2294 u100 100) u124 124),Z6333,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7392,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z677,(R Z4957 u107 107),Z677,Z677⟩,⟨(R u97 (R u65 Z1694 65) 97),Z5467,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨(R u128 Z2488 128),Z6861,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3473,Z7636,Z3473,Z3473⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R (R Z5060 u32 32) u96 96),(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨(R Z1921 u69 69),(R (R (R Z5618 u32 32) u96 96) u107 107),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2666,Z7012,Z2666,Z2666⟩,⟨Z3722,Z7809,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4441 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5240 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,Z5779,Z2161,Z2161⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨(R u28 Z554 28),Z4863,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1402 28),Z5375,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7457,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨(R u121 (R u97 Z2541 97) 121),Z6885,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3546,Z7685,Z3546,Z3546⟩⟩,⟨⟨(R Z968 u67 67),(R (R Z5116 u32 32) u96 96),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1963,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1963,Z1963⟩,⟨(R u36 Z2683 36),Z7045,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3763,Z7829,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1015,(R Z5158 u107 107),Z1015,Z1015⟩,⟨(R u71 Z2013 71),(R Z5719 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2744 u61 61),Z7111,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4753,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u96 96),(R (R Z5283 u107 107) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2215,(R Z5821 u124 124),Z2215,Z2215⟩,⟨(R Z2927 u118 118),Z7274,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z595 u92 92),Z4898,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1487,Z5409,Z1487,Z1487⟩,⟨(R u63 Z2407 63),Z6791,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3372,Z7485,Z3372,Z3372⟩⟩,⟨⟨Z773,Z5016,Z773,Z773⟩,⟨(R u36 Z1831 36),Z5547,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2620,Z6915,Z2620,Z2620⟩,⟨Z3611,Z7770,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5193,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u36 Z2049 36),Z5743,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u62 Z2790 62),Z7157,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z460,(R Z4804 u107 107),Z460,Z460⟩,⟨(R u28 Z1291 28),(R Z5318 u107 107),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2257 36),Z5857,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u121 Z2963 121),Z7349,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4934,Z652,Z652⟩,⟨(R u63 Z1569 63),(R (R Z5439 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2455,Z6837,Z2455,Z2455⟩,⟨Z3430,Z7608,Z3430,Z3430⟩⟩,⟨⟨(R Z807 u96 96),Z5039,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1895,(R (R Z5604 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2652,Z6983,Z2652,Z2652⟩,⟨Z3675,Z7791,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3884,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,Z7201,Z2855,Z2855⟩⟩,⟨⟨Z525,(R (R Z4834 u32 32) u96 96),Z525,Z525⟩,⟨Z1385,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1385,Z1385⟩,⟨Z2299,Z6581,Z2299,Z2299⟩,⟨(R u121 Z3059 121),Z7423,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,Z4961,Z683,Z683⟩,⟨(R u97 (R u65 Z1701 65) 97),(R Z5474 u107 107),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨Z2498,Z6866,Z2498,Z2498⟩,⟨Z3501,Z7655,Z3501,Z3501⟩⟩,⟨⟨Z926,Z5070,Z926,Z926⟩,⟨Z1928,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1928,Z1928⟩,⟨Z2670,Z7021,Z2670,Z2670⟩,⟨Z3738,Z7813,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z334,(R (R Z4451 u32 32) u96 96),Z334,Z334⟩,⟨Z1182,(R (R Z5244 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2177,(R Z5786 u124 124),Z2177,Z2177⟩,⟨Z2888,Z7246,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z562 28),(R Z4869 u107 107),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1409 28),Z5379,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6743,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7463,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4986 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1773 36),(R Z5504 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z3563,Z7703,Z3563,Z3563⟩⟩,⟨⟨Z976,(R (R Z5120 u32 32) u96 96),Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5641 u32 32) u96 96) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2693,Z7051,Z2693,Z2693⟩,⟨Z3780,Z7833,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5165,Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z5726,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7120,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4769,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1233 u96 96),(R Z5290 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2245,Z5828,Z2245,Z2245⟩,⟨(R u57 Z2939 57),Z7285,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5415 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2415 63),Z6811,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3378,Z7579,Z3378,Z3378⟩⟩,⟨⟨(R Z782 u32 32),(R Z5021 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u36 Z1835 36),(R Z5570 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2635,Z6927,Z2635,Z2635⟩,⟨Z3647,Z7775,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R Z1098 u18 18),(R Z5199 u107 107),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2070,(R Z5748 u124 124),Z2070,Z2070⟩,⟨Z2826,Z7167,Z2826,Z2826⟩⟩,⟨⟨Z482,(R Z4811 u124 124),Z482,Z482⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5334,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2261,(R Z5866 u124 124),Z2261,Z2261⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7367,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,Z4942,Z657,Z657⟩,⟨(R Z1600 u96 96),Z5456,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2472,Z6852,Z2472,Z2472⟩,⟨Z3452,Z7623,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R (R Z5609 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2658,Z6988,Z2658,Z2658⟩,⟨Z3708,Z7796,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4179,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u97 Z2126 97) 121),Z5769,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨Z2864,Z7223,Z2864,Z2864⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z4850 u107 107),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨(R Z1389 u92 92),Z5366,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z6677,Z2310,Z2310⟩,⟨(R Z3092 u64 64),Z7437,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4968,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,(R (R Z5479 u107 107) u124 124),Z1712,Z1712⟩,⟨Z2507,Z6875,Z2507,Z2507⟩,⟨Z3519,Z7663,Z3519,Z3519⟩⟩,⟨⟨Z943,Z5085,Z943,Z943⟩,⟨Z1937,(R (R Z5627 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2675,Z7029,Z2675,Z2675⟩,⟨Z3754,Z7818,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4665 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z5261,Z1198,Z1198⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5799 u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2900 u64 64),Z7259,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z573,(R Z4873 u107 107),Z573,Z573⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5388 u107 107) u124 124),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u62 Z2356 62),Z6753,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3323,Z7467,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z5002,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1819 36),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2572,Z6895,Z2572,Z2572⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z987 28),(R (R Z5124 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),(R (R Z5647 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7063,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3787,Z7840,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z7848,(R u1 Z6 1)⟩,⟨(R u82 Z1000 82),(R Z5146 u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u7 Z1993 7),Z5710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2720,Z7075,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4738 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1209,Z5269,Z1209,Z1209⟩,⟨Z2198,(R (R Z5809 u107 107) u124 124),Z2198,Z2198⟩,⟨(R u128 Z2912 128),Z7264,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z581,Z4883,Z581,Z581⟩,⟨Z1458,(R Z5395 u124 124),Z1458,Z1458⟩,⟨(R u62 Z2365 62),Z6760,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3335,Z7477,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z5008,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1824 36),(R (R Z5517 u32 32) u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2586 u18 18),Z6900,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3589,Z7726,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z184,Z3839,Z184,Z184⟩,⟨Z1053,Z5180,Z1053,Z1053⟩,⟨(R u36 Z2035 36),Z5732,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u62 Z2777 62),Z7127,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5300,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),Z5840,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z629,Z4922,Z629,Z629⟩,⟨(R u62 Z1518 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2431,Z6825,Z2431,Z2431⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨Z791,Z5030,Z791,Z791⟩,⟨(R u36 Z1842 36),(R Z5584 u124 124),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2644,Z6941,Z2644,Z2644⟩,⟨Z3661,Z7781,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z287,Z3877,Z287,Z287⟩,⟨(R u82 Z1114 82),Z5208,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2078 u100 100),(R Z5756 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z2836 63),Z7185,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z4827 u32 32) u96 96),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1349 28),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6213,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R u57 Z3021 57),Z7382,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z669,(R (R Z4953 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1605 u127 127),(R Z5462 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2485,Z6858,Z2485,Z2485⟩,⟨Z3470,Z7630,Z3470,Z3470⟩⟩,⟨⟨(R u82 Z908 82),Z5051,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u97 Z1909 97),(R (R Z5614 u32 32) u96 96),(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2663,Z7006,Z2663,Z2663⟩,⟨Z3716,Z7802,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4319 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z5775,Z2157,Z2157⟩,⟨(R Z2876 u127 127),Z7234,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z551,(R Z4859 u107 107),Z551,Z551⟩,⟨(R u28 Z1396 28),(R Z5371 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2320 u61 61),Z6725,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3193 62),Z7453,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u97 Z1743 97),Z5491,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R u57 Z2525 57),Z6881,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3531,Z7682,Z3531,Z3531⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5102 u32 32) u96 96),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1950,(R (R Z5633 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u36 Z2680 36),Z7034,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3759,Z7826,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3823,Z7852,(R (R u1 Z18 1) u33 33)⟩,⟨(R u82 Z1008 82),Z5152,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2007 71),Z5714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2740 u61 61),Z7080,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4748,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z5274,Z1221,Z1221⟩,⟨Z2212,Z5818,Z2212,Z2212⟩,⟨(R u128 Z2922 128),Z7268,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z590,Z4891,Z590,Z590⟩,⟨(R Z1472 u61 61),Z5404,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6786,Z2401,Z2401⟩,⟨Z3353,Z7482,Z3353,Z3353⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨(R u36 Z1828 36),Z5536,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6911,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3596,Z7730,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3859,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5187,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨(R u62 Z2786 62),Z7151,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z453,(R (R Z4800 u32 32) u96 96),Z453,Z453⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5308 u124 124),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2254,(R Z5850 u124 124),Z2254,Z2254⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4929,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1565,(R (R Z5436 u32 32) u96 96),Z1565,Z1565⟩,⟨(R (R Z2452 u107 107) u127 127),Z6834,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3425,Z7604,Z3425,Z3425⟩⟩,⟨⟨Z802,(R Z5034 u124 124),Z802,Z802⟩,⟨Z1879,(R (R Z5601 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2648,Z6971,Z2648,Z2648⟩,⟨Z3670,Z7788,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),Z5761,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2848,Z7197,Z2848,Z2848⟩⟩,⟨⟨Z515,(R (R Z4831 u32 32) u96 96),Z515,Z515⟩,⟨Z1379,(R (R Z5347 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2295,Z6433,Z2295,Z2295⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7393,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z678,Z4958,Z678,Z678⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5469,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨Z2489,Z6862,Z2489,Z2489⟩,⟨Z3475,Z7638,Z3475,Z3475⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),Z5062,(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨Z1924,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1924,Z1924⟩,⟨Z2667,Z7015,Z2667,Z2667⟩,⟨Z3733,Z7810,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4443 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5241 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R Z5781 u124 124),Z2162,Z2162⟩,⟨Z2881,Z7241,Z2881,Z2881⟩⟩,⟨⟨(R u28 Z556 28),Z4864,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1403 28),Z5376,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6739,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7458,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4983 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5496,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u121 Z2544 121),Z6886,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7698,Z3547,Z3547⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5117 u32 32) u96 96),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5638 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2684,Z7046,Z2684,Z2684⟩,⟨Z3775,Z7830,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R Z5159 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2016 71),(R Z5722 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2745 u61 61),Z7114,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4755 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1230 u96 96),Z5286,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨(R u57 Z2933 57),Z7277,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4899 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1490,(R Z5410 u124 124),Z1490,Z1490⟩,⟨(R u63 Z2409 63),Z6807,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3373,Z7486,Z3373,Z3373⟩⟩,⟨⟨(R Z779 u32 32),Z5017,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1832 36),Z5548,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2623,Z6916,Z2623,Z2623⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5195 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2054,Z5744,Z2054,Z2054⟩,⟨(R u62 Z2792 62),Z7163,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z461,Z4806,Z461,Z461⟩,⟨(R u28 Z1300 28),(R Z5325 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2258,(R Z5858 u124 124),Z2258,Z2258⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7351,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z653,(R Z4935 u124 124),Z653,Z653⟩,⟨(R Z1574 u32 32),(R (R Z5440 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2459,Z6848,Z2459,Z2459⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩,⟨⟨(R Z808 u96 96),(R Z5040 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1897 u33 33),(R (R Z5605 u32 32) u96 96),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2655,Z6984,Z2655,Z2655⟩,⟨Z3677,Z7792,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5219,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,Z7215,Z2857,Z2857⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z4835 u32 32) u96 96),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1386,Z5363,Z1386,Z1386⟩,⟨Z2300,Z6589,Z2300,Z2300⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7433,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨(R u97 (R u65 Z1703 65) 97),(R Z5475 u107 107),(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨(R u128 Z2499 128),Z6867,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3503,Z7656,Z3503,Z3503⟩⟩,⟨⟨Z938,(R Z5071 u124 124),Z938,Z938⟩,⟨Z1931,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),Z1931,Z1931⟩,⟨Z2671,Z7022,Z2671,Z2671⟩,⟨Z3739,Z7814,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R (R (R Z5245 u32 32) u96 96) u124 124),Z1186,Z1186⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5794 u107 107) u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2890,Z7247,Z2890,Z2890⟩⟩,⟨⟨(R u28 Z563 28),(R Z4870 u107 107),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1410 28),(R Z5380 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2347 u125 125),Z6744,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z7464,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4987 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u33 33),(R Z5506 u124 124),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2561,Z6892,Z2561,Z2561⟩,⟨Z3564,Z7705,Z3564,Z3564⟩⟩,⟨⟨Z977,(R (R Z5121 u32 32) u96 96),Z977,Z977⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5643 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2696,Z7052,Z2696,Z2696⟩,⟨Z3782,Z7834,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5174,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7121,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4771 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1234 u96 96),Z5292,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2246,(R Z5830 u124 124),Z2246,Z2246⟩,⟨(R u57 Z2940 57),Z7286,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z609,Z4911,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5418 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2418 63),Z6813,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3382,Z7584,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R Z5025 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1836 36),Z5574,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2637,Z6928,Z2637,Z2637⟩,⟨Z3649,Z7777,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z268,Z3873,Z268,Z268⟩,⟨(R Z1101 u18 18),Z5202,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2071,(R Z5750 u124 124),Z2071,Z2071⟩,⟨(R u63 Z2827 63),Z7168,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z485,(R (R Z4813 u32 32) u96 96),Z485,Z485⟩,⟨Z1341,Z5336,Z1341,Z1341⟩,⟨(R u36 Z2262 36),(R Z5869 u124 124),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7368,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z658,Z4944,Z658,Z658⟩,⟨(R (R Z1601 u96 96) u127 127),Z5457,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2475 u64 64),Z6854,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3455,Z7625,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z828 1),(R Z5045 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u97 Z1902 97),(R (R Z5610 u32 32) u96 96),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2659,Z6990,Z2659,Z2659⟩,⟨Z3710,Z7798,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4261 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5231,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨(R Z2872 u127 127),Z7225,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z4852,(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨(R Z1390 u92 92),Z5367,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z6685,Z2313,Z2313⟩,⟨(R u62 Z3189 62),Z7439,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4971,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1723 36),Z5481,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2509 57),Z6876,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7668,Z3521,Z3521⟩⟩,⟨⟨Z948,(R Z5086 u124 124),Z948,Z948⟩,⟨Z1942,(R (R Z5628 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u36 Z2676 36),Z7030,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3755,Z7822,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4667 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u32 32),Z5262,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5800 u107 107) u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z2904 u64 64),Z7260,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z574,(R (R Z4874 u107 107) u124 124),Z574,Z574⟩,⟨(R u28 Z1418 28),Z5390,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 Z2358 62),Z6755,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3325,Z7469,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),(R Z5003 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1820 36),(R (R Z5513 u32 32) u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2581,Z6896,Z2581,Z2581⟩,⟨Z3581,Z7714,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z988 28),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1986 7),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7066,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3789,Z7843,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,Z7849,(R u1 Z12 1)⟩,⟨Z1002,(R Z5148 u107 107),Z1002,Z1002⟩,⟨(R u7 Z1995 7),Z5711,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2723,Z7077,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z344 7),Z4741,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z5270,Z1212,Z1212⟩,⟨Z2200,(R Z5811 u107 107),Z2200,Z2200⟩,⟨(R u128 Z2913 128),Z7265,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z583,Z4886,Z583,Z583⟩,⟨Z1461,Z5397,Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6762,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,Z7479,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),Z5009,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1825 36),(R (R Z5518 u32 32) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u82 Z2590 82),Z6906,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3840,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1058,(R Z5181 u124 124),Z1058,Z1058⟩,⟨Z2038,Z5734,Z2038,Z2038⟩,⟨(R u62 Z2780 62),Z7142,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4782 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R Z5301 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2251 36),(R Z5841 u124 124),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7292,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z635,(R (R Z4924 u32 32) u96 96),Z635,Z635⟩,⟨(R u62 Z1519 62),(R (R Z5433 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6830,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3399,Z7601,Z3399,Z3399⟩⟩,⟨⟨Z795,Z5031,Z795,Z795⟩,⟨(R u36 Z1843 36),(R (R Z5598 u32 32) u96 96),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2645,Z6942,Z2645,Z2645⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z288,Z3878,Z288,Z288⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5209 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z5757 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z2839 63),Z7191,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,(R (R Z4828 u32 32) u96 96),Z493,Z493⟩,⟨(R u28 Z1350 28),(R (R Z5344 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6273,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨(R u57 Z3022 57),Z7388,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z675,Z4955,Z675,Z675⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5465,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨(R u128 Z2486 128),Z6859,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3471,Z7634,Z3471,Z3471⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R Z5052 u124 124),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨Z1911,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1911,Z1911⟩,⟨Z2664,Z7007,Z2664,Z2664⟩,⟨Z3718,Z7806,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4425 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z5776,Z2159,Z2159⟩,⟨(R Z2877 u127 127),Z7237,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u28 Z552 28),Z4861,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1397 28),(R Z5373 u107 107),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2334,Z6726,Z2334,Z2334⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7454,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4980 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u97 Z1744 97),(R Z5492 u124 124),(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨(R u121 Z2535 121),Z6883,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z7683,Z3534,Z3534⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5111,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1951,(R (R Z5634 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2681,Z7038,Z2681,Z2681⟩,⟨Z3760,Z7827,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1009 82),(R Z5155 u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u71 Z2010 71),(R Z5715 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2741 u61 61),Z7081,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R Z5275 u124 124),Z1224,Z1224⟩,⟨Z2213,Z5819,Z2213,Z2213⟩,⟨Z2923,Z7271,Z2923,Z2923⟩⟩,⟨⟨(R Z593 u92 92),(R Z4892 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1484,Z5405,Z1484,Z1484⟩,⟨Z2402,Z6788,Z2402,Z2402⟩,⟨Z3355,Z7483,Z3355,Z3355⟩⟩,⟨⟨Z762,Z5014,Z762,Z762⟩,⟨(R u36 Z1829 36),(R Z5540 u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2613,Z6912,Z2613,Z2613⟩,⟨Z3609,Z7732,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5188 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2045,Z5740,Z2045,Z2045⟩,⟨(R u62 Z2787 62),Z7153,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z456,Z4802,Z456,Z456⟩,⟨Z1288,(R Z5310 u124 124),Z1288,Z1288⟩,⟨Z2255,Z5854,Z2255,Z2255⟩,⟨(R u121 Z2961 121),Z7328,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4931,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u63 Z1566 63),(R (R Z5437 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6835,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3427,Z7605,Z3427,Z3427⟩⟩,⟨⟨(R Z805 u96 96),Z5036,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1893 u33 33),(R (R Z5602 u32 32) u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2649,Z6975,Z2649,Z2649⟩,⟨Z3671,Z7789,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3882,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5762,Z2083,Z2083⟩,⟨Z2852,Z7198,Z2852,Z2852⟩⟩,⟨⟨Z518,(R (R Z4832 u32 32) u96 96),Z518,Z518⟩,⟨Z1381,(R (R Z5348 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2296,Z6513,Z2296,Z2296⟩,⟨(R u57 Z3032 57),Z7395,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4959,Z679,Z679⟩,⟨(R u97 (R u65 Z1698 65) 97),Z5470,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨(R u128 Z2490 128),Z6864,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨Z917,Z5066,Z917,Z917⟩,⟨Z1925,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1925,Z1925⟩,⟨Z2668,Z7017,Z2668,Z2668⟩,⟨Z3735,Z7811,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4445 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5242 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z5783,Z2166,Z2166⟩,⟨Z2884,Z7243,Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),(R Z4866 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1404 28),Z5377,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6740,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7459,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4984 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5497 u124 124),Z1765,Z1765⟩,⟨(R u121 (R u97 Z2547 97) 121),Z6888,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3548,Z7700,Z3548,Z3548⟩⟩,⟨⟨Z970,(R (R (R Z5118 u32 32) u96 96) u107 107),Z970,Z970⟩,⟨(R Z1973 u118 118),(R (R Z5639 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u36 Z2685 36),Z7048,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3776,Z7831,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5160 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5723 u107 107) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,Z7117,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4759 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1231,Z5288,Z1231,Z1231⟩,⟨Z2243,Z5825,Z2243,Z2243⟩,⟨(R u57 Z2935 57),Z7278,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4901 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5412,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z6809,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3375,Z7488,Z3375,Z3375⟩⟩,⟨⟨Z780,Z5018,Z780,Z780⟩,⟨(R u36 Z1833 36),(R Z5549 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,⟨Z3620,Z7772,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1078,Z5197,Z1078,Z1078⟩,⟨Z2058,(R Z5745 u124 124),Z2058,Z2058⟩,⟨Z2795,Z7164,Z2795,Z2795⟩⟩,⟨⟨Z478,Z4807,Z478,Z478⟩,⟨(R Z1313 u18 18),(R (R Z5327 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u36 Z2259 36),(R Z5860 u124 124),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7362,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,Z4937,Z654,Z654⟩,⟨Z1590,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1590,Z1590⟩,⟨Z2461,Z6849,Z2461,Z2461⟩,⟨Z3447,Z7614,Z3447,Z3447⟩⟩,⟨⟨(R Z809 u96 96),Z5042,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u97 Z1898 97),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2656,Z6985,Z2656,Z2656⟩,⟨Z3696,Z7793,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3886,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5220 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5766 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2858,Z7216,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z4836 u32 32) u96 96) u124 124),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z1387,(R Z5364 u107 107),Z1387,Z1387⟩,⟨Z2304,Z6633,Z2304,Z2304⟩,⟨(R u28 Z3080 28),Z7435,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z699 u94 94),Z4963,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 (R u65 Z1704 65) 97),(R Z5476 u107 107),(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨(R u128 Z2500 128),Z6869,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3505,Z7658,Z3505,Z3505⟩⟩,⟨⟨Z940,(R (R Z5075 u32 32) u96 96),Z940,Z940⟩,⟨Z1933,(R (R Z5625 u32 32) u96 96),Z1933,Z1933⟩,⟨(R u36 Z2672 36),Z7027,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3742,Z7815,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1189,Z5258,Z1189,Z1189⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5796 u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2897,Z7257,Z2897,Z2897⟩⟩,⟨⟨(R u28 Z565 28),(R Z4871 u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1414 28),(R Z5382 u107 107),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2351 62),Z6749,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,Z7465,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4988 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u97 Z1803 97),(R (R Z5510 u32 32) u96 96),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨Z2563,Z6893,Z2563,Z2563⟩,⟨Z3566,Z7707,Z3566,Z3566⟩⟩,⟨⟨(R u28 Z978 28),(R (R Z5122 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,(R (R Z5644 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2699,Z7059,Z2699,Z2699⟩,⟨Z3784,Z7837,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z1046,Z5175,Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7123,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z386,(R Z4775 u107 107),Z386,Z386⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨(R u36 Z2247 36),(R Z5833 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z2941 57),Z7287,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z615,Z4914,Z615,Z615⟩,⟨(R u62 Z1507 62),Z5424,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2420 63),Z6814,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3385,Z7586,Z3385,Z3385⟩⟩,⟨⟨(R Z784 u32 32),(R Z5026 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1837 36),(R Z5575 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2638,Z6937,Z2638,Z2638⟩,⟨Z3651,Z7778,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z269,Z3874,Z269,Z269⟩,⟨(R Z1102 u18 18),Z5204,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2072,(R Z5753 u107 107),Z2072,Z2072⟩,⟨(R u63 Z2830 63),Z7169,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4817 u107 107),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u28 Z1344 28),(R Z5338 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2281,Z6029,Z2281,Z2281⟩,⟨Z3018,Z7373,Z3018,Z3018⟩⟩,⟨⟨Z660,Z4945,Z660,Z660⟩,⟨(R (R Z1602 u96 96) u127 127),Z5458,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2477 u64 64),Z6855,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3456,Z7627,Z3456,Z3456⟩⟩,⟨⟨(R u82 Z901 82),Z5047,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u97 Z1903 97),(R (R Z5611 u32 32) u96 96),(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2660,Z6991,Z2660,Z2660⟩,⟨Z3712,Z7799,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4263 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5232,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z5771,Z2145,Z2145⟩,⟨(R Z2873 u127 127),Z7226,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨(R Z1391 u92 92),Z5368,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u61 61),Z6705,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3190 62),Z7440,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4973,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1724 36),Z5482,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2512 57),Z6878,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7669,Z3522,Z3522⟩⟩,⟨⟨Z950,(R (R Z5089 u32 32) u96 96),Z950,Z950⟩,⟨Z1945,(R (R Z5629 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2677,Z7031,Z2677,Z2677⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z5264,Z1205,Z1205⟩,⟨Z2190,(R Z5804 u107 107),Z2190,Z2190⟩,⟨(R u128 Z2909 128),Z7261,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z576,Z4876,Z576,Z576⟩,⟨(R (R u28 Z1419 28) u32 32),Z5391,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2360 62),Z6756,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,Z7470,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z5005,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1821 36),(R (R Z5514 u32 32) u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2582 u18 18),Z6897,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3583,Z7717,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z990 28),Z5141,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7067,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3801,Z7844,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42005 ok42005)
