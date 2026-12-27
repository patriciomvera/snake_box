import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486466127796380549144) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 9150548933142830039098) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 1130531063375659082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147479)) (node (node (lf 3288473613) (lf 954848888949997596) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 9150593983432754987092) (lf 4228309015) (lf 4228309015)) (node (lf 6510321755) (lf 8191029985643268849676) (lf 6510321755) (lf 6510321755)) (lf 3326221)) (node (node (lf 117659959222418) (lf 9150539918246993887276) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 7674737329858134196246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473749)) (node (node (lf 15235063971) (lf 1008905279020679220) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130500273828397082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 8560181056392919564330) (lf 1957999) (lf 1957999)) (lf 15435874315))) (node (node (node (lf 872488965) (lf 1080947480969691160) (lf 872488965) (lf 872488965)) (node (lf 1450155) (lf 9150666026733141884986) (lf 1450155) (lf 1450155)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456473)) (node (node (lf 12013756563) (lf 1008892085552283676) (lf 12013756563) (lf 12013756563)) (node (lf 991287) (lf 1117010363385856086) (lf 991287) (lf 991287)) (node (lf 1008927826794610844) (lf 8560036929110215540756) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195163)) (node (node (lf 119307280507017) (lf 125355869110316) (lf 119307280507017) (lf 119307280507017)) (node (lf 15369609413) (lf 1130485978969063432) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 7453250302382673575962) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145)) (node (node (lf 125905692565637) (lf 1080962874132480052) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 1103486373450989606) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992432) (lf 8560262124484747264048) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 7527046284777389129752))) (node (node (node (lf 73735) (lf 6715425576528734748700) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 112157300310092) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 8560036922513145774088) (lf 66526426882073) (lf 66526426882073)) (lf 893021)) (node (node (lf 117108525670547) (lf 7822230229749414133804) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 9150666042126304673878) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323098192) (lf 6493947550754970746902) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309873)) (node (node (lf 12483518610) (lf 9150404814656219037748) (lf 12483518610) (lf 12483518610)) (node (lf 15503909063) (lf 1130493675819008012) (lf 15503909063) (lf 15503909063)) (node (lf 15638257893) (lf 8560145024297365651492) (lf 15638257893) (lf 15638257893)) (lf 3285391)) (node (node (lf 319525) (lf 7896161326730020814902) (lf 319525) (lf 319525)) (node (lf 6375989323) (lf 1130512369530224682) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8191291225207982391364) (lf 974931) (lf 974931)) (lf 9150395792063801491480))) (node (node (node (lf 81000833945388945089052676) (lf 8264961085922410414108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 136353133035596) (lf 12550824099) (lf 12550824099)) (node (lf 14564368537) (lf 6124985642184786214924) (lf 14564368537) (lf 14564368537)) (lf 2105585)) (node (node (lf 7822230220957885309060) (lf 8855274919476792344620) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2105521) (lf 16643981402) (lf 2105521) (lf 2105521)) (node (lf 1876069) (lf 8781415873493153955862) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 990878240020267148) (lf 9150503893848021368884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564237449) (lf 1130488178931875862) (lf 14564237449) (lf 14564237449)) (node (lf 7315742821) (lf 8560145025396877279270) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 860209) (lf 123157516910646) (lf 860209) (lf 860209)) (node (lf 16175079633) (lf 1130514569895690302) (lf 16175079633) (lf 16175079633)) (node (lf 2056403) (lf 8781650089261079969866) (lf 2056403) (lf 2056403)) (lf 7822338305145354944536)))) (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 1116994970223067194) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834406084) (lf 1130534362313244752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986667575)) (node (node (lf 5436219409) (lf 8855392004271011168284) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 125358553464916) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 8560027917512914272268) (lf 6510321749) (lf 6510321749)) (lf 3260687)) (node (node (lf 48929945346069) (lf 117659287601196) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412128261) (lf 15435907174) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273252903) (lf 8560199059796312801302) (lf 57731273252903) (lf 57731273252903)) (lf 3408215)) (node (node (lf 15235113123) (lf 8412724202890844700724) (lf 15235113123) (lf 15235113123)) (node (lf 1671371) (lf 1130514567479771162) (lf 1671371) (lf 1671371)) (node (lf 1648379043718676558) (lf 8781650071668893925418) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 6346382606463792283672))) (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (node (lf 1400999) (lf 954875277229064268) (lf 1400999) (lf 1400999)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315284696)) (node (node (lf 46732801122323) (lf 9150611967044938924060) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120606745) (lf 8855446079352376918102) (lf 8120606745) (lf 8120606745)) (node (lf 12913153249393488019486) (lf 8781442893991406600212) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490077)) (node (node (lf 972861642219094152) (lf 1116987273641803820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 1130500272620437512) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 8781559990880253329434) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 131953475846196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 1130517866820010022) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419314385) (lf 7674728344649111994430) (lf 141303419314385) (lf 141303419314385)) (lf 8412490000317058220056))) (node (node (node (lf 1122313) (lf 7896017197248293535772) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 8855446073854818779212) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 7453277314084833198088) (lf 66526963769369) (lf 66526963769369)) (lf 2105595)) (node (node (lf 99516071190661) (lf 810742498040643628) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094009373) (lf 1080987063388209242) (lf 4094009373) (lf 4094009373)) (node (lf 1859683) (lf 8191048005539336503318) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 10478164998020038606868) (lf 8486340042399976734772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15637995717) (lf 1130507969470382092) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 6494019617145101828134) (lf 136905372803301) (lf 136905372803301)) (lf 3441009)) (node (node (lf 3288653833) (lf 8855392018564662329398) (lf 3288653833) (lf 3288653833)) (node (lf 7449862223) (lf 1130525563669954602) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8560199086184591867974) (lf 811091) (lf 811091)) (lf 7822239225953552613400))) (node (node (node (lf 112711552835717) (lf 8412553052910864777244) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 8855401042256591503444) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930329) (lf 7305577262904345001996) (lf 136904298930329) (lf 136904298930329)) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 8265060173910305767468) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 7674638250666331865110) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342663)) (node (node (lf 4228112407) (lf 8265096207105371308084) (lf 4228112407) (lf 4228112407)) (node (lf 15638143113) (lf 1130500273559961622) (lf 15638143113) (lf 15638143113)) (node (lf 7584194637) (lf 7969885243834116915238) (lf 7584194637) (lf 7584194637)) (lf 3375485)) (node (node (lf 1400875) (lf 8855473083357955145782) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130531062570352702) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 8781623070961850581072) (lf 1728691) (lf 1728691)) (lf 8855355973274968883224)))) (node (node (node (node (lf 1204357) (lf 8412724187497681911832) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9150611983537613340730) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1071978764957499486) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781975)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 126458065109076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 8191327223218675843084) (lf 6241820701) (lf 6241820701)) (lf 3227925)) (node (node (lf 1677893641) (lf 1116987273641672748) (lf 1677893641) (lf 1677893641)) (node (lf 11953940565910645915652) (lf 1117024657037197418) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214755541699262988326) (lf 8781587010278994346006) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391835)) (node (node (lf 6778363941) (lf 9150593965840568942644) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 1130534358689366042) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946257) (lf 7969885249331675054128) (lf 62129856946257) (lf 62129856946257)) (lf 8412417942723020161048))) (node (node (node (lf 11074084997) (lf 7822194192156302082076) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 8855392030659290234956) (lf 1958055) (lf 1958055)) (node (lf 9076798002144061472918) (lf 6272640657369000624136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007723)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 125358687682646) (lf 34638576050203) (lf 34638576050203)) (node (lf 1835231) (lf 7674755343157132083220) (lf 1835231) (lf 1835231)) (lf 3457321)) (node (node (lf 50031738740763) (lf 136350985551916) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1130514566271811592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161895) (lf 7969741127546529169444) (lf 7584161895) (lf 7584161895)) (lf 3359079)) (node (node (lf 1368103) (lf 837769593363054646) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1103509463195516966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 8560199081786545356862) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 94568200896536))) (node (node (node (lf 106507) (lf 8486313007608072929308) (lf 106507) (lf 106507)) (node (lf 3691405331) (lf 8855464088253328293964) (lf 3691405331) (lf 3691405331)) (node (lf 119311441764505) (lf 8781442887394336833544) (lf 119311441764505) (lf 119311441764505)) (lf 2105581)) (node (node (lf 117108525670533) (lf 7527091331768779194412) (lf 117108525670533) (lf 117108525670533)) (node (lf 174826577117214) (lf 15301640282) (lf 174826577117214) (lf 174826577117214)) (node (lf 6913024067) (lf 6494001593950499291158) (lf 6913024067) (lf 6913024067)) (lf 3309887)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (node (lf 14027382921) (lf 1130534357749841932) (lf 14027382921) (lf 14027382921)) (node (lf 1117024664621465828) (lf 7231916401692590342182) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391859)) (node (node (lf 7046750217) (lf 8486466144289054965814) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192721) (lf 1130512369932877872) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023669) (lf 8560226107782356140102) (lf 2023669) (lf 2023669)) (lf 8412535036313332006936))) (node (node (node (lf 112161729912964) (lf 9150422815860589019164) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 1026937269984641108) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189211) (lf 8191020978444014092300) (lf 52233044189211) (lf 52233044189211)) (lf 3350935)) (node (node (lf 100615582834835) (lf 9150503889449974857772) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624713411) (lf 131956428636256) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 7674701301061115166742) (lf 125909316706469) (lf 125909316706469)) (lf 3490125)) (node (node (lf 15100780697) (lf 8855392017465150701620) (lf 15100780697) (lf 15100780697)) (node (lf 1044953874094915720) (lf 1130514567211335702) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315497005) (lf 7969930279830390702118) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 10994736881380117200906) (lf 131953610063926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916739) (lf 1130534361507938372) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 8781650096957661364312) (lf 958549) (lf 958549)) (lf 8265096191712208519192)))) (node (node (node (node (lf 1597587) (lf 9150611964845915668504) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 9150620990736868098106) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 5534689829625983565832) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 14161191059) (lf 1116978477548650524) (lf 14161191059) (lf 14161191059)) (node (lf 450613) (lf 9150666041026793046100) (lf 450613) (lf 450613)) (node (lf 15101304989) (lf 7674521155976508391444) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 10268893333) (lf 123156845821996) (lf 10268893333) (lf 10268893333)) (node (lf 117111747289283) (lf 137999045009434) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 8781650060673777647638) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162629) (lf 1044925281758674980) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856716849) (lf 8560199074089963962416) (lf 62129856716849) (lf 62129856716849)) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 774704904928591900) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 963882477557563468) (lf 7583703085) (lf 7583703085)) (node (lf 66526426882133) (lf 7453232278088559411208) (lf 66526426882133) (lf 66526426882133)) (lf 1007725)) (node (node (lf 86321931657363) (lf 131951865233436) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126004372998078618) (lf 126458199326806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 8191327227616722354196) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 102265051635858) (lf 8412535051706494795828) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027736550504854511622) (lf 1130531058946473992) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121032805) (lf 7969786163542802956324) (lf 8121032805) (lf 8121032805)) (lf 3359083)) (node (node (lf 127005875298467) (lf 918834386655871030) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1130534359494672422) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 8560262132181328658494) (lf 974965) (lf 974965)) (lf 8264952076524132401176))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080976068272013388) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043033) (lf 8781650052977196253192) (lf 136903762043033) (lf 136903762043033)) (lf 17249018097)) (node (node (lf 7822122132367603810436) (lf 7822257251347178405932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564855) (lf 136347495776346) (lf 1564855) (lf 1564855)) (node (lf 15369789603) (lf 6494019608349008805910) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 121506572230805) (lf 8265060178308352278580) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564335813) (lf 1130496974890811412) (lf 14564335813) (lf 14564335813)) (node (lf 109412288176133265261609002) (lf 8191147093527231856678) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 303113) (lf 100062672404534) (lf 303113) (lf 303113)) (node (lf 12396716473473078771728) (lf 1130525564072607792) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 8781650087062056714310) (lf 2023651) (lf 2023651)) (lf 7527109335172172431384))) (node (node (node (lf 253963) (lf 8855355975473992138780) (lf 253963) (lf 253963)) (node (lf 134152566636692) (lf 8412724220483030745172) (lf 134152566636692) (lf 134152566636692)) (node (lf 104576584825608357357961290) (lf 6272568601973985820684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 100065759912082) (lf 8265096202707324796972) (lf 100065759912082) (lf 100065759912082)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 8781505945485701529622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342673)) (node (node (lf 2886000675) (lf 8486466143189543338036) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1130534358420930582) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 8781623047872106397734) (lf 15906676941) (lf 15906676941)) (lf 12080021511)) (node (node (lf 12550758563) (lf 8265096210403906191418) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (lf 2007253) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 548869) (lf 963853890255241240) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 117660227125306) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726246480931749908) (lf 1130534361910591562) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447)) (node (node (lf 5435957261) (lf 8265096193911231774748) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 123159530176596) (lf 3691307031) (lf 3691307031)) (node (lf 6241869909) (lf 8781325796003048243212) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 46734412128323) (lf 131956697071716) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 11476983971) (lf 98963160776756) (lf 11476983971) (lf 11476983971)) (node (lf 13691871426) (lf 1130507970409906202) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929895) (lf 8560199070791429079082) (lf 62129856929895) (lf 62129856929895)) (lf 868363))) (node (node (node (lf 1409359877) (lf 1116976278525526040) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 131953878499386) (lf 1450151) (lf 1450151)) (node (lf 122610110881991) (lf 7969669054559328321544) (lf 122610110881991) (lf 122610110881991)) (lf 141303956185305)) (node (node (lf 7748434236364146507923) (lf 8855446047466539712540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623129) (lf 14362034262) (lf 8120623129) (lf 8120623129)) (node (lf 1826911) (lf 8560054943508725055508) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 10268876937) (lf 8855473077860397006892) (lf 10268876937) (lf 10268876937)) (node (lf 15369674949) (lf 1130488177992351752) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 8781415875692177211418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 125906229436549) (lf 1116991671688314932) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 1130507971215212582) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 8781623053369664536624) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 7822194189957278826520))) (node (node (node (lf 188423) (lf 6862999529118679597084) (lf 188423) (lf 188423)) (node (lf 1974449) (lf 1117004865827717196) (lf 1974449) (lf 1974449)) (node (lf 66526963769429) (lf 8781397851398063046664) (lf 66526963769429) (lf 66526963769429)) (lf 892989)) (node (node (lf 117110136283283) (lf 7896017206044386557996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 131955757547606) (lf 4094124061) (lf 4094124061)) (node (lf 15101321433) (lf 7010456384819777716246) (lf 15101321433) (lf 15101321433)) (lf 3391797)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1130494775330652172) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 8191327236412815376420) (lf 136905372803303) (lf 136905372803303)) (lf 3309935)) (node (node (lf 2617548809) (lf 954863182601158710) (lf 2617548809) (lf 2617548809)) (node (lf 7449731147) (lf 1130514568553513002) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 8781587035567761784900) (lf 1007715) (lf 1007715)) (lf 98966247473176))) (node (node (node (lf 81000834017446539126980612) (lf 100066027552796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 8265105231896812109908) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026649) (lf 6493920523659648335884) (lf 136903762026649) (lf 136903762026649)) (lf 2105569)) (node (node (lf 1237015) (lf 9150422824656682041388) (lf 1237015) (lf 1237015)) (node (lf 17181425840) (lf 9150612004428334268512) (lf 17181425840) (lf 17181425840)) (node (lf 59930162274341) (lf 7010555464011580047382) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 2080595991) (lf 112162266251316) (lf 2080595991) (lf 2080595991)) (node (lf 15637979273) (lf 1103473178237517846) (lf 15637979273) (lf 15637979273)) (node (lf 7315742797) (lf 7969876236634862157862) (lf 7315742797) (lf 7315742797)) (lf 3506553)) (node (node (lf 7046832137) (lf 8855464076158700388406) (lf 7046832137) (lf 7046832137)) (node (lf 131956429430988) (lf 1130517868430622782) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056371) (lf 8781695125257353756746) (lf 2056371) (lf 2056371)) (lf 918817892907712536)))) (node (node (node (node (lf 548883) (lf 83569997987864) (lf 548883) (lf 548883)) (node (lf 90673421238057828838834188) (lf 12482986042) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002018649834406036) (lf 1044953869060997208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791)) (node (node (lf 1204243) (lf 9150539909450900865052) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1035944469642133588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 8191102043237306908684) (lf 6510321741) (lf 6510321741)) (lf 3293455)) (node (node (lf 1677910025) (lf 1008900880974168108) (lf 1677910025) (lf 1677910025)) (node (lf 55531042021381) (lf 9150666050922397696102) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 7969930271034297679894) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 8486511179185817124916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13691871426) (lf 1130517866014703642) (lf 13691871426) (lf 13691871426)) (node (lf 16175194343) (lf 8191210149419573297200) (lf 16175194343) (lf 16175194343)) (lf 6715317487938654404632))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 1564843) (lf 8265096220299510841420) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 8191093033839028895752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1121531563521933528)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (node (lf 991257) (lf 9150593984532266614870) (lf 991257) (lf 991257)) (node (lf 12913148743045081579550) (lf 7674701299961603538964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522845)) (node (node (lf 1269787) (lf 11543593004) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 1130507969201946632) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 8191327230915257237530) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 1026919682161262724) (lf 136351522422836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132676) (lf 972868787232243750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 7674737351848366751806) (lf 132506789224625) (lf 132506789224625)) (lf 774702705905336344))) (node (node (node (lf 9739988966106397196292) (lf 810733700873879580) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 9150593979034708475980) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 7969786148149640167432) (lf 123709622509781) (lf 123709622509781)) (lf 2056429)) (node (node (lf 117108257235077) (lf 9150395803058917769260) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 1117015860944044122) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8781343815899115896854) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 10478164998020038606860) (lf 837768493851426868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13356277897) (lf 1130512367516958732) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 8560054953404329705510) (lf 16175145189) (lf 16175145189)) (lf 3457393)) (node (node (lf 7046832167) (lf 9150539923744552026166) (lf 7046832167) (lf 7046832167)) (node (lf 1712209) (lf 1130534359763107882) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8781560015069509140550) (lf 811059) (lf 811059)) (lf 7896026202248525037592))) (node (node (node (lf 112711552966797) (lf 8486340029205837201436) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074901) (lf 9150548947436481200212) (lf 4094074901) (lf 4094074901)) (node (lf 16711884953) (lf 7453151215494289850380) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 84023517546404981246148614) (lf 8412634126500250615852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 7969786155846221561878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)) (node (node (lf 6375596055) (lf 8412670159695316156468) (lf 6375596055) (lf 6375596055)) (node (lf 1044953874766020804) (lf 1103486372377247766) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7584194605) (lf 8191246172719034187814) (lf 7584194605) (lf 7584194605)) (lf 3391869)) (node (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 1130534361105285182) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 8781650092559614853200) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112160387203096)))) (node (node (node (node (lf 1335429) (lf 1008889886529028120) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 125356808634426) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 1130534363252768862) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 10134659219) (lf 1008892084881145884) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 1080980466318524500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241755165) (lf 8781650055176219508748) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 48929945329673) (lf 11543461932) (lf 48929945329673) (lf 48929945329673)) (node (lf 13758931139) (lf 16107044970) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118569510) (lf 8191327228716233981974) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3440987)) (node (node (lf 6778429477) (lf 123157382692916) (lf 6778429477) (lf 6778429477)) (node (lf 51132727140427) (lf 1130494776941264932) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129856946225) (lf 8191246178216592326704) (lf 62129856946225) (lf 62129856946225)) (lf 8486204919017992585240))) (node (node (node (lf 13221568645) (lf 8264916049926136627228) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 9150539935839179931724) (lf 1958079) (lf 1958079)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007707)) (node (node (lf 46732801122309) (lf 1116978477548781596) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178115550791936065562) (lf 1035945569153761366) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034212566) (lf 8191291198819703324692) (lf 15034212566) (lf 15034212566)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 7527091336166825705524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 1130517864806744072) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 8191102056431446442020) (lf 8121032807) (lf 8121032807)) (lf 3408231)) (node (node (lf 6912663591) (lf 102266795671606) (lf 6912663591) (lf 6912663591)) (node (lf 8707854107422429315212) (lf 1044926381270302758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107209818288) (lf 8191291221909447508030) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7527082313574408159256))) (node (node (node (lf 221195) (lf 810733701947621404) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 9150611993433217990732) (lf 12282405043) (lf 12282405043)) (node (lf 15101272279) (lf 8560145008904202862600) (lf 15101272279) (lf 15101272279)) (lf 2105565)) (node (node (lf 117110136348821) (lf 8855256905078282829868) (lf 117110136348821) (lf 117110136348821)) (node (lf 1432179320012849182) (lf 126450951569498) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 6913024035) (lf 7969741119849947774998) (lf 6913024035) (lf 6913024035)) (lf 3350935)) (node (node (lf 10537361549) (lf 7822338320538517733428) (lf 10537361549) (lf 10537361549)) (node (lf 15638143175) (lf 1130485979774369812) (lf 15638143175) (lf 15638143175)) (node (lf 61030211084331) (lf 7305703377987562766374) (lf 61030211084331) (lf 61030211084331)) (lf 3424627)) (node (node (lf 401445) (lf 8855401025763917086774) (lf 401445) (lf 401445)) (node (lf 12396644407632502292496) (lf 1130514568956166192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 8781587036667273412678) (lf 2056437) (lf 2056437)) (lf 8855256894083166552088))) (node (node (node (lf 112161730035853) (lf 102265050841116) (lf 112161730035853) (lf 112161730035853)) (node (lf 134152566751396) (lf 116555346821204) (lf 134152566751396) (lf 134152566751396)) (node (lf 51133398212635) (lf 8559955859918876213260) (lf 51133398212635) (lf 51133398212635)) (lf 3482023)) (node (node (lf 118207768879251) (lf 112161729380396) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 136354475212896) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 7969849206241004863510) (lf 130307766132901) (lf 130307766132901)) (lf 3178833)) (node (node (lf 1843357) (lf 9150539922645040398388) (lf 1843357) (lf 1843357)) (node (lf 1044953874766004360) (lf 1130517865746268182) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16175177957) (lf 8191291208715307974694) (lf 16175177957) (lf 16175177957)) (lf 3506557)) (node (node (lf 11611234467) (lf 136351656640566) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1130514570432561222) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 8781695132953935151192) (lf 958517) (lf 958517)) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 126456320278586) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907527) (lf 7969660047360073564168) (lf 65427317907527) (lf 65427317907527)) (lf 8121147497)) (node (node (lf 10403111059) (lf 10469720092) (lf 10403111059) (lf 10403111059)) (node (lf 3691421721) (lf 131955623329876) (lf 3691421721) (lf 3691421721)) (node (lf 14832804045) (lf 7969669061156398088212) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 84122774184073) (lf 1026915280154820652) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311491) (lf 138000118751274) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 8781695096670051434518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 1130534359360454692) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 7969930285327948841008) (lf 62129722499121) (lf 62129722499121)) (lf 6641602569237720039448))) (node (node (node (lf 11074183301) (lf 8855211860285916020764) (lf 11074183301) (lf 11074183301)) (node (lf 7583703057) (lf 9150548943038434689100) (lf 7583703057) (lf 7583703057)) (node (lf 48934106603545) (lf 7674593206973476683784) (lf 48934106603545) (lf 48934106603545)) (lf 1007709)) (node (node (lf 99516071190675) (lf 136349911810076) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998013082) (lf 1080981565830152278) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517712) (lf 8560262109091584475156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325)) (node (node (lf 10470252690) (lf 8486322028001467220020) (lf 10470252690) (lf 10470252690)) (node (lf 98531217821735768159698950) (lf 1130534357481406472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 8191147092427720228900) (lf 8121098345) (lf 8121098345)) (lf 3391851)) (node (node (lf 15503646887) (lf 8855355989767643299894) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1130500274902138922) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 8781623061066245931070) (lf 958563) (lf 958563)) (lf 8412526029114077249560))) (node (node (node (lf 24740152582149) (lf 6863008536317934354460) (lf 24740152582149) (lf 24740152582149)) (node (lf 12550856883) (lf 1117004865827848268) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 8781695088973470040072) (lf 15101272277) (lf 15101272277)) (lf 17249018081)) (node (node (lf 7822230220957885309074) (lf 8412553061706957799468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564849) (lf 868442) (lf 1564849) (lf 1564849)) (node (lf 15504007363) (lf 7674611229068567592982) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 10537312397) (lf 8412634130898297126964) (lf 10537312397) (lf 10537312397)) (node (lf 15638077637) (lf 1130500273425743892) (lf 15638077637) (lf 15638077637)) (node (lf 109412288167125515646877738) (lf 8560081975002093977638) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)) (node (node (lf 860197) (lf 1116992771199811638) (lf 860197) (lf 860197)) (node (lf 15101206733) (lf 1130531061630828592) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 8781695123058330501190) (lf 2023635) (lf 2023635)) (lf 8412553050711841521688))) (node (node (node (lf 647199) (lf 9150503880653881835548) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8486511196778003169364) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 7231799293808627335180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 117657945956498) (lf 8412670155297269645356) (lf 117657945956498) (lf 117657945956498)) (node (lf 14161633475) (lf 1080989262411546724) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 7453367393773962166294) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375445)) (node (node (lf 11208532131) (lf 963869283418030132) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1130493676758532122) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 8560289140584953397286) (lf 15906676909) (lf 15906676909)) (lf 12080021515)) (node (node (lf 102266125508770) (lf 9150539925943575281722) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 1130517869235929162) (lf 46734814781461) (lf 46734814781461)) (lf 2007221) (lf 116558433779736))))) (node (node (node (node (node (lf 155659) (lf 8855401009271242670104) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 102261695660090) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400518164) (lf 1130522267685158992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986798679)) (node (node (lf 3288473609) (lf 8412670146501176623132) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 1026937270387376212) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869901) (lf 7674539165976971395084) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 13745439023113) (lf 8265105209906579554348) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 136354743648356) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 8781541974282720559126) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)) (node (node (lf 12013854883) (lf 1116991671688183860) (lf 12013854883) (lf 12013854883)) (node (lf 13691871426) (lf 1130511268944838682) (lf 13691871426) (lf 13691871426)) (node (lf 62129856897103) (lf 8560262121186212380714) (lf 62129856897103) (lf 62129856897103)) (lf 16643981319))) (node (node (node (lf 4630585349) (lf 10201415704) (lf 4630585349) (lf 4630585349)) (node (lf 1564849) (lf 136351925076026) (lf 1564849) (lf 1564849)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (lf 9445854497302812360920)) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 434201) (lf 8412724221582542372950) (lf 434201) (lf 434201)) (node (lf 53332690034775) (lf 7674638249566820237332) (lf 53332690034775) (lf 53332690034775)) (lf 3391773)) (node (node (lf 14563877013) (lf 9150620983040286703660) (lf 14563877013) (lf 14563877013)) (node (lf 14295801989) (lf 1130494775062216712) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 8191210137324945391642) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 810742502000967812) (lf 12080463924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886871749) (lf 1130512369261789222) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577312604388730732592) (lf 8781650074967428808752) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 7895981166252251250712))) (node (node (node (lf 319495) (lf 7527082315773431414812) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 13690945612) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 6494019600652427411464) (lf 53332287332377) (lf 53332287332377)) (lf 761917)) (node (node (lf 99516339658901) (lf 8264952087519248678956) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 136353804124246) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 7674539171474529533974) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 15944730714125) (lf 7896044232040197341236) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200121538) (lf 1130496974353940492) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175145191) (lf 8560289139485441769508) (lf 16175145191) (lf 16175145191)) (lf 3375473)) (node (node (lf 7046750245) (lf 8265096208204882935862) (lf 7046750245) (lf 7046750245)) (node (lf 6375989319) (lf 1130517867088445482) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8781650085962545086532) (lf 1007699) (lf 1007699)) (lf 6863008534118911098904))) (node (node (node (lf 81000834017453136398098442) (lf 7822257242551085383708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1482805) (lf 8412679184486756958292) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 7010429357724455305228) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 47832447000599) (lf 102266124582956) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 7231916392896497319958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 4228112411) (lf 7896161325630509187124) (lf 4228112411) (lf 4228112411)) (node (lf 15638143185) (lf 1130494776001740822) (lf 15638143185) (lf 15638143185)) (node (lf 7315742765) (lf 8191237165519779430438) (lf 7315742765) (lf 7315742765)) (lf 3187075)) (node (node (lf 860169) (lf 125356540198966) (lf 860169) (lf 860169)) (node (lf 1728595) (lf 1130522266477199422) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8191327260602071187536) (lf 1859795) (lf 1859795)) (lf 8486421091800106762264)))) (node (node (node (node (lf 548899) (lf 1116976278525394968) (lf 548899) (lf 548899)) (node (lf 90673421238059478307602444) (lf 9150593969139103825978) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9002984002601856041108) (lf 1071975466422616152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130775)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 8855473099850629562452) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 8560036924712169029644) (lf 6510321693) (lf 6510321693)) (lf 3326223)) (node (node (lf 48929945346057) (lf 94565114265644) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953868503918561476612) (lf 131956831289446) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798918) (lf 8191291199919214952470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135)) (node (node (lf 1351717) (lf 1008905279691817012) (lf 1351717) (lf 1351717)) (node (lf 1663170) (lf 1130522264061280282) (lf 1663170) (lf 1663170)) (node (lf 16108085478) (lf 8560145030894435418160) (lf 16108085478) (lf 16108085478)) (lf 6862891440528599253016))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 1958059) (lf 8412670172889455689804) (lf 1958059) (lf 1958059)) (node (lf 9076798002144061571222) (lf 8560027915313891016712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410180968664)) (node (node (lf 46731190542357) (lf 8855473069064303984668) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399003) (lf 123159664394326) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034212566) (lf 8560145015501272629268) (lf 15034212566) (lf 15034212566)) (lf 3260711)) (node (node (lf 50029725442067) (lf 9150666019036560490540) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311429) (lf 1130511267736879112) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 8781650062872800903194) (lf 7047274597) (lf 7047274597)) (lf 3506533)) (node (node (lf 8412526040113556504708) (lf 837769592289312822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 1130522264866586662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014928) (lf 8560181067388035842110) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 8855211858086892765208))) (node (node (node (lf 10268778629) (lf 8264952078723155656732) (lf 10268778629) (lf 10268778629)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 8191147077034557440008) (lf 14564384981) (lf 14564384981)) (lf 2056413)) (node (node (lf 117110136316053) (lf 98967589650476) (lf 117110136316053) (lf 117110136316053)) (node (lf 1432179320012849182) (lf 15033172058) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 7181475939) (lf 8191093041535610290198) (lf 7181475939) (lf 7181475939)) (lf 3162431)) (node (node (lf 85837127663780156267462668) (lf 8855274923874838855732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564335815) (lf 1130517865075179532) (lf 14564335815) (lf 14564335815)) (node (lf 16712016101) (lf 8781415882289246978086) (lf 16712016101) (lf 16712016101)) (lf 3482023)) (node (node (lf 319497) (lf 116560447045686) (lf 319497) (lf 319497)) (node (lf 62128917192783) (lf 1130507971886301232) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7969930297422576746566) (lf 679987) (lf 679987)) (lf 819738701105381400))) (node (node (node (lf 94568470126724) (lf 837755299711893532) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (node (lf 9150593986187843240088) (lf 7674512144379207122956) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260675)) (node (node (lf 84023517546408279848181766) (lf 918828889097732140) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5570617411) (lf 15033253984) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304034852) (lf 8191147084731138834454) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211)) (node (node (lf 6375858207) (lf 8486457135990288580660) (lf 6375858207) (lf 6375858207)) (node (lf 972891882010476680) (lf 1130507970141470742) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693645) (lf 8560199068592405823526) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 10994520700901422022666) (lf 12214681654) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107619411) (lf 1130512371275055172) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 8781695128555888640080) (lf 991349) (lf 991349)) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597573) (lf 9150593950447406153752) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1035930175990972474) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1130534363923857512) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 10403094675) (lf 1026906483659063324) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 1117009263874359380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 8781695091172493295628) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 5972893717) (lf 8412724198492798189612) (lf 5972893717) (lf 5972893717)) (node (lf 14295802051) (lf 16643981418) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643239) (lf 8560262110191096102934) (lf 128108608643239) (lf 128108608643239)) (lf 3473755)) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1130496975964553252) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 8560181059691454447664) (lf 62129856913489) (lf 62129856913489)) (lf 702645111867277336))) (node (node (node (lf 10000375941) (lf 8412490002516081475612) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731369638) (lf 116561923440716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 83417800140907063963435012) (lf 10469851164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 8855473100950141190230) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827030) (lf 8560226080294565445652) (lf 1827030) (lf 1827030)) (lf 3260715)) (node (node (lf 85232590957989897410068490) (lf 7822239241346715402292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027664488512300269574) (lf 1130522262853320712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 8560036937906308562980) (lf 66528037642341) (lf 66528037642341)) (lf 3424615)) (node (node (lf 10847144912192639614982) (lf 7822338321638029361206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898083468) (lf 1130531060959739942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464106941382832) (lf 8560226103384309628990) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7896017195049270280216))) (node (node (node (lf 352267) (lf 8855247889082935050268) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 1035940071595622476) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 8191327221019652587528) (lf 16711885015) (lf 16711885015)) (lf 1941725)) (node (node (lf 117110136283269) (lf 9150404810258172526636) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325111) (lf 15435874394) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 8191102048734865047574) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 14832345243) (lf 7896125296833490157620) (lf 14832345243) (lf 14832345243)) (node (lf 14564253833) (lf 1130488178797658132) (lf 14564253833) (lf 14564253833)) (node (lf 61030076604459) (lf 7453277330577507614758) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 3288637449) (lf 9150548930943806783542) (lf 3288637449) (lf 3288637449)) (node (lf 12396716465226540220432) (lf 1130517867491098672) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 8781623065464292442182) (lf 2007251) (lf 2007251)) (lf 9150404799263056248856))) (node (node (node (lf 918828892453707908) (lf 7822338307344378200092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134152566751380) (lf 1117009263874228308) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909905947) (lf 8781316788803793485836) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 118209782161559) (lf 7896161321232462676012) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 8191210135125922136086) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 1843353) (lf 116560312827956) (lf 1843353) (lf 1843353)) (node (lf 1663051) (lf 1130522263792844822) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 8781587019075087368230) (lf 16175177933) (lf 16175177933)) (lf 3539325)) (node (node (lf 12550774955) (lf 9150503897146556252218) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 1130517868967493702) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 8781695136252470034526) (lf 2040053) (lf 2040053)) (lf 954846691000483864)))) (node (node (node (node (lf 106663500726404) (lf 8855473066865280729112) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062944631225090188) (lf 1080966172667363386) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 6124994647185017716744) (lf 52232641372183) (lf 52232641372183)) (lf 8121147481)) (node (node (lf 12013723795) (lf 8412724189696705167388) (lf 12013723795) (lf 12013723795)) (node (lf 8120623157) (lf 136353669906516) (lf 8120623157) (lf 8120623157)) (node (lf 14832803997) (lf 8191029990041315360788) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 10268893321) (lf 8855464070661142249516) (lf 10268893321) (lf 10268893321)) (node (lf 125908377182403) (lf 138002266234954) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 8191102050933888303130) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)) (node (node (lf 99517413499013) (lf 9150620987438333214772) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939107644646129676) (lf 1130496976098770982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454063665) (lf 8781587024572645507120) (lf 62129454063665) (lf 62129454063665)) (lf 6715389545532692463640))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862660481040) (lf 117661435084876) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526963769431) (lf 7969741112153366380552) (lf 66526963769431) (lf 66526963769431)) (lf 1007677)) (node (node (lf 117108257235091) (lf 6862999537914772619308) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 1117010363385987158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 8781623037976501747732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861)) (node (node (lf 12483526811) (lf 819754095341912116) (lf 12483526811) (lf 12483526811)) (node (lf 14430036163) (lf 1130485979237498892) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404901) (lf 8560081973902582349860) (lf 132506789404901) (lf 132506789404901)) (lf 3441003)) (node (node (lf 126456052375714) (lf 9150503894947532996662) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 1130507971483648042) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 8781650082664010203198) (lf 1007735) (lf 1007735)) (lf 810731502924365848))) (node (node (node (lf 42334217805837) (lf 7527091322972686172188) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 13691076684) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 5534689831825006821388) (lf 136904298930389) (lf 136904298930389)) (lf 2105593)) (node (node (lf 7822230218758660702340) (lf 8486340038001930223660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17248542897) (lf 1117024657037197402) (lf 17248542897) (lf 17248542897)) (node (lf 15504007331) (lf 7969759134248457289750) (lf 15504007331) (lf 15504007331)) (lf 3293509)) (node (node (lf 14832345237) (lf 918833287144243252) (lf 14832345237) (lf 14832345237)) (node (lf 14027366537) (lf 1130514567077117972) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 8781442903887011250214) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 7046733833) (lf 12214550582) (lf 7046733833) (lf 7046733833)) (node (lf 16174948557) (lf 1130534360165761072) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 8560226109981379395658) (lf 2023603) (lf 2023603)) (lf 837753100688637976))) (node (node (node (lf 9961593097067841011718) (lf 112160655638556) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 3691405335) (lf 1008922871877861460) (lf 3691405335) (lf 3691405335)) (node (lf 104576584816600607743361050) (lf 7453160222693544607756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178765)) (node (node (lf 963870386017198226) (lf 954857686116761644) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15235375299) (lf 1117018059967381604) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 7674728322658879438870) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391829)) (node (node (lf 11476967587) (lf 9150548929844295155764) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1130494776270176282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 8781650069469870669862) (lf 15906480301) (lf 15906480301)) (lf 837769590141796359)) (node (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1130522267282505802) (lf 48933972254741) (lf 48933972254741)) (lf 2023543) (lf 8265105198911463276568))))) (node (node (node (node (node (lf 548875) (lf 9150548914451132366872) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1080966172667232314) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 1130525566220091472) (lf 121510599237781) (lf 121510599237781)) (lf 7986798647)) (node (node (lf 5435957257) (lf 8486457122796149047324) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 8191093036038052151308) (lf 6241869853) (lf 6241869853)) (lf 3244303)) (node (node (lf 1677910037) (lf 9150548925446248644652) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 1117019159479009382) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 7674755344256643710998) (lf 61029942616103) (lf 61029942616103)) (lf 3359063)) (node (node (lf 15235080355) (lf 12080332852) (lf 15235080355) (lf 15235080355)) (node (lf 13691871426) (lf 1130512368456482842) (lf 13691871426) (lf 13691871426)) (node (lf 1648379043718709326) (lf 8781623050071129653290) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 16643981323))) (node (node (node (lf 1409392645) (lf 9150666008041444212760) (lf 1409392645) (lf 1409392645)) (node (lf 1958065) (lf 7896161338824648720460) (lf 1958065) (lf 1958065)) (node (lf 122609976533143) (lf 6493992579054663139336) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284712)) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (node (lf 991285) (lf 1008923971389489238) (lf 991285) (lf 991285)) (node (lf 12913153249393756454942) (lf 8560081965106489327636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440925)) (node (node (lf 14563877001) (lf 1080958476085968940) (lf 14563877001) (lf 14563877001)) (node (lf 15369543813) (lf 1130496974085505032) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 7969885237237047148570) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 1026919682631049378) (lf 9150666023434607001652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 8781695110963702595632) (lf 132507057856721) (lf 132507057856721)) (lf 8264916047727113371672))) (node (node (node (lf 581639) (lf 7822230220953321111580) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 7231916385199915925512) (lf 66526426865689) (lf 66526426865689)) (lf 14020074998952721350716)) (node (node (lf 117108525703317) (lf 8486313016404165951532) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1026943867054456922) (lf 4094074909) (lf 4094074909)) (node (lf 9445746397716005191888) (lf 7969687076654419230742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522869)) (node (node (lf 33537051025429) (lf 8264979113515059462196) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564253893) (lf 1130500272888872972) (lf 14564253893) (lf 14564253893)) (node (lf 16712016103) (lf 8781695104366632828964) (lf 16712016103) (lf 16712016103)) (lf 3408241)) (node (node (lf 401447) (lf 954863183674900534) (lf 401447) (lf 401447)) (node (lf 7449731143) (lf 1130522265135022122) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 8781695121958818873412) (lf 1007667) (lf 1007667)) (lf 7527091320773662916632))) (node (node (node (lf 112710479093893) (lf 8264979100320919928860) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074931) (lf 963886875604074580) (lf 4094074931) (lf 4094074931)) (node (lf 15101272217) (lf 7231790286609372577804) (lf 15101272217) (lf 15101272217)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 7822338316140471222316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 9150621011627589025888) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 7305703369191469744150) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 6375596059) (lf 954862083089530932) (lf 6375596059) (lf 6375596059)) (node (lf 15638077577) (lf 1130496975025029142) (lf 15638077577) (lf 15638077577)) (node (lf 7584194661) (lf 7453376409769309945894) (lf 7584194661) (lf 7584194661)) (lf 3219847)) (node (node (lf 10920940892388130586632) (lf 1035927976967716918) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 5839167571) (lf 1130525565012131902) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8560262142076933308496) (lf 1859763) (lf 1859763)) (lf 918817893981454360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201284632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 123157785346106) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1130534362850115672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130743)) (node (node (lf 1812111379) (lf 8265105201110486532124) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 9150621005030519259220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 8781397853597086302220) (lf 6241820749) (lf 6241820749)) (lf 3178773)) (node (node (lf 5972893719) (lf 1080958476085837868) (lf 5972893719) (lf 5972893719)) (node (lf 11953940561512599404548) (lf 136354877866086) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 8560226081394077073430) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 3557138469) (lf 8855446060660679245876) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1130525562596212762) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8191237171017337569328) (lf 1974385) (lf 1974385)) (lf 7822122132363240767512))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 1564839) (lf 954875278302806092) (lf 1564839) (lf 1564839)) (node (lf 9076770979996205891734) (lf 8781388844198808289288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056315)) (node (node (lf 46732801155093) (lf 9150620974244193681436) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 8486529212276024311894) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212566) (lf 8560181044298291658772) (lf 15034212566) (lf 15034212566)) (lf 3309863)) (node (node (lf 50031738724379) (lf 131952938975276) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182341) (lf 1130512367248523272) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 6494001601647080685604) (lf 66528037642343) (lf 66528037642343)) (lf 3539301)) (node (node (lf 1026919682631049348) (lf 8486340043499488362550) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707800064226900869260) (lf 1130525563401519142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014896) (lf 8781541996272953114686) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 9150359763266782461976))) (node (node (node (lf 10201669764) (lf 8412526031313100505116) (lf 10201669764) (lf 10201669764)) (node (lf 3691405347) (lf 1026932872340865100) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043093) (lf 8560081958509419560968) (lf 136903762043093) (lf 136903762043093)) (lf 2105589)) (node (node (lf 99516339626117) (lf 6863008545114027376684) (lf 99516339626117) (lf 99516339626117)) (node (lf 174826577149982) (lf 1117018059967332442) (lf 174826577149982) (lf 174826577149982)) (node (lf 7181492323) (lf 8560027923010472411158) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 10478164998020038557708) (lf 9150422829054728552500) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15638077639) (lf 1130525561656688652) (lf 15638077639) (lf 15638077639)) (node (lf 16712081641) (lf 7010555472807673069606) (lf 16712081641) (lf 16712081641)) (lf 3359091)) (node (node (lf 860199) (lf 8265105215404137693238) (lf 860199) (lf 860199)) (node (lf 62128917192781) (lf 1130511270421233712) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 8191291226307494019142) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8264961083723387158552))) (node (node (node (lf 112160656171140) (lf 8855274910680699322396) (lf 112160656171140) (lf 112160656171140)) (node (lf 93091568025196665124454420) (lf 1008922871206723668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52233044189259) (lf 7969660049559096819724) (lf 52233044189259) (lf 52233044189259)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 8855355984270085161004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644359235) (lf 9150666047623862812768) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 8560081966206000955414) (lf 128108474425509) (lf 128108474425509)) (lf 3293515)) (node (node (lf 1286297) (lf 954862084163272756) (lf 1286297) (lf 1286297)) (node (lf 1044949476048404616) (lf 1130512368188047382) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315693613) (lf 8781559997477323096102) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 10994736873683535806474) (lf 9150666024534118629430) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14430150867) (lf 1130514570298343492) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 8560289168072744091736) (lf 958565) (lf 958565)) (lf 954846689926742040)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8855473085556978401338) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 5460866824533992112136) (lf 52232775720983) (lf 52232775720983)) (lf 1117028512710705334)) (node (node (lf 12013707411) (lf 85769021243420) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 14227947604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 6493929535256949604372) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 5972893705) (lf 9150593961442522431532) (lf 5972893705) (lf 5972893705)) (node (lf 15369543875) (lf 136355548954736) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 8781623039076013375510) (lf 131407277777095) (lf 131407277777095)) (lf 3490139)) (node (node (lf 99517413499043) (lf 9150611980239078457396) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 1130500274499485732) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 8781541988576371720240) (lf 62129856913457) (lf 62129856913457)) (lf 9150287705672744402968))) (node (node (node (lf 11074117765) (lf 8486276978811053899804) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 8265105227498765598796) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 7231871349203642138632) (lf 53332287348821) (lf 53332287348821)) (lf 2056379)) (node (node (lf 83418980732527781374738436) (lf 9150666010240467468316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998078634) (lf 9150621006130030886998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 8781587009179482718228) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 102814874558611) (lf 7896026217641687826484) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106338197510) (lf 1130525561388253192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161893) (lf 8781397866791225835556) (lf 7584161893) (lf 7584161893)) (lf 3457383)) (node (node (lf 15503515811) (lf 8265060179407863906358) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 1071947978631921702) (lf 5436465227) (lf 5436465227)) (node (lf 9445818463007429755056) (lf 8781587032269226901566) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 810731501850624024))) (node (node (node (lf 614411) (lf 9150395794262824747036) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 8781623031379431981064) (lf 14564384921) (lf 14564384921)) (lf 1153058959936815324)) (node (node (lf 6641530511650192507012) (lf 100067101294636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564859) (lf 131948912394330) (lf 1564859) (lf 1564859)) (node (lf 15369789635) (lf 8560036930209727168534) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 86322065875085) (lf 918833286070501428) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995657) (lf 1130494775867523092) (lf 15637995657) (lf 15637995657)) (node (lf 109412288176133265261609034) (lf 7969786164642314584102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)) (node (node (lf 7046832165) (lf 117659958689846) (lf 7046832165) (lf 7046832165)) (node (lf 101553901350691461298487312) (lf 1130522265537675312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056439) (lf 8560289158177139441734) (lf 2056439) (lf 2056439)) (lf 100065759117336))) (node (node (node (lf 253969) (lf 8265060165114212745244) (lf 253969) (lf 253969)) (node (lf 1098977826827436180) (lf 14227816532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 6051207673089068548108) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 118209782145171) (lf 954857685043019820) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 8560145016600784257046) (lf 130307497435301) (lf 130307497435301)) (lf 3293521)) (node (node (lf 15033663640) (lf 8265105214304626065460) (lf 15033663640) (lf 15033663640)) (node (lf 58829979623499) (lf 1130525562327777302) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 8191327237512327004198) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 102815948431523) (lf 7896161328929044070458) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (lf 2007269) (lf 8855392002071987912728)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 12483117114) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 6493929528659879837704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466164312)) (node (node (lf 14161207443) (lf 8486511165991677591580) (lf 14161207443) (lf 14161207443)) (node (lf 450585) (lf 1026938369496268886) (lf 450585) (lf 450585)) (node (lf 14832738461) (lf 8781325800401094754324) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 14563877015) (lf 9150611975841031946284) (lf 14563877015) (lf 14563877015)) (node (lf 14295867589) (lf 1130480481410842632) (lf 14295867589) (lf 14295867589)) (node (lf 8781695141208057757862) (lf 8560036932408750424090) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993)) (node (node (lf 125906229502117) (lf 126455917625396) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 1130500274633703462) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 8191327243009885143088) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 6862963498122637312024))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 1450157) (lf 1008918473160212556) (lf 1450157) (lf 1450157)) (node (lf 53332287348761) (lf 8191102041038283653128) (lf 53332287348761) (lf 53332287348761)) (lf 958525)) (node (node (lf 99516339626131) (lf 7527082324569524437036) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124085) (lf 14362165334) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457348688) (lf 8781650059574266019860) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801)) (node (node (lf 102265051635858) (lf 8855256909476329340980) (lf 102265051635858) (lf 102265051635858)) (node (lf 15503777987) (lf 1130488178260787212) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 8781442902787499622436) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 3288653861) (lf 112162400469046) (lf 3288653861) (lf 3288653861)) (node (lf 5302214727) (lf 1130511270018580522) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8781695118660283990078) (lf 974947) (lf 974947)) (lf 8855247886883911794712))) (node (node (node (lf 80999653353768227677749252) (lf 7822239228152575868956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 9150666036628746534988) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (lf 17248952545)) (node (node (lf 7822230220957683957892) (lf 837764095804915756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105535) (lf 16107044954) (lf 2105535) (lf 2105535)) (node (lf 1035953273856082082) (lf 8560054944608236683286) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162439)) (node (node (lf 14832345229) (lf 8855355988668131672116) (lf 14832345229) (lf 14832345229)) (node (lf 15638143173) (lf 1130534358286712852) (lf 15638143173) (lf 15638143173)) (node (lf 7584194667) (lf 8191210143922015158310) (lf 7584194667) (lf 7584194667)) (lf 3449251)) (node (node (lf 401417) (lf 1008906379203444790) (lf 401417) (lf 401417)) (node (lf 132506252353741) (lf 1130512370872401982) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 8191327257303536304202) (lf 2056419) (lf 2056419)) (lf 102264782405656))) (node (node (node (lf 1140957193) (lf 7896161312436369653788) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 8855446078252865290324) (lf 4228309031) (lf 4228309031)) (node (lf 1810525) (lf 7674521151578461880332) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 117659959230615) (lf 8855392013067104190508) (lf 117659959230615) (lf 117659959230615)) (node (lf 8338874188302428700867) (lf 15301689444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8781532967083465801750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130496975293464602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994217999302828) (lf 8781695105466144456742) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035945568885194763)) (node (node (lf 26941055131685) (lf 8265105217603160948794) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 1130525565817438282) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147495) (lf 8412679151501408124952))))))
set_option maxRecDepth 524288 in
private def p24606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c5f38e3b08ee2f82788ced708ee2f22167c07d0d121d0436782ce9e1f0e3c1c44f0d820a012a785c38f07a53c2608280e88837106c7054f078ba63c1676c8b90870315541c04f038aaa287a780c2b10016003409a837b03e13ade75b8bf9077e300a77fce8117c13bf65ed851717a13a8e7518bfe9df72f0c23b8ad48ea31db43a885ce97372f2c7468b9a9df301040254edb8042008c5a18edb16ad39de1e48e769def1d043674ef5979a0a1c5b446b78e361ada779cef317213a360be8e8c9de70ac45e546db8eae1b6a778c22117391ba636986e89d7f3afc03e4eef82fa0692771c07d07b210c43414ee197760ac45e64e99862e3852746c637041e07ea5cbc03b16ab05ec0d24b23808201fc02f804b0cf719ec33f482389020fb4252847a8c53129457245d3827e048c2e981af0bc6175c7488e8d0521174e2e981d9024606bc09f85e30bae0a4416d81df172d174e09185d30bc618dc3148ee31dc20692089c113021a2d4a314c63700220502091c1230c522d547778b23005e013a091c823170218a45aa81231d313bbe41181df17013bae0178123009d208e16d88229dcf1b8c19b4823827e178c2eb88228d031be436986809047088c1474629904604fc77382a71dd618a2776c2151d813bae2f185d7024e047c591829103be0b6c5c04629814a19342e985d70c9217842058629152a02c40b788b29dcf02942f185d304ea26925c6ceb9009d208e09f80a51dce174c2eb8649171a0a9415388231cbe189c1b48ee9964607340ef8b7d04462e025c6c5d30bae19243de8111022a0aac5918b8d13460da43134ee78ba6178c13a4e7b8c8e1d6c3b6876a8d631d3435847119cf6012a33ac6750e0504fe09f89ec88d31db4388413f827e0a8458a413f95b6174c2f185d70c9218dc14f82990c5220944d2845908d209d455f84af15da02ec06284a5027e2e3a3aec75f0eb91bf63b686fc9dcb18dc0fd8ee3802e39b2770c2751dbf02540a04edd8c920b8a76dc637012a055c09f4ed996fe15545c44e19846e08cc117874b0c92192c0e381e103be2ed459283670b662ea42cc892e97273864591420783aa2e4a0ffc20703fe2d1276bcbc31c762f0276ac38916820e3c01080609da705e428581b4972b04140734207840e08045ca467b8eae19ea768cb311c762cba767c3c3078e2e9c71d8ba49d9b010c03e8e9d01dd2d2e209841d096a2eba4f3c28313cd2d0671d838916960e8c5fa41ff83fe2d02765cba70a162fca764cba91d022d0a763cb7d1712142c71d8b869c17173c3238e0b0e9d3b165fa8ea9180d3b0e2738e838b9e3a0c3924ec1806e01b250bc131142d3afe34187650cf93af6016806c9d7718dc50d4eb98c9a00b401781609d6f0f0c1e38bf28ce31ba403e86710d1919ae3358eb58d0e01f2759c7570dc53ac6357871b0dcd3abe022804717493ab617583369d57142c19b4ea9884e12d2753c3c3078e3a965e98e3b17a13a8e71d8bf69d4305bc0274e9b9d3601f274fc7570d313a7634c87570d0d3a6e3448e3701cd1b0611e866f8cde1b0274cc1df16453a5e029805516fd3a565c0816316d13a4e0ad8e789cf739ec33b4e9182a63a1a747c11d009d3a3616d8e8b8c963a26115821a9cff304c1db8e7e8ccf0ee4023816700fa1a0c34386670cd61bcc37183d3094a0cd2743c63702793a1604980f89d071ddc3a74e8187460e2273fce17181139f611782928e771db439d41af8c6e39f20d3c1a7002606ba73ec09b028139ee3b286829cf300d40364e77878a0f0473acbf91c76300a3a5c22f044a2ee40e38bdc8ce719cc3a54e73802a006c0d24e7185561ec2737c3cb075539b631b81409cd70d2460a4e698c2a03d412e8290830f17e418f849b081106160c281870bd5399e2fa845f0a8e189233ac6750ec5399607a8292829304bc0a446c38eda1b0a731c0c51cc317ec12982749caf191c25f8e570ed5397e3078e529cbb38bc00e4e5b897a17c41f3871f0dfe100272cc0c50bea095413a4e578eda1c72718c5f907de114424e80c708151b163238e310d89395630684551ca71974728c5f50c511d4e3a985ce8d4f1a9c37fc75f0dfd150e2fa85430c16189a727c6fb0e1f1ddc3874e4d8b9e1c4c3af87529c971bec383c7770e0d39263af86c489bf005c00c84de9c8f182421f80e50841391624d857906520eaa721c75d0ebe1c7a720c5f709f219542044e3f82fe05f415e4e3d857208ac15e438585ee0e1271dc2f7071909ce2fd82728d9b024c06b42bd8c6e0af235fc23d059e1afc3b286cc9c731b9471bc7410d3538d612a827289db17bc2768e338c8e1ca4718c75f0edd38be0bf81810bd538b630684ae9c5716b411385b68c5b19743164e298c1618aa1ebc3b707ad389e08e81769c4b0464711c09301b1388624b83b49c3f11943164e1d8bea18b270dc637143d10c63b286f2885710c42ed842a9c332cc423b8b369c2f131425845d587ea0fdc2f485d504e638560d1819b0039384e24f86569c23121431983770ac6383e23c8e0d8c8e1c3c705c7770ed138263ad87278eda1c9a703c2091c0b191c35d874d0ee1380e319848506ee11f2700c48108f537fe2f285db0a4237f6118851a955337f453f8439155137f621e844314d137ee1f883f3003937e623087be9bef120431984a507da11e230fc5ed0c3d) (q (ReplayFast.packedGroup 6 0x8c45cd81f1046a2fcc7548b7085a712d4209804117f20b4c211809101d2043460741f180ca12c425b84b508260b3c0298165008201f434387570d321a143b386b30d061d9437982b109462e6c0bc81f106ee08d4169822705da16342c783d707c211d67628b7285db07240e88efc85a72fe47548b78846b05940298234801b0b3c0298165008201f434387570dc61a143b382b100ca128c31782d31e2e2c7425a8413066a1acc350805300160034176813303e207b424382c90aa6383a169c47505a608c4601447588ea0b4c7944bad896e0f6223ac2d3044e300a169c2cf00a60594020807d0d0e1d5c37186850ece1acc35080651e02106a167c16500ca014c1678e3b05a62eb4114822d04423c941e38474975b12c41c483751dae0ee41ed8bc485a712d4209838d05ca38ec02082d30452088403e86870eae1b8c7928b4f80820cd2169c38d05ca0dd40208ed70ce2106a167c065059e0b4c1de83c30b0f385c5fd42d382ca0194029804100fa1a1c3ab86e30d320b4c1148bc30b0e2f047548b67096a0244209842301d204345e3458785d6106e020841a85a70b3c03282d30442161c032816500a6010403e86870eae1a645a78b9b80822e947548b65096a0244209842301d204345d64b4f808201f434387570d320b2c25a84131e463aa421181c91693010477a8bd716d20434076458782ca3ca4029804100fa1a1c3ab86e305d6106e25a841306690b4e0298165008201f434387570dc62f0c5ce841b17823aa41698b6688370104175850b0676104c25a42cf855e2f2c1148bb9059e106a169c4b501220a1c2098ecc859f2f2c1148bb903862e6a157c231044e08b479b423581220a1c76640659dce019416782af05a62f9c11a858685a72d24029816505620b4a5a4c07f010e2d3a5a3c6490c9618dc1e585990b66288a169ce3b18262fdc1e38f14855f01945e48229055d0b3e773806518262ffc167808517b20b6c5f3822105a516ae29283df8a162852167c06517fe0b3c5f383df0b0f08bc5d743df80ca08d616d8234859f3b9c0328c13059e08a4169cf1717910b3e773806518260f0c0298165008201f434287670d662ebc1678bc90aaa0ac40bc81f0859f0194157cbaf044208d60e48bd880cb3b9c1678065046a0b4c157807f010e08bc5a442af80ca3b9c167823505a60ab473b816700a6010403e86830d0e1a2c3b287570e3619f437986e30e8616ac1178bcd1e260f7c1578b4887bf16641ef85868b57088c11a43df808216ac2c183de8b5701042d546cf85b62f8a1efc3d907aa12941c7833505ca0e2a169c16700a60ac411183df05a519ae0ba8a0e8b573cac19c82e5094a3c2c1c542d39cee3c52157c2011e1e0bba11ac065059e3b9c11a82d3010a01fc0438b49044a0aba169cee7059e019411a82ad071a0b9471d8e7702ce014c020807d0d0e1d5c37182d3044a3c94335850b168d0b4e77382ad00823c4c7558ba2846b0e241c785d71c76177c29281e91cee059c02980410c6e0b2c158823505a601f403f808716823bfc50d850b1d910b4e2eb85df0a4a059c31b86890e821b3c5df82d31436287c2c18a231e6206cc5d28ba90a0a16ac5da4bbf8d121d043678f3d17712d1e0ef8b9e83ff142c16d8ba280cb01940ff8229045e2ef20ffc06503fe08ac1108b1b9746199e0e48bcc855b1d2c5f541ff839a2e72032c2cf1dce39dc0b380530082192c1c4838d071e006c00a82e505e2019411482231e222efc5dd8667004a021478e807d00b21a0c10d87650cfa1b5c031830f03fe13840d44065859e0e3400d8637055a08840fd806507bf021404382af9e723a045ea406583fa3b9c2eb82cf1c76177c292838d05e200641c48e7702ce014c02086370bc201f434487410d9e11d41578e8100ca287c1698a1b04f6160c51183df141e129450184330852047c07c406580a6010403e86830eca19f41c4838f025e01945a181c9168d0abe32686490c9618dc1da85b300d60abc0978a1f1436160c51144759772106e0e48bdc855b0b3c1c682e507120e3c7738f111796199c156807f1e390bbe0108062855f22e445a858311610ab67738e7700a6059c020807d0d161c6c3a186870eae1b8c2eb82cf1c76177c292847108ea18bc31b8f1116362e742858b091436162415782ad0abe0104795833905de106a167c4771e7611dc7998bc31dce39dc0b3805300820ac479f822317a602141674f3f88ee3ccc5e182b1174e09fc16585e30bae18dc14789b29e7b09fc1694f3388ee3cca79dcbe1045e08947944f33845208847944ee79dce089c1188bd903922eba756c3b700823ab2795c041066d3b9e7958231044e11dc0b380531e6638ec1c48e81071a0b9479c83dd0b1a140c792866b80820f143358ee69e73021403f8b469dcf01047734f3797763cd60e48b9c9e6708c41138f289e5708c411384771e5238ec1c4838d071e0b947954f3182ce014c020808707763cbe03e86830eca1bcc1ea4f2b9e563cb65d481c917a93cae3338f249e532f4c793c1c9174d3c965d28f2383922f42790c33500963c7e209810301f5199e02980870ccd301e609841d16f12d3e5a78e81180d3bfe5a88e8118112d265f38be3169211dc77f4f1d97922d145e284771d022f0a78dcf0107013c6631b82b114153c5e15886371e053c5602082ce9e27) (ReplayFast.packedGroup 6 0x14c0958041173e002403e81671d2a3aa45ec40098d0a1d9c376800904562eea004ce3b17a60034029838105d207445e7834917b5000e1e5812d0c92192c00085b3001a000c3698001009608a40298041001a04341e5812d0c92192c2d98003084e059403e86850ece1acc350812b0011109e1568bdf177a166471d8b1c80132f2c77980088097000c0068001079604b4324864b0b661a32001c3cb025a192432580010b660434006805300822f345e88bdd1636059471d822917a601f45cf86870eae1a642138bd90096000a213c4b5084e104c2118b4880070594029804100fa1a2c38d87430d121d0438c86850ece1bb434187650cee000400684ab0826129c2c483cf00060df2025cadb0b062b7a000c23304620434000816502c6114c5ef8ea916d9000609a804b079604d4029804100fa1a0c34287650ece19dc35086b308ea0ac40004475969e04d6096800d0c6e08b43ee410d879604b400685df0bae19243258333026a16cc23a822f0e961494369810d173d11d61e5812d0c92192c09a85b3001a28241148b1b08ea05945034475826a2824114800d025a2c6c029804100fa1a0c34287650ece1bcc37686f9055a2ef42cc847507aa3c3c5f046f9826a28241148053008201f434287670d661a84006812d0796192432585b316361be41588008941304b409a800d0796192432585b309861a36369868c89870ccc2eb85df0a4a2e7c0868bdc826b08cc0968231026a059426141358796014c0208b4100fa1a0c34287650ece19dc35086b317360004158804b83922e8a000c12d001a014c02086490c9618dc09a8009000216dc025854f055628225cdc053008204b403e86870eae1b8c34287670d421a0c3b2867703d2003477081350116002c0008091066a012c78f8b6896832d045a7c22d1e692d06096822d17752c765f0855515ad281e36982ac801300340298637026a281c004823903d92c6e31b87dd9dc2282a37ccbcb0da7166456f46cf97b210745b4468d83922ee22d5c1cd173d04b6111812c8b0f12d40ff84b088eb0bac1c0445382ca059c5f3412d85b604b2001c0410bbe175c1728003068a012c28e854705562b8220dc6e10ece1bb2096c12d039a2e8a167c3bb076e3a8a096c00d0c6e073450582b11de104362858ad480cb08845de400d80ca00340868085010e07c416d82ce821b0434117812c821b0434032841b1c2e3cb220dc10d00ca003423a412d80ca00340f8810d801a04b411882ad077a08bc08641ff88a610ba096c12d00ca12c425b84b5082600340ff82ad077a043416d8f251d52106c2c3816303922d922c3c599077a014c0208ee28837014c0958b9f1d2a2da404882831d9904360968065096a104c006805300822f7c754842316da2f940488163021a0e0e03e8e9d01d107fe1138233001a2c6a096c065001a04b40ff822f03e107fe096800d00ca014c02081ff055a0f1c20d86e30eae1a1c03e81311c2e175c19985df0a4a2ea42858eba83ff04b40068065046607c670b8be2825b07fc03284b1096e00340298041077204b411882ad045e2f342cc83d90df21b4c346807d02622d1a096c3b903fe019425884b7096a104c00680530082130c156812d026201f40f88382825b175c19985df0a4a04b2261c233163507fe111800d00ca07fc23ace170d9d106e1e38333096a104c020841b05ca0bac1c68ecb0671106e1e3841a83ff003411382ad03fe010403284b5082612c425b800d0666089c15684c307060f1c2eb85df0a4a014c23a8eba87070f1c19986830d0e1d943ab86f30dc60f4c19a8339071e0b941c18eca8987003411382ad078e019425884b7096a104c029804105d60cd436f86e30eca1d5c379868707a60ddc70d8475826201f2169c1c9174907c634387570dc61a0c3b286f300820bac75683350a16104c5cf84af0b322eb2096cebb0a162d1c5cf400d80ca0034042807f010e0b3c0f882b1025a088c5a08e170596128c2f185d70c6e2fec762847517520a5c143822713621554604412d80ca003403f808705a6021416781f10562012419984b1044604b47408389074e130c1b642d39c2e2d32096c2271c2e2fec604855502590b3e70b8bd483e3385c1108bc4825b0ccc2ef85d70c6e16ac5d4400d80ca00341ba8e3b025a07c416782d307af0ef41188e74859f019471d8ba5059e089c79142cf9c760dd473a83bd05a507c60968065001a0f1c1dc81f1046212c41c4822707b63cb20f8c06509620e241ed8c08825b019400684b1096e12d4209838d05e20b941c4838f1c760b3c0b28053008201f434186870eca1d5c33e86f30dc61a645a78bed004a04b45cd822317a20f4c5a0820100c504b60068065071a0bc471d84b107120e3c17284b508260b3c0298165008201f434187650de61a1c3ab86e3169e2fb401286850ece19a433e84b702f2003c09683d31da9003616782b100ca00340f883d717e63aa43ee823118060ef42c347dd96e20b2c2f185d70c6e2e9c14b8553850e26ca1ebc065059e00340f882b1076e0de425884b5094618dc169842302ea385c3ee8475021a3012169ce1717e907c61df83b90b0d0036167816500ca014c020807d0d0e1d5c34c800d03e23c5c5f98ea916e212d40488413084603a40868bfc83e300340298165008201f434387570d32019425a841305a6))) (q (ReplayFast.packedGroup 6 0xf1c03e86870eae1b8c1c682e5066a104c20e84b5171d04160008041035e2e0474b8b91010a0f1c03e86830d0e1d943ab86770dc60e3400c82e505e22e140128f2080cb0024032802280f3050400c838c80cb00041c680191cda0902011c0010ba601e40898229098606bc1db8079022608a42618637028202540048427035e0434020806516e22d745e18023020a0154096807d07ae39dc5fd8e1717fd04b6020871080cb01e40898229098618dc0a080950012109c0d7804100ae01940ff807c80cb00042e98229066e010434187650cee04b42aa806516b104b634187650cee01040328b5e8227043403c800900021934324864b0c6e0a240d78e8702820254096816900062da45bc8b6f16e212d42588e171d22108c0b885b316e60ec459e8b750b320e5408987e8825b0024086812d1e4e3a92096c07900120434144812d03e207fe1e083c31cfd07c677281fd00ae18dc0a0809501163a1c0a18427035e010403e86830d0e1d943ab867d0d3207c40e48edb00be2d0c108820683e301045b48b5b05a62e7a096c637028202540458e87028606bc0ff828503e1043603c80090002174c0868229098606bc21383b7098604b40d7833305db175c2f08586825b130c31b8141012a022c0d783331d6e00042e9804105da015c03e86870eae1a6419b812d0aaa301c7848b5e825b01045ac812d17910cde1c08b7885db01045e18b7116ba2ffc02a8105083a0e0a167cbd3177615545ee410d8666002414481af08ea002414485d7035e0ccc2f0858700f2002414481af084e18dc0a0808b012a0ccc75b8041059e01f434387570d320fac03c8009051206bc31b81410116109c1998eb703920432167c5e10bae0ccc21985df0a4a015c6018b7117fe3b2c20e877e821b2f4c77a8b690d9e015c7664079846200240008637051206bc743814102860254116810d00f205a4001847516d22d4c5b384b50846008c7488b75167a044c1008b22821b04342588009051205cc743410d80120b3c14481af0c6e050400c810d173e2e94176851703c62ed2086c009059e0a240d784270c6e0504045801903920432176c58d0bae192432585e1068a10b41a9834d0b6d04360048bd317a23bd45b4810d00ae3b34176841306890b3e1188333059e06bc23a8009084e08b419b8f2888eb00042eb85e10b0e000a213ce911e710cde17583bf00ae18dc0a08095011606bc020807d0d0a1a1c3b387570cd21a6479b833707d72d945ab8b4b1e110cde31b8141012a022c0208179001e008c0e48b5a859f08c40048289800209065c081c916f901960118f0c801300042e98637044e00245c182ad028200640328555016f0e345f0406580ca002611180010c6e002405b8e3b026b0e345c38019028102de00482270002174c02085e30bae18dc09a81af1d0e050414b8143011602541108241096a104c14282890aaa2e9c5f98b7116ba05e42118287004604145fe80eb0d2a1a6c3b287410d1e1ab405b81b507fa141c5f7834918010a260d78bc316ce05a40ff4285896a2de45af8bb917f205a401181050846109c60786950eca1a3c05b83fd03a239ac5f84241844218dc0a08095011606bc00085d30082000c0f881ff1dae2e9c5b88b5d02f20a1c08289b301ce07ac34d88d70e82090435689f10b0606d20ffc6370282025404581af0002174c0208057078615545ce8b5916ce041414380e70d361d04344807d00fe3a445a241f18002000c31b8141012a022c0d780411796304c21380551cee1a6c3a08689059e01f2004c2270002010400484b5082607c41ba8389071a0e3c00c82e505e239b45c28b9116fa3b1c01283c706761b7c37086e70eca1d9c38d86d70cd21abc187830d044200042e98561099a2c64020862f1d2e2dfc0bc8ed3001e07440e18289050a0fac76141f1801212d42588333044e175c2f08135035e07fa004c5d7044e177c19985250002010400181f106ea0e3400c82e51cda2e4476383c7066e1e0437187570d0e01f403f80091d022cfa0f8c5d7044e177c19985250002174c2f185e11d6e16240d78297086608840f880550b5615547658bff08ea2dc22d5c6370282022c0d7800100062de46038bb9050e3b34167c07f059d162611084c380023c1a23ac41d157107c62eb85df0666149415781f0826b00042e98b9116fa04d476c442780822de45af82d317710ede0b48b7916e20e062aa8b6685a70a1c5ca42cf9d222d42157cbcb0a162e720f8cb9d16ce0a1c4f541359d1a070c5bd412d883a3c22004c00100fe021c5a68e911715000e0b4816d16ee06bc5c7400180020214004812d0005012e5d182ad0bbe175c2928bdf0a162b4a000c12d0002002409a874b045e012c0e48ece826b08cc004410d97a60f045ec404b9d4e2f72000c1df000100360b281f108a500260968edc800304b40008003845e16aa000c001025a2f54006805300822f340b2813517ba01f434287670d421acc376800317a23a9400482291e362eea004cbdd001a19243258009069e16ba004cadb0bbe175c56f8583069e147456a4003825a2f340b28135001a130c1148b9b17750006096800d0bc6175c31b800107720ef41db82cf1cea0f5c1198ea5001238ec7548be1174e000c157400987720b4a001c29716e20ac414389ac8003077c086812d0002000c117874b1e4a) (q (ReplayFast.packedGroup 6 0x39ec30f46d184aa0ada367c0d304f11b2e3ae873c8d8f198c32b46bd87d211f235dc01103491ae601c806e82cb05940b186b882cb0594661816b1a4905960b4816502da332235cc16702ca33d235ac16d02d6338a359cd8b02d233b2357c5fb0bee06aa356c02d00dd1aae2be83b28d530a0407346a5834e06a412b82748d47094c13946a185c2195a34dc0311d1d1a66008804e8d2b09d40d542dd85ba195a349c44d07de061a33fc2e70669191e049810080bf017c05a86470cfd1a4624d83ea8b5316a42d386568d1f38bc0d4400f9c7e0692004c009001d16ae00b8011013a09d40d242f58b56114a179c2f505e617aa346c6591c390a5616f8656851b130c2e984ba80a30a342ee8294803f014400f468b846e2d1a344c0471da5150e33085428d0f18dc71e42ef80a20bba342c5f51c3d156e318855a8ab318c42ac45578c62155a23cc63308f113a62f784e889d717bc27541ef80aa07ba02fc05100bd0dfe02b837e866b011c19a4339808e0ce2074c04301d103ae02180ea81db010c07640e78086039a1bec05706f90186028806084df17cc13744058be21012201c5f1080510062f8840088fb18cc23e447b8c6611ea341c6331c010ace31a82b287ff17c41ff44e58bde1392273c5ef09cd04b62fa812c8cfb1d7c3a946778ebe1cd2336c75f0e1519a63af8728896b1db425a46678eda1ae2332c76d0d49191e3ab8690884f1d94213462f8eca1baa316c6d50d9518ae36a86c68c4f1b5435e46258daa1aaa2e9c7230e41173e39187168b571c8c38645898e461c0a2c3c7230de1154e39186a88a2f1d3439f45018e9a1cda27fc74d0e5510c63bb843089fb1ddc39c44fb8eee1cc227cc7410e31131e3b386d8898b1dd432344c38ee6191a25ac76b0c8d12ae3b48646894f1dc432344758ede191a229c7550b9d10c63a785ce801f19b400744278cca003a166c2b102ca0b32211c633104510463058e66881f17d4714440d8bea18b2205c5f709f509de2fd8276857318dc15c44098bea18921f5c5f908150f7e2fb84f887af17dc28043b78bee13f21d8c5f709fd0e062fc841086f717e420643798bf210221aac5f9081d09d62fd827484f317ec13c434d8bea189a19dc5f50c550aee31b82ba856f18dc15b433786ea0412176c0011da10b4e2fd8e34859f000459d42af80022cda156c00116690a260008b32850f0004598428580022cba120c001165908d60008b28840f000459341ff80022c920f8c001164107b60008b1e836b000459541af80022ce209fc02d1d1d04d608c8e8482671d3435d41318afa0862096c4550c1a189203dc11d00f5048e38d86d0821b071c08641138ca60b8a086c1cd1891041616d8002816f02dc09140ef80022c841418b24816f2b6c70d812f11690246018804e80cb00bc03240038c920b8c1118221000606bc2f185d7052e18dc0a080111d0e04ac09f8ea100022cc45938555044e2cea03ec0950039000e76e82230005018e07880a280b705ec0d4404b868210ba011c68900f9000e76e82210005007e75f80628007177c2eb86370006089c086816502c6114c5f08ba3177a0ab45b68ea90aaa14945ef804b0a1604c450a40039d2e178c2eb8003052e089c08680b70046007c5f08ba3055a2db42aa8283012205e4022800116560ccc4ec8f13096a104c077869b0e821ab40da850706ae2fa200fc5e30bae0a5c31b82b1003e2e9c2a98b70803f178c2eb8297003e09fc082401f856218dc3be89ad13620de423b83370aaa0dec0488bb9182605e425a8413046a03bc34d86990e821d5c33686b50d46003c0f68133003e016c0fe814300da2d42011c0b7044e178c2eb8003052e177c292802317c22e8c5ef82ad16da142c2aa89e68047175c11385df0a4a02dc08685e300060a5c31b82b100462e9c5b88c031d960a1c4d74023816e089c086800305da008a082c28116c902de113810d0bc6175c001829700022c9c5de8bc3173a2d9c5e58287078602dc1998105096a104c11a835109620004593864d0c962f140418b4502260d2c1d54113805a01bc0b88b8c820b3c444ee40b78bbe175c5e08525055e27aa001c003044e0434082811d0bc6175c05b4023856218dc7818023182504367828122820b00042ef85d70c6e2c945958b3116760ac42aa8a0517263aa429283df165d02de147807b81f20044747402388ee3c62001ce9700022c9c5e18b9d008a089c5e583c3023a008c03e800300022c9c5bf864d0c922f2403d8e8f1d720d441aa84c71c4d008e5e18bcb07862e7402286870d121d5c3a086e30e3202dc0118bc8816f0004593811d17862f2c1e18b7f08ee01ec25384ab101e10fc1aa8bc68007385c0018bc480f7177c2eb8bc10a4a0abc77d40658236013a011cea9096a2f0420982eb055e0cea001c083168a00b40274001800608bc31b800100f2008a004c7410d25000600085d30012000c1158233059e1d2c79b85551e4d008e144800985b6000e000863700062e0c0a08019016e000400185d300122e8c1148bbd0aaa08c415640098012199c001c009000201040118e3b00ca08a4118810500ee01ec00184b509620e341c4847508260b941c781af17022e1c5c884c5066a2e2c36f84310225041671d80010c6e04d431b810500f20432089c59907a90436000804117022d8474b8b91010a) (ReplayFast.packedGroup 6 0x9245a04bed8cc20b8a5f5c58315212fa630f860112fd2f9e1968be583420ec25f1c8b701622a625f0c5ed0be225ca5efc4d50a82102a5edc24517692f1619083b090cf0afc16388668e1b18c4386494d857e0b1c436485590aa0b0c4a64b938abe2c025c8c75b0c3d1dd615f87749713091417147ed887a1fb25c3c6310ac21334386414d8be20b1c058814c96ff2c442b38afc9297180c4a1485392960b0c4294b7d8c622692201c4910805059e1e281669653159c5944b738ac22f120a4c2c302912da62448b72964b120c59246b58bf22da2359c6b50d651a2e2c0868a8e1712543854b57893e2e4a4f3c56113cd281e2af8b568ee314a4503468589121dc232dc65b0d09015e0298057171238ec5c3805516fe08a45be822d1722177c2eb8bda835b00dc0d64bdd8bd20af25edc50b0a4a1e025ecc3cf0975082e0ca820a97af096c1474bd5815e1c12594c19316512f4e226837897a30de42ed8408979f115c2154bcd8a5a06442b787729797005c00881aa979305ec0de44e58ace13925e3c5e905252d560188b54940722441618a02978b0c1c4f34a5194a22f142b48567149d2f165288afb0ada2962528c55f0ac615845284bc391fa15ac5494bc1858e0b2446547ef892a0faa3f1c6050c022c3a3c7c78f0906123c3f1478f8fde121c3c74115822a30625dfc02f0126046c06c4bbd82fa06a20a4c48702912eee26e801c97731f5c3e1829d10552ed633085b2975b306c0858c9a8ce310ec21f84411501059e0298047082a059c338867e975315b4272415382a601ba5d3c16b083a03a25d2c3df0bca0d525d1c4d507bd0cde19b8286973f120c59140058dca3acc71b8eb5000a03a25cec4cd0ac2139a5cdc4d508152e562f285d9085d2e065c08c408a4719845b7451f8a46176428f472187de126c3904b938afa01ac1da437d85d60df25c6c575070d19e62b983de804b009477c830f098e19e25bdcb7b09792e2e3068b4a837f06fc0e18c4a96eb12245ba4b85970a35ec6b585051af92e165c28dd70a0e37625c2c5090a1637d25c1c60f16952e060df8c4e8e7315ec0cf873904e52dee33e871e96f315ec1eb4b7789aa14825bac3e716e6392c7234b73815e1dc206ec0dd01ae12741bc4b7185e20e1a354c169011a041c354484f85fa17aa2dac11901f516c62d886510b691eee28b87148f231eec4278791015e2212427c0ab01621fca3ddc7bb109e02b44b5478b8f3a01743c5440380ba0b242014b6f8c6e195a5b6c5ff0c3d2da61f78b678c2a17aa5b2c34506e12d8622f818696bf13342724b5d84661d2a5a1c4d516852d6e30a842896b30964061827696af160c267855696a715f4035821a8d4f0c5c193801c8807053c3538402807300e403a4b51814a09e25a7c6690e912d363058b4b8cba0d325a4c65d08c639425a3c5551ab92d1624880ad0e092d0e2a083de9683181c2678e0a967f2cfc63f839118f52cfe1ca839719f92cf667a82831abd2cee1b18378967332041418c8a966f0f3c1464823904612f259ac4550e692cce2c483fe88a716242294b3186ee37da597c46107d52cb62f382728c4b1844025414d898a18940a64b2b899a139a594c53709cd2c9e1bb8478964b1114591c3e908011c161f3843b080119ee315870489fb129c339859e85df13f42ac402180423be433d82ee8ceb19d42004b218ce6129a371c6e308e92c7e39b83fe963b17b430f875b0e4e12d42e184e688b3183422c8e528c9f00e403841898c9e192413085eb03120af258dcdf7087a129458cc46915a71c7425e4a1b833a032413c4a1580321f746fd80d89413282462781cd1ab528260f081c703be3102503c5670ee5281619e801c93cf133427549b18b4219cc3b049af88ee0df24d6c03b01b90dfe2aa837e9047174c261438380860e0a3f4c03f00391f7626d877f8c2617aa3bec3b10af215ec03a476b85aa096c15b466b8cd6177413a876b0efa0b1c0b788728efb19ac2ee827512a11dde235840c8edf254416288e48cd705bc3b7866b0eeb0b1c439466b8ede19ac4a8476f8cd61dae15f82c302de2162322c645086e396a335c76f05920b0c472876b019a1774139876f058619ac4fe818d014a1914321819f024a103429387770ee2284c3ba87008eef1834501477589fe1dce26584e68ee30f9c21b84008cd71dbc161866a8edf17743b4876b024a103429388730bba03343b4888d0bba09cc3b4860f0c1a17f444882c1031a0f9c41f8863033e093445586430c7e18f43b6c4cb1d851dae30585dd0ed60b0c3b6876911611db615f899e8ed7182c50d4769818a09d23b3c5390c3d1d9606682748ebf12541bc47578cb20d32070c0950271036e070801101b51d5619083de8ea7199438e474f86f21d362f283de8e87197432b47418cb2195a39fc5730b6d1cf625386730b49199e33387468e73179c1d847378b12130a39ac60d1ca11cc624084bc8e571bf439384e50b920ffa394c54b07bd1c8e12a82748e430ca41aa443381ea1854219471b8c2a0a4238cc3230e2f0fbc1bd471186460e02386c4a70a2e156a385c45b06f11c0e19483b08df3185407a82908de7198c378c5fb0cad1bb62a984c28dd71c7425d46e786463902371c6ff08011b8606883548dbf136426b801c89fb13f425545d18ba2195a35ec4830d791b6606982768dab)))) (q (q (ReplayFast.packedGroup 6 0x3bfc25384c50956145c315870f1c1e37dc7794e0f9d9a0dd47818a07071218dc2bc83291e0a0ec40c68e0f049209bc14e80a50e422b12707c5f713ae27ac1f786110dc2383a781c9f1162e2b0c1518e3110513bfe2408ef395c23b8614e89dc9c03127431b8ee10e8615e41c5801b002a117c7004ee180fa2bcc746c29d13c1383e71781a49abf0aa43e7407d87120ca42bc849d1cf61dac09b81f9071a005417d82fd00fa383c7704c7b84b63bca362c4631e0516b616a857f8ed618542d644339d9a15fc2198d5f152e2bb42448eff123617cc1ba88b51c9202c42558adb0d8a1c3c63d4e498c662b6a6afcf0b06ea3b342bf843312362bb454b84890be62bfc56d863308ea12ac724870f0d7a04ac73d8e8d015e357a783c547169935ee235840e97ff151c20748978dfe1d22219cecd1e1215fc2cd8aed1dfe10cc54b8b1515b6225c2f983750c660fa423a8f070dfe35ec22c843517fd10ce71d8eff06ea10cc17d838c9e130a9c1c48a738bee18dc2bc849f14e6195a627cb110ad624a22cdc59b162529ce32e8b14886729642f9829d05522b6c4f6882508663c1a52cc489090229ca520c5e90d0d27660ca84ec924f184c74b48ed88be2c52405c8ed14b215c4493459b8ad624aa2bfcecd0c6e0dd471d82a70b36202c1c582fb0afe2bb45208b15189e3c2456d891b13b13c2616382c50e86127441c49d98be63c1a405cecd054e166c576880b16c22c52405cecd12360dd42ed8f0915b23a9c5a489d90536202a784c3ef0be612047858f069c371c4c3368e468b37166c1948b708b3738ec1ba8aed0b360e2c17d8a4115b617cc70d88ed1e123c2e162892a91db15a42b588ec9e1318cc7854e1b8be629644938b11058a15c46278f068b372bb456d859b0936386c1bc8f091e1e15ac1628f0c9e1f117c4944f0d8c6638ec2f983751e1712ac3878df7162a313c55f4f0988be2c4257dc66d0e25166e24d85790bf2120444b8ad91c26166c1bc8f050c460f7a2cdc5e50b35246e57d856b0ace246a783c6330986173c6fb8abe95f72bec2b789269e0b0bf41c64a41891612045204897891a120444b4f03818e0e02780c92b0ade2bfa77fc2c7058a20e276bc2c5032a3b5a627c44f189d3bf611185ae9df73bec242848114953bee565848b1485172e72485cb04dd3be616289309deb0b1441e4ef38b5a0ada778c24913e53b9e30984dd0bd5226644c8acb090e229244cc481091a2262772c959090a2602771c9870902264a770c49b0dc2007417883b51dbb055c1aa484b90962134243898090971204246884a9db73b6c240848b14893b6e526848515991b562f686d49daf11d4275ce490cd209bc76b84ea8a7b15cc26a853d07bd3b662ff8a569daf0c0405283549dab3b5443d848b11493b56249848d14953b4e7698a4d0926229a769c48b091a21f2768ced112b2124c4264ed1891612344224ecf8be62a2475589028eaf153c3ab4ecd8cc20b5c12182e29387270c24089c491ef23dc24088f897b715dc5ed4881910212042438882910329bc246888096bf2d7c599cb330e593b2e1f48aa187ce2a82449c49111252fbe4df8bef14ad3b2614e89e49127120c24488929c2718dc7094ec7853a235a755c2c51d553b1609586869d7f09a47054eb9890612244c04a3f8906123c2448a3e9d6f120c2448acc9c9f393c4d246c595b62bfc4958e8d0c661b12756c8d7121203943d84c7b98f639ea755c1951c513aa605687c2840b18c41024e6b9cd61cb2753c25b0ed60b543078229051d081624782049d4b12244304ea38886262a750c5e70d0d3a763098292963f17c458f4e978ed60b542d646c58ade1b122e6c5cd04dd2e1e3088341085116b61148bd68b0f15142d6439d8cd2139c2938b4a840b0c1c2b185f1098611d45c385870cd20e741028b72909f0bec4274c8f8366323a74ac43908862a92475c56111d53a462b28563117d3a3649589ed032a39fe124826e9cf7096c16a82b8949f293c2b7856d11d9293e48d8571149d23ae2b2856311d521de2a5840a90eb21dc73d88750916220a73dc48d092628aa43bc48f0912124443b4e77806e01ba73ac88b092628ca736c52b16d939ae2c484049ccf135429e840a9ca71a9c1ef4e4f854e2c52725c6590a9e3872386c5630e19390e39b84049c7b184428d4e3587d20f9c54f488f8872223a719c439154d38a631884cd0ac2387e71984e6873f126c1cf83791c370fc41c64e0f86ca0f7a700cdfb06f20fac1788df5818200726ebca070d96303a6c5c7c30546250a25ec4bd1c86187a03ec37907d60bc403e46e189360cac3704d7b8c1a38ec21483f50719357e0b788248dd711a43754d25935a058267ac2ab0f8533265b6899e998700540d54cb787ce19f264dc80d0536276a645c119085532061fa801c98ff03d45e74c7b82561af24a6c2c312a1214e4a68852989f18342144c498382143a60dc5890e593066309828e98270fdc00e4c0f8a5e2db2604c5e50bb210a2603c321168530161488c03813604ea2e6c5cd0801300629a85a097ff2fdc2004bfd858e22ea5d1c53f17452fee16388b08e1b133c3864bf98a7e2d325bac4a516e9166e2a683de8b27166c2c98cb697ef02c4057879897eb0fdc2f54bf387d21af472783fe97e3022479747418bea1d025c4c66117111d0e2fa874297df) (q (ReplayFast.packedGroup 6 0xfa40a185f70ae6152c291870d12660ddc3bc877b128611c4301812b14de1d34389830106120c0c37f84c900130a8c2008251049e002405a4933854224ca5f9c00f12e91ca62b98728978702bc59244718a9615cc343847104c2098c3534a3f8c2228fa264c47107be04ac2648e4d1c051c360aa8e7a884f019c1538ae11df2003c4a58b37084e332458a843507d217cc64d84c30b9e2bcc21b8a2902561c345308e111de2128c5628bf313e51c3659b8c9b0986173c514812b04b60af40f48a6107d20ddc708870d09462f0c5624cc9884e003c4a585f3166e326c261858907d2100405785cf162a2bcc514812b0d0e091c12d8a6106ee38446fb84a3158a27cc415845717e72d045e1cbc3161d109e0078a9c861f109c36b830e97bb13541db4bd1868238f25e1cea10a820d043088521085208a45ee4b318ae6399a565c57307ad28fe1a08520929728fc4a548c99d2238b44644a6f8d7a258c1bb89a48d070fa43414a298d7a29841bb8b1493070fa4701494b9296122c2408a28929728ac2428a6e8eff17dc26a877e91ff18c472447b99786157c2b288fe80cf1ee424f8579002a019c19683b28f7324f43dc83211295260654184490ff5252e2bc83b11dde069413082b6927f252c30f493d89b2135c6fa47b985be10ca3dac48909062b2a3cec5ff133d1d362418bf28e3f2f4415b46eb890229d225dc29d0f3911f630185ff13d5113e16a83f381f60142007c323001d0346252890f09760ddc38f866d01a10f9621184a50dd503464bd87bd127a03441cfc3ed1c8d062626785830ab103464c184a512f5003e007825500fb034c13a400f80fa1274007843506f217942a6839f0ca20f7a007c07d093a003c293845f073e0de4328874c801f003c24e807d1c26264c060844f08be15346f740c1930e12944bf407d893a07e400780c100fa034406980c7135606244d4853b07c906260c487b9088225da1f2c9ab13262fa43ad8469134a261c4b18b3112fd0626224843d0f69055e150893e81a312741aa85e90d0e04ac13a800f018212741c0835507ca01f406889ab086a2fa429d82ab1bf103463ad846901a226044ac8e03131903463ad8469134a261c2118e0312a901f624e857907e601f41ef85e709ae11f203ec433093a0fcc66483791c02034c068857906ca0eac1da807d1e0a055c30b870303120692664c579093a17a41f8847d8d0e055c1d943f38af2003c24e838106aa10d41f285e50bd20fc41f98e010e060f7c343852706ca04ac1d583751c2a26ac7718cc90eb6261c234847c818312742b9854b07be179426c84d706aa0304068801c9c5b15c44ae4957891612044ab4df597a200746afc1370d0d2f4e4888423120d2f46130826300392cde319863115b10ece1c683b2948312ac3878e02925f122c59b4721853a357a227c4af093a113c709400f8646003a227c32f063a12bc1f7849d1c5a113c1f580c1003a17dc31b826109b217aa007c00f095e16a61f7849d17a5166e2318e1c873f117c2a68bd0801f0e7c007846f08e60ca42d4447388e6158c2b288f288e724ac2b88a5c88df166c2b2855f125d003e2378323054e003c76d847315c21b144078ea705362772362c49d0d8911ce2f9849d08e610d41bc838107de031c068872114820b14484843f0f61290621a837907de17941f2863309561c3c5fc8a41158a380c6fd812b1c7e15341db4bf9894a10fc70887ea8e432afc21f882488e712742398721058a24ac498892f11e6384c1e78377121e2422390c4730c6617cc24e84a70986145c2e98721177229041bb8df51c262b0c5038bf9157137d658b8ac5140e38c4587882b124e0a6c4f94bb98c6612944114a4194c2384c51e4721962a2c4c52e8e13079e2afc25284ba88e718cc2f9849d0c6e15cc6f0847314c22c5425583770e1e37dc56281f987de2f4a007c2a7073e099424e86370af20ecc00781f908e70b143a1893083f312043198579093a0ecc03385f30c6e1314261862b0ba629042528743158a11cc0fc87210e0627cc052818d1cfd003e03384330af212740078ae095af0aa43d8490f894a1bac6fb48ef85522ee2405c80b0ac615942af88ee921b243456b8565121d24362af856b1219313e62785650abe24b264dcc9b0ac615944784c9b925215c452d480d9c62326a311c29b1019003e23986230e06055c0074a41893a15e472283b3079612ec21a837914820e025ebc49d018e11841c04ba39cf61dac095822908462f5c30a8613156516a62b9849d0bee18dc72283b30b520f7c2f285e71dba1a1a237c32315da24642b282c50c622b341cf85f3093a18dc1538af31bc22bc42378edb149a129c1bb8517140e2ba429f860b174619441a6446f8c6e12746f08af115da24642b286310af210cc72283b31746188c1e5858d15d2055c2c1846e9bc315cc3a04d2985aa2f5a239c49d0bca136426b8df506a911be23784a70ce6167c29384719d420f7a0fcc49d1cf61dac0ab835503f237ea237c46f1bc211c4694446f88de11cc696462387020d54311874c9c270fbc22783789c1f0c8c29e439f896209941cf4e018af2301a219c5f70af2384a1cfc39f086624c403e8ec6886710cc1cfc389093a17dc31b857906523c1432b83df0c460e7c1bc8381076a29060ab8a40886710cc700807d0aca0b1431885f306ea) (ReplayFast.packedGroup 6 0x28f2102c4a508ee24241028a3c84d7114c47f85ef123609ac1cfcadb157e2a5c252855a84d717bc22984b50e1211d4266826b05ea05bc1cf455b886e208a28bca6d139a11be1f68462873f1bfc1cf83e9178620243eb84638492182433e439f94da27341cf87fa88a712242408a7684d713342f784750dfe09ac17a84a51212271c75542f59546277453b82490c1232da135c26b094a20245e18a6c84d72a8c53b8b69101d080e2a78776826f17bc0688ea712662df44bf89a50ac2261c77183ed096a1c240b7846e81a3395400780d1126603fe49082c51331034675389c3126603fc31f863d136213340688137058a242447988d707da0ddc12486091c9a37da09bc4cd0c8625fc466896306ee37dc38987150cd2145c2ad820313ce2dcc18086c512e90346514863f0c7a0344162890911ae1ec41f682490c120bd472340d192fe258c1f6837701a211ba07fc9331362127c4e18933095e003c514813701fe099e5a485db08c503fe09b8ea701fe28e413382c511ae0a6c3d8426792fe1f0c21f845f1a2504de26681370a463a9c0d3826712fe25d421b846b1a85099e31f863d058a09ac13389091206235c34283ed0c12114a09bc49f1d4e28e407f8137199a148e0c881ad8326233209bcea7147204dc3438e3f04c606b46924137825604dc4d68c9d04d625fc4a187c307da148a51ccead058a25fc4a180e50f8528a625280c1058a24224e1c93313851d0624f8740938f149c3bb49c392260b144c3493384aa24cc0a8827493633c2c4d249a1890210fc58c8df6923b0634139491b9236157c2b28561123925ee56f8423158525be706842292cf09d4052870492bb12244e1493d891223da231c0c708c60faa3a0c5750e8123ae244848114e1204e244848112cd1ef626786070b06143e0d9850e8f770c7c5eb442195f61082383c7bb0aad1af64758a4e8a47386c21144738bde38a2238c4b1085911be4bf87c31286030472343e58af22f12128c3f51c29034657d8df680cf0dd4737400f801e034430c806704aa2f62007c0d10c32019c6fc83e501a218640338255001e1da42198579180e09444868a7712262b7c56a84430a5e160c11c89b1181d094612a87690af2301c237825112062a6c3fd8a910a7608e42248c0f0b0626c2128c46f090209543b48579180e0c841f4844304a20aac3d8881f0a5e160c11c89b90e921682128c3e909020954386893d04a20ec43898687033604ac6fa84230d7a2b0c1ba83f5067a0bfa1f2c0d10c32019c1f282550ed210ce155882487cb034430c806704aa17dc1f285730d0e271c29143e581a21864033825517e6003c4a580d10c32019c12a8a5704aa1da41f2843305561faa219c44304aa18dc1bb83cf1bae243c66482ab0bee202451c881e87cb0aac4144251888626e20acc2550ed10346239815901a22634575812d9cb2204c753829f13bd03460ac8a7302b22c5456d854d08e6034423889a481a315340078a5908e609444ae896f13420f3c32e8ea70eee04b43de897b088a0342128c54d001e296412a8e59152e29745898825079e111432e812d157e1a1c09583e482b305645708473130e39644078ea7053e27720acc15915e611cc4c98e59102e3a9c14f89e082b3003c0ac84330cba019c54e82550ed210cc32e8661189e15e4603893110562c3c58b82390a62160c2d087470dfa13220acc00f02b22a740ac806704aa1da43868c9b14c224c4415893d088a1c1c1288df9162d0946339837709020f3c11c890f158a094429385a48e0f1c547628a2884a3145c3398a070b46094458744c989922c920acc473001e153432e8ea70eee04b40ac80c112ea0fa44b1897f12861f0c1bb870682b31974240863704aa0d3413a840d0c161a1c0528435025605646f089830e261c5437f851716462f426fcc54b08e1332612a870d127911c612a870d127a15cc2388729081604dc74c4bf385561da44074bef847216825ecc2ab0ed2205a5bac3f50bd5295e15587690ff528e630885d50bd5271e0ac827493731bfc26484009267095434347f58e1e11ea386c0cf034609da264c0a504e911ce23982c5001e0994033865d0e1a24cc09687770992240a383ce1b1bed13265c189131212235c5ba87b088e7003c13280670cba10cc4a5870d126626e423989c7099223fc2f984750dfe12d438e84ab0e0e19742198b8315b61fd420649c7825617cc47f84ab0e1e19740968adb08462afa4dcc8ff1372003c13280670cba10cc4a5870d170624cc2f9856309561c3c09689c706ee37dc14c89d6938f0a644ee49b9801e0994033865d0866252c386865d0866297432e8433169a23fc5c1847313720b1447949b9946a29142f983e917dd200e2c18a568feb10d4096846b13721fd41f48401015e200c41084a517b11fd64e38a670fea28be1f684a51c8d26e651789b914722dd43f34983884628f44c18a6c97a328d453b8a9115360ddc5034a6f864e0eda499c0671d4e0a644f047458a1e13ec3a2474d891e2922386c54d00cd132632c85490d0e17741a644278b062ba2184c32107550c0e0b78d8a80cf109c033898684a30d042c08e3c80cf109c03389aa816b13545e8406780ce109c0078be113262df44a589a517e6110c05a896306ee26a41e7890f12fe375c4cf824f8682184426a85410a4208c471e40b58886))) (q (q (ReplayFast.packedGroup 6 0x135c26c82770ef702fc00e477984ae096400e4759863a1d623bbc25d04be00723b4cd53083a33423acc0d316b209dc12b801c8e8318541fb825f0bd51c8607a8050818b031413c4715901e12944044709941207940f081cf18651b1e30786c68dc3025c04c85ea8d8f097c147463f893e1aaa311c5ff1571126624c86c68c370b144ec45ad88821fda2cdca99104e10ec560457f8afe10e422387a48aff23d422087a28ab72404483843b0f5d03e607c842e8a2f1804561444f8bba3942213c6130a390c0e0ca8930825b1fd425540ff9d061dc2068c3e907da29aa03ec49d07d5003e408844115490026004812d001e002457f8009001e01f4068825b04aa109a03ec07d05aa15fc03e876b045203fc6af8d290bb61274181844e80fb01f400780d10012109a03ec07d01fd098e21e826281ff002400788eb01fe16b428b40ff81a217b4004800f0a2e156c73d812b0c6224845588ad101fe15944b745178012003c0688427001e0024068876908df2794151881a884f3b244cc426388921ffa130c43d14c90346007800901a22c12004c263001203441308af280130984004825b1d19098e130800904aa264a130c263054e09840688b148607031c59742638012098412a89a484c3002412d82470bd2098423783030a2e098c71884268a2f0c0c130800904b6091c76384cd0ac218c42f782c5053a2574755861b1dc2382c1f489cc89d70a844a1446f84c2002412d8255048e17a4181846f0c7a098e24e84cd0ac218c413184811dc111be181800904c2096c1238ec7099a158431885ef058a3b842408eab08ea186c70583e90a2d0c0e004825504b60c0c130429b887a2422131c5ef1dad0986131826108de002412d82470bd20344498849d099a158431885ef032a0b14275847509022032131c00904aa03444d54261899a18c4004825b048e17bc068826111aa241c4888609094a0fb43a887091c8e05bc3d7426181a217bc004824704aa096c31884cd08de17a414d849d0ac2098c1308195058a13ac23a849d09023bec4ed86e1003a0c641aa80c70c450a6e4a0897d0c12261425283ed0ea21c24723816f0f81002638a85ad0c7e1c54718859b00121c8414d47158b360a6c00487150ed608a46af816f089d1c560b787208b3700242cd46c58c621214520467d89b62eea31fc46f054e0a6a305c6fb080114ae21c8aac89933b9c00e44bb85420aac3e744638882205a14dc29b0012264c3b488170ab60a8c4f0429b801203444c8807d08dd002600482a70535109e15484ba801305bc6af84630012362c14d4421887a110c47a430b8f761eda14dc00901a211bc18585ad1c6227cc415829b13550c2e18580d108ee00242108e7b0256120431985ef158a26ac213893088430c2c06880090d0e26ac0958ac5090211dc1f684208617034457042f58f763bea004c07d0011099e2b0839e84931514133400988de17b4007852b0912110c30584c911fe002416a824915b626c425a84ab0eb61c3c7368ba28493002473d812b0ed608a416a84430912092448983e90b5a0144694890901c617f417a4305854e2332124c0091cf604ac3b5822905aa110c24485ed0a723aac4c383e90b5a014469480c112fe038c2fe8248801318fc47f8443091217b40a184cd0c7a14e475589870ef21dec4a1893f07d2180c3ad875916be10c437e83050616002231fc9ed053a269231ecec711991326007860b0a561324237460b8ac23c02264c55b0ed213244f682a3104913262ad8769088614e430582d3031a2cac1cf872d0c06162426487d68c17203c15189dc8a5711bc0078a9708a6182c4ba8ecf053a14ac4e689271521182e2088a970ed2156c3fd89cd0892180c29c891d073d11be068800f160a034457980d1126211bc49980d108ee12242f78b3713562b8416284750dfe2f0c0b7882a8beb1854732459b81a22bca2adc2550ed2357c231447b860e39ac5b944778ade1584494446f81a22a72231c76b05aa08a463d8615089d108659b85ef084213344948ad9084f0b144b74421884e0b145e9842111a9109e23a84c308c6173c21189da8843118c38944118ade158447e439f8c3e3824595439d888e10e43fe42f5894a09220d6c19503590926210847a825b003c57240d181a2003c57280d1049204b44c68ea70532277a096c24901a204b2133c3410a3d092672a84cd0ac218c40688ea7126617bc566891913c2264c12482c508ea09ac133829b102d09ae75b8a8284932784556846f132508163348770826f109c57840d19caa0344753800f026e24cc47f8ab115a22bfc490899913ca0fb425284810aca17cc12484b516821c2457c8e470c16206c2ad8b49151104de09b85ef01a23a9c32e85f5001e18dc47f8205093a2dbc2ae8267073a1d0476d84b508ea1c2417a839f04ce17d432e849d16de15742f784cd04d60fb45fc8bb885eb2b6c26682f4873b0e7424089dd0536203a1cec8ff0bde12d41ce870915b60e7e55f89ed145e2092133c49d04cd0e7626685ef0cba12d425384750e1213fc17a826b07da12941ce846311ae1f5c75585270b350e7672388d713e206543b8841113d509ae484826b13ad0bd648989dd04d70654124839d0bb613aa102c8ff0bde3a9c31b845304d61d0435e839f0bde114c23a84ab0e1e133417a851713060fa4102855b1c22) (ReplayFast.packedGroup 6 0x1ca2632c57b0761318e33086f0914b1a9c5a147b587ce0c1c24783fe8dd7067406a8276822f2294248848d150104563da86eb1501043e2f385d9051d041e083810f022e045262ec3a716e10dfe174837e982f047c07d43d5982e0f5463140338066013a60bc1df18b90f5669e83d5182d00160028334982f073460b46e58d3e1ba419c44f99c7203b2254c415145e12a427c86e498c3107419c4c5d87aa305a34cc16918b90f5634c83d518e607841118c628d33318466683d586ae31a41ea8c750d32089c6314c5f8832043c0764bf18b322fc23fec09d0ff9317602a8eb48fd30bcc3f446998d32071c630467f8dd219fa34cc3d5046231d21eac6990b0231bc62e8c5f18c60f5408181c718c20f1c1b18c670cfe1b9471b8c6b05023192635c0ed02d231961178c6498bf1a641e3836318ce19fc3728e3718be040c63582811a4931ae07681691a490f56027836318ce1a641e3801506ce19fc6368eb30b32022437a83d5071e0e1c6354c6f99aa04746378c6318bf024462f81c11a7931be63a83c70d320d8c63382e7066a3acc37a8cf50b32022463783d9096e12e42588c708d33104c6a1869918b9350e20c8d428d33047434c80fa9a870da46374d3d84463182692c2db18c933d60f0836918e533561b38c6c999b073c6394cc984e6398465bc03b01b123ce2b7856d11e532c60e887fa993b1ddc38d442d8c2a10b2635cc6b19620e5c6364c6b87360e446354bf98bee17ec5fbc17b03550ebe02a83ae866300fc198402180fe00825bac0f102511a0634083d480170e0c002800b06692cf659e8d3503ca309259ec1d903b63102504ca09167907465fb8ea910b107160e281d1185d0286050813883972dd464e8bf9039632da3f0c4890fc132de5ba8c9d17f2309a64ecb7503ae07740e28c328397072c6124c3186422fca1ebc32107ad308e1e784c0829f0b1402e80b1029d30861f38439080108262b281e10411301e18081f88e0f0ddc2b1870708f11cde34285f10e6d30062ee85e70a350cee235860f06752fe60e881e303ba34ba5facc310aaa310a5f9c57907bd2f9e05e80f308a204a2452c88b09122292442c48d091222125f2c57b065e2f925f0c06f04391c0e26c81990e052e862b38c0096d738243b84b6396c62e841418b6a96c70a0413f8b6297b302340754bd79312064446249158326063c48a47e189161f82074c16901d12f4e44580af10ad2f462c585ae861b00ac18647158e2a205a14bc613052d0ace12581eb0565143e303850e978b08c477e4b9183222e72104c2c104111cae3958b90978708bc2924075806a01d25ddc6350da92ee612b8272975b15ec0cf8b9a974715ec2054b8189360ca41bc47bb8f7600725bacb75170230b25bacb750392070c69e4b759a6a07546ad40418082010c0238c2096e70ee41de8d9696df0fbc5b4c61501ea10ba038c655043500b6016807091ff23fc1788002964f0fb459343d78af20f5a5b3c1351c4a06743514b59893a0d525a4cb4903c2076c0e78d2e96932d240e081d31ab52d2669e81c71a692d0624d838095ef17c424884b48a0f141c6b68dc90a16378a283c5071ace14146b745078a12141c6e54af595ea2bda585c18f0322265a57ac5330a7214ec57a4af796162c042988af6961714b429b8b0a965f27bc14c89a6965b3a1c7744b2b88b61fba366c031035606942bd83de8137026c07d402f805e1b32592c2f706892c8e0d3805b1637094c01d827495ff15dc10c4afb812603f256cc61106821492398c4a50e612a963bc801d017609d2550c25311a929d629a856714e717bc58e85bf0b7a387a538c0cd08c20dea2bfc0d31cc1156e2bf855a8fbb17ec3ee4a658bba09ca52dc2d905c5295e24d83b4949f0fdc2174a41858612d20afc15f0cad28e60c281bc945f0f1433f4a298772106433f42eb877e0bac19a430d85ce0ff418643a3874601bc00a8386942b04bc2114a0b86461ca2504c28104fe335233ac6750c3d279e2bb8661048a16ba4efc46b1cbd276e1918b4293b339840d5489389022c6a31fc06b0c7d22064498880938f15f45f347038af21c0a494c57b125116d604985b49387006c50a43af80863a6a002c04300090eb61d78655075926c612c8274935b26b4588856914b526b62af856314bd268e11f821e932303dc14947bb8eee1eea4c6cabf15da129456d498381e20a4a4bec5db0bba028a4abc9571dc925be26b831d07bd25762f385d9052124fe30985208eb30cbc3ac49338716000a494c4d90332102a493c61516e9188e3f186228f9f068c3e74921834a05ec2fa47dd84a61f72104c1eb0411080611a820103d92476240890e8c6718cc31a8a0a9237246c540848b1465246e244848f149521de2b98876922712242604201845638641008206822305f40fd4107975a04440838c228d77005c35d4911854e33d2484c2a71325241e16082bf119903a604680e89207091410f47f78fee232a47fc38d000523f62f4827491eb03ec14948278bca0ec2128c5f7104e17dc3dd825091d717cc5f048d581ea17d4117871a8feb1fd4498482784a62d9a068c0d1154229d23e7ce150ef21f3a406c6130eee17aa229c571041909ae229826a8fff0a4c3fec09f0bd51fde4a781eb13451fd658a81eb14491f3e05f82748f7718545fa47b7965a102a3d1c40b0bce)) (q (ReplayFast.packedGroup 6 0x2fc420c8338821332d46f38db51bda106407483c70dc9039e775836106960d74018817b04f6039c65a8de71ba2042420c8bd913b21a7c18b83210dd20bac1c38ddc81cf09ec7758361069605ec0188223045208bc118804f0206276418b83210d4e0e1c04580e71bb636546c08dad077a0224075c169075d039e60780eb01ce10640b48db8981f0ee4021869f1d3e1ba45f8841905d6360c6cc86991b612fc60218da11b0a36e434cc0890d312d567308b549493024c07d48a596aa34dc0bd8223102a3bac73082751792096445249d585860afc42b49cb8c6a289243ccaa915de2b0421b8a9883df05e40f747698ed23562365c22904560a3a2d6c4390b59155e69e8879091a292215ac2b501410e66119811287230e641c885568313303c365818891b30a0c67b47d59cea1244247887a8f970b2446c443b939610ec3ea84390f9510ee21d844713a9272e3e489c10882272a56bc3bd17e1165e56b88cc888b37a42cb8d9a828b2a742228af280bf023c0a2805e883717ac13a80990fd10df61be841b05d5357e2ee85e70a39356e035857d0765354e6a98a530ae2247a6a9c56f0ada23c26a1c477123e159457e406384be018a5a0c461168132c62f785670dd9107e31a841e99530fa433a45a5879e1692652c443173d164e1a08b6e8ac7157c2b1895e83a30744658888d015625d206fc019002a037a2c8c593194a164465449738c2a25ca5e9c9291ca525ce21787f998d208bc5e347c187de1d7a3cbc79717a602b405589728f2f1fe43cb80b10f8134f6245849311452136244884c8103159c4af401f8102007a648c0f31729272658985611605251e2ee842e8cf70a844e4426f8cf609ba42ac855057e0b1c4374945858e0b0c4a2486790ce251c42640219bbe37946488c55072a00824a3c8670586251a630c60313ad032e30489f2817b02f4065801c964f05b416842a3893a0a8a025c611009512161e28c60877f1214593437d877e0df222ec49508b932062308c80868718441a14d378062016a100ce8b040100be08d802e95ff091457f4d2582363a125b7c45116dd28be20a8a2e8e33113438c46238c32188a481c577120533ee0ad806e8fff097c3ff4b5f8ac22d7a0a6c491029911ee247847a835b09940d6493d896e24f267ac6611c55335601d8e5c978f176c5e34309892e15e41ed8308889f1974227472b89160c1c221872a818f1274063871188c21c42611c48b18451a36235868c89a7132c269830e999b043c1d84c8181960c941bd41c58ad2071263ac4d51bfa2dda639c54d1715062e0dc818a8dc717c4371445d88ba0faa616c31506f104b6243812f02592f9e1a0861107de10a25adc4cb0a1d2b7e2a38d7a8a7f14fc5c14acd95be04bc45c4a4d961e2c5c2c18b14948b18442174a41954a03247304a05859201742498e05041926be1908728934329b422388089243126c1bc47bd8a621ef2125c24b057e09ba3a9ce7d052105260a487530e61113e227827284a3094c128490f891a20c2476c2d504b61be2453c0f51ce631ac3bb8920873f10f41cf466d821e1472282c66d0a091f46155853905421f4244dc5e704be09743538678885b10b45ad80f71409224e16482c311c50f0e2f88e4286ff0f0c1bf4713967e33ea383c0cf017e19f2376c63514811b161c683ac87830f044d7458783d60622264c0991901108e12987dd0991061619e861507de17e4192834b06921ddc0d78be70bea061400e441f85861bb40a442a9812a04ea037c03500dd0a8e15182a908be113456242a98546126c154845f14c10aa624a82a90546107c1bb845f15e611844d0882a883f117c57042a991da0a8e20f849505522bb456d8461104a1b1438e84690b0e0a8c4f68423025604bc73d8a1e8d8b10d43988587889a2afa154c6c509361c1c20384610fd60a8c1548587137d1c1e1bb870708c2203a383c377080e1c4a362c4950936107c38385630bda101c4498acd089a1184556881707da0aa44c988a70d8a04bc44d48a7892a0b0c44dc723141d224e44d844d08c2203c44988089137101c44d82a9089a25fc1518e6113ad226e44987138552261c1518e6113b91c1e5228a4d089a224c51e45879cc2258a20fc8b50e2622ac266849508be22ec24d887d11360ddc453847f0ca6195421a844d11220fb4252890f0e0e0f2c1e78581083e22e42c388b08e27125422f88bb093621f444d8377114e11fc32a844d13b6224445883ed094a133c20f87068097115c025466d839e2cf2282cb3d039a0704616441f887a18041f68df7094a1c4c3ae866d0c3e141420f4c7188861b52621c017002206a20e2c3cf0b3d070e0e28d7f1a8e070c62d41c5838a310c0ee8d368b6f19842bb82450b6d29be26a854114dd31be32983b496372c6c351471b84a609cc38d819d01ee0072636c5c10b7a1244371434389b60d0c28d4c6b807600c40944a6b803a02ec4ec4a6384a617d23f8c34116ed035e00c801501ad19c633887f1088e112453149a1894a268240ac65105c51fc633887f11555201e1ed8e208fe319c42228a6a8fdb2afc55c8ac31bae2b121cec39d102a1fe421b8806873b1fb41ce87f08fdb110c3f647bf854e1efa634c5db0bd20a42159c22305c5082e1258561058e065415981eb0416051413741898abe06225a0c31f1681319e191837b0bca) (ReplayFast.packedGroup 6 0x12029c05500a6348a021ceeb0085011e30a842f172a17842f48164808705ec050823104522f24018804f13b2040c13d822f0446011c071806f031a06c40248e6102de1dac0d28c6902e22e2440a811306d205d41bd852706ce0d5c2a6821b12e6016435684b3071e0eac1ba8089029604ac0b18043158502260a680e9011237ac6e98dc302d628bc71c8c5e811303b46c48da5197e36f46ec8055011202340b4841907720e0a076c417097225dc1538aaa81d3038c09185990d6603a4076869f0dd2079c25c8137154d079e6c78a291b25048e0918db31b9e370465986a9061a131c34b412382d6105c07686970d3a131c0918b27195636a41868daa829b053452686230c3e1d8435881e70b3237346f2841d0fd905366f48da31b7632f46c38df1011202341dd80ea829718cc43c8855029629344d38a99116e02c465e414b8c46187c3ad8665029a19040a588b8829b2a6c45c814d13510b9e2f785f1150d08f63008c6082cf116c24a838082cb249c3dd41418ce20e72074c419082e364a050c091006203a42a083a50bd205ec0d5872300b614641ab8367008e038c0378adf06d215144ec8229044608bc0258a71102a086c0ba816f096602843568165071e0504021c043083221e420b8d931b9e16646ec4043808608f420e8de51a5637c40b38d9e847b37346938dd51b22059e0298ad68283275c1508ac481d301bc0bd8031075e09d411880e8808f01bc0bd80310122011c0a0811b02ce0ebc13a809d04a62a9411883430201059e08d817b00622f2407889d90dbe059a0a0ceeb008e05045e4817b045e01bc0b8c95d02cf39843664141808e01bc0bd8031075e08c4775827501d3300403bc33f0ef1017e7758274808f03a42ee80470a960e9a023c17b02ce01dc5e480e90c2a183c2ec85dd0bb61a6c118822f0452088c048836906ae0d9c03780310aa212dc259823d00320bfc15b8141071205941c78b8100be0f64173817100aa011c77583c8808f12e468b80471a0508f611e801c85cf33a425c8cea859b02f41bd423d9dd605bc3b5813d014503a634d807702ce2f241b4835701d212dc4b984b282e3336c67082eb19b903a60bd80310122059c5e4822f0d3608f40d5854b01d201dc1b4835706ce01bc5e78170847b094c1484171846208bc25b82291792088c0b7876b02261fe41488eeb06f2028402f83d9114a05941e481fd0972345c6758cc70b322b341de40e98a9a0a4412981aa80ef00c474781671dd608c4117822306ce01dc6788ce301d233e203bc17b02ce08c41148bc900623bac4ec84e104f6088c1b4835706ce01bc0b88ce919ce33ac64b8cd919ca2dcc01582e707fa0c4436e86db02461bd41668cc107ea0f4c03b82d082e3059c775823106ae0d9c0b88d0101d234120b8c35701220da40b38bc902f625cc7758231045200c44ec84e104f60d9c037823d1a22342c67e8cdb19320b9c1fe802b06221b7436b81230c5e2c9c1668d0d198a0fd41bf8d07095a0e340b8840f803204ea1fac38f02a60e24073423d9dd60da40b38bc9006205ec4ec82310452138413d806f077202240748c9f1a2e33fc670802b05ce0ff418886dd0db6048c37a82cd07a6332c1c7839b02a6320a074c0891792166407486f70cde08f40fe8b54873f18041cf41679dd600c40bd806f012215040d5851b0d360fd428c85150a8e15141b4835706ce103c251817b045e06ac11486d10446016c0fe82e3074a2a94331816f0bd2028417f805f02ca0e241c783c90776059c6738ceb19ca12e42544167894605940b384b9198e345c6818053008d0f266858cc519fa336c64c83fd056227f20b3c4a302ca059c6888d0b1a0233f41e484a882cf02242788d051a2e332c0b38cfe881f00c40bd806f012215040d5851b0d360fd411782230a32151c2a2836906ce0b8c331840e8a3737ec53844f18112166407486c10ded0fd602583f51825103e25683d99a26343467682eb1a310ef604485990d7d017e6788ce319e60bac67c4027804e017a1d7c03103561354366410985f61f72073cb3f0e2631f41cd8d06808f011c56b406f81220d8c073835d006205ec34d806f04462f2411782310b620cec57a83170d4e1ddc7758109052101be1a583630462300403783a780623bac1d2406f869605ec1b1823109e20c84353851b0d3605ec0188109017602e40d2806f074d04261b1810912f90e960bd8694821305ec01883a503560c840848153074f05ec01881ab09ee08a4111821a874b04241a5817b0062067c4ec83a4821308bc45240e786ba00c407381091d1e343a1d2c27517920ce61188c00821308c4111810901ce3bac1b0835d00622fe40bd85b1067208a411788ff009e276419d84f106461a9c3a080f11a2a34246778d1b19be15542cc8b11157610e4549433984463bac0bd822901222f241a58c01006209d40d281ab09ee0c8410d816f0d590bae2cc8878821300c417882290212016c1c383a7074a086a084c2f106420e1a074c3bd0b320f62073ceeb06c20d2c1ae80e301ce08a41118091045e2f246ff8231020629140748dd1195e376c6ca8d811b5a02341de808902d20a041d740e98b62140c021810907720bac372841906723acc0748ca3194e1a6465640e997b203a46df8d8d0b32103c1508ac08dcb32ec3548db885d70ee434f8e9f0dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x184630887f08b2b22142ca8a7890a30a840038539054e24e240ec2c5059221023f2c6010c0627423b2c4930fc9106e3b28218852f0a5c20d480d833637ea3dfcacd14451eb633682748e9f2f7418082d304f21d3c31a863114391bb624886ec87872c7c1e183e7016224da137c2c704dd1dfe2488ea48e9b24f447b848312151cae18d8bf286df08a41b745638ac62692341c683108e12344b446d98bce1d4a36bc8210aca1eb220dc8c705820b244a4800910a10a5e16282bf058e23740048836820f041c53f848b1461041e244874c807318c458940078f7e1b64395810704a61b5c29380070072192c45281bb052d00e636b81070a4e2e6c26a83df062e184c3e08e01175a1f3c01c838b08361ac4001441b8336135430982530bee106a003c6d70c26041c12985270d46066c0d180070c961dfc55282f90a05001e08386d70a4e135435181a30336184c00383df08ce1f743e080bb16e9041e36c87bf020d0a5e26a86130bee0a5c28e47bf82ea001a3bdc233051d1cae29d85330e55046e08d8bc68e570aac40e46ad8a7614cc49146998b6a014234ac57b17a504ae5f9812b0b3b17642f384ad94921d4a003c0070db214ec2998b0c86df088c10c4347854e266a083c53b05561efa003c6d70a4e1354447800706460edc08380910dae223c003810713b6192c29384d506460edc45286130bee0dbc19f83470a3a0a5c2f4825f0d310d1e36b852709aa001c19183b7111e0dbc19f89db0c9606e435681a31222041e19185270d2a11841b940078dae22e41938007009e186436b86d9114a001c236834711720c9c18b877709aa184c2fb82ad020e167214bc613046612b414b41078c261b5c26a85f711720c9c18b81b90db2229430c800708da0d1c156801d0dc2398436b86d9114a1864003846d0c2613542fb88b9064e0c5c0dc8347055a203400e809f0dc20a9c08387c2800f1b6436b88a5068e22e43098527000e0d2c281c1bb16ed0d1e29d8aa8800f1b5c45c8327062e1ddc00385270c26135428e82331831001e36b88b9064e0c5c26a86130bee06e400e80f10ef61b5c45c8327062e06e445284af003a03c4081850304f60d1c003872b0af61b5c26a85f711720c9c18b801d101a38040788c69052a05bc250472b8dae22e419383170372233c39581a4919f1b5c45286a3095e0a9c00581da8d2b149c26a83b70c2601340218b770a3a0cfc119869491731b5c29384d507be184c0dd851d0466089c40a48a58c26149c1a08c748d3317dc29383df0c96195434c488f8dae1b6470083e2826704cc380488382ea244242dc443087228da3eec52711051b6636b87dd0ae6149c58d8e610d46066c36c885b11071a9c36f83de90b7024c426c2d900a120062998ae88fff03dc3a942cd8646118416647dd8fba1fe23fec53315211fe629987ef854e267a3f6c74101e21b7a359c5730d651f7629386d70b1713542c5473f93ee10f44fc43378c920cdc39f458b8c26162c0dd851c8f830d2c0218b768f772a0c21e8a6c8ef70ab4370812883e3223c441400783e20a1400382ae8ecb39dc10d42cd8a4e25bc1ef85e509b20b323a0c5e70e811d3e05283c28e8317643a9472b83362902389c5270def279c1198b888deb08bc14846d9845e08c411186d88de7136405e44df89be1b82378c04306e11bb616380b10dc51ba6224843d10011b9e13986e5803600540d4409b8136014236ec48f14f11b6e29c853315f11b6633088150b5d076e0ed81e518551b5e16c85c50d83090c5f646bf84a61a8c591828e8d671984293824317a11ac619b82008d5b17e46fd880c8d530a9c4cc426184c229e234ec015138519b606a866c8633126c19583eb06f20c6405e432b89360fc46fd80bd06560e0234dc6550ca616ba34cccd506a91a5e4d0843908821fea231c463155a11244044463887a118a34ac777051d1a0e248884c8ceb0d042588c7e8ce3096c16a8c051cf5171629c85c48cdf15c4502466d81860072332c613044a089c336464584be260a317c1b9127d182e24584891459171629d8b028b3b1ffc47a426f87ce02c413784008b2b2214248889c8a8f025406c444b88961f0228dc03f0d4914661f38439137103fe265860501fd13e60ef8c36874b123c18383a50b7e17045998ba8828f1294322814716321a0a278c70109fe2e72269c0a50c1513461f38b5e898f0c6449044b9819e1dea213c1b9084d12b63fe80fa895316f42e28674892f0f9c3714495833e15ec3db44858af2108624b86f2882f17a44a3440986ca2ed21fec0d30db217a45ac43f583b2073469943d98aea318a1ddc3bb04ed0f4e16d87088793119472f439183be0e421dec18d16a10eee2f487ee875f0d7c1d843a780d615f410f43a58ada1caa1cec0d311fa2d621c8c1c718750e0e0e38c2686ff15dc3784343850209fc66b433991b23582188c55f0b06167a186c4870dd90bae26884d283cf075461e417185820b0c41e41698bce177419c8520829b1d940a5c5e9029605320b1c8cf0592216a0a6cc81154a0c5428d414b84ae1d92095c5790652126c5d241238a9a0c8c22f84090ca2194c3a740ed8b060e442cf40e98bb2176c22f86e681431184633408d8842241421c88f88113110c460406f922a2f5a02cc5950b3a368a005c0c11325001e0b5841d09f21212002c00b000e) (q (ReplayFast.packedGroup 6 0x1fc654a87f113f51fe62f487f890ff2a6c5f58a9690d721ac36a486f950629b448e8a7690d72c74435486d8bde17c43f9486b89522a22434cdfb0a6521962f78e1e90873b2c371447b958a2bcc54e843708f518a63148ad088f72c545308a9d08f62c12378ca4d1be1148619e8370888f111c40b42f3867e0bcc3788520828b0514415483b8ad615bc580483995e62b842528ac48f1b0b24160878c901b21740cb819d10a105c60b8889310e10436086880c8aaf155c13186d488a70b2402e8452903b0de432a83b0856708bc15947ad9bf624823bcc7790f59079e0e08c3e839329945a541bf83ce06fc61481c91a71079e6ab81e71a6104360e381cd0219203640681df10390e861d08386906f20dc0e381cd189520de61e81df1aad208614e86d48f5720842b587aa906b006400a80d890631d6c37e875d080a1d3e3a784748f3f0b0c3cf482f839a35fa416c1df03b20734697441f8be2107a086c10d18a21554622481d9a922d1c6aa480d97ea30e201ec03d007e09e202cc0591be636842cc8de68ff3179c17f44db8bce136c26e87ac8fe307ac48047e784e609d401d8e2286fb124431a82c30dc503b66eb80ed0b060df23accab10882206a2dcc5b90da91ce6300843d0da91c0e4e6849110c51b3e2218912865b067c18dc57904e6179c12c825707620c6c196801c88cf2b1c243889c87b728ac21e8a26861315e42338e0106420c241ed8807164a3af41b6448f891e23a228dc86b12ca10f44b443bb833e1ce41398317064e1de218ec70306562e020d2cb2506d9059e0b381a5032e0eea069c31d01a50e763bc8272863b0e7418e87948a1b0c743bc40d38d9e034c28d839c81f3177407c833d0ef10e4e503839306210df61be850c8ccb088c33243a588860e92065c60101950ff63ac83fc816b150405a47bb8a961eea308c5410c21109e26e842681d31534074472b89ae1caa173c5ed05cd101e092815d080e036a318c64b134504b631a812c85df18c417747e594d606aa2dcc5b918d91f4e2448c70884717ec21147cf84a633220a7c493029d1f2e2a5889a8f2b1f3c42e41f183e2110c21e887e8e9f1d3c16187ca8e9f219416088308e172bec4d880fc8c17182c16482c110d91ab6161882e8c17237c16188388a771f9c24987948a670694385444594b22bb218aca8909122b92154c481091a22520d2c325062a19b46fd8b2a8073207401c81a50c161fe20d2c81d0072149c5d68836807320dc01c81a5000e0aa435682c90a6605bc29d874e8553207401c81a50a3214bc29d844502de0aa413144458a761f4a154c27505521a1a02cc05908891f6e3ed88690592236a3edc2c1058620d23d4c7a905821f6a131c26310de0b0441d426385860b2447040398a7600e2007c263001d00e60d282a10fa61f940b787f100721f4c0a688368fe305d43e943fd81a60ff45ac81a310191f4e0d280070e9f0a8415587d28cf711345f340398a7600e2297c52700ed00e640e8527111e00e228cc1a314dd00e600381a5155220dc40e8e010a4e2eb4405852f0bda00e423a87f10cf638040d28527175a202c3a78519034601da3f8c2a113a501de03b81688a6714ec29945ad8b5a29a422388048cbf1fc441682c1108514d629a865f138914d6221843d138114be0d288750a5e200470085350b2914be400852f110f221c2448491113d221e53d848d110d223e05a82310c2122360588c209113221446682c910b1221616382c5107d21ae221843912ed20de29d88368a6714cc45647e5800e1f9241bc1a5000e055e153815690032004444848d14fd2006244849111451f9629989e88f770c8c56547a3864a00ec1c043eb88c20fac2308c2d01791c365cf8c2115451b76221843d14cd197e21c89ce8a571eec221852a8c17149c24a41a58e260692130ce9504c10a762ff87e4815f02bc3eb41a5900206942b98527053a0f8438687a303361f7400c87ce853b0a743fc43e18bce095c12c83378d4e1ca2166c60b0dba291a0d2c527034a197c1f088010ae638aa0d2c3371002282c2ef8573034a0a8c6318801066e15cc166891090030a7436d41a58a4e15cc505896f0646319c26c8acb007619b40d2438b871620dc16188dc87170b24160886a866f0a741c583368ffb3a8c4b64337853a1ff436d83370ff11ff633085270aea0f74715438b9002110c3fe43598592239219bc5730a4e1edc0d1819b0fba0064552804f066e128463143378bbe0ab4394838b06b20cda43ec2a712750ad615a80e104e92186069839d04ea0c9418a87788edf241c3b740f98bd2096407c485f93c2110c4e6485d84e609e406787788d6712e413b429d8d660a740b787d1800e1f42428c779097209d22b2c565091a124c4db477f8efe2234247887c8eff12442498a348c7b1dfc4e2848d10bd14f6150863c853b207429e8317064e0a74598800703362a943e3c2a105561f5a3c5c78b0f8d21061398275188632da40ec2a1000e14e44f247f185920b0c45e469b87321a6a2b2c85d09162182208c63113d90f0e20888fb0aca2a1214ec52710a2383c700853d16620c0419381a502f618441e180070c7a1fc440e829d108d2076249829d12a51fc6248848f053a211231ec63d136a124c42f463d8922123c42e43c3800e18f41508007103a0a9c49a8841126e23245be84390785) (ReplayFast.packedGroup 6 0x15841cf444786c61f02137c49104dd0c6e18d895e810315b40404441918a22fc1d288c0887708e433743ff95da0e9454b43e585aa2e221f0c90319f609e2186cadb116a0c3450f43af845215445a4431b931e0e944b8429d87de185407a8b6f19021d4c12ec33d0eed07ee11c85a4811301bc0c88193011104761f7845101ea0c8c36c881c81f303e40b7811c837f1efc447411d83f60b6414e81fb023a097421a8177064606fc18d86550e220de408c8c6886370f841d8425d818a244408e832301da1eec14e81fb018a00e423081bf046e0a8c12e8ed307c909761f08c64837f044c40a882706f1047607c829d03f604740df852b04461c820dfc1fb053a047440a81bf0a550476062891103f604742a08bdf0cca205208ec11d03f60a7443a843b03f60a74062803904ba08dc18d823f07c90c6e3b58229023e014212ec815023e0cbc4ae83ae823b07ec14e8875018a00e408e84d501da15045ef861317460c04605855d18f60c6c12e411d853a07ec21d8875018a00e42f6811d046e111c31983e50af606fc311861f0eb61d8433983ff096a214c43388550b4a200c2d043e58c6617b4405831b08821b543a383e4888f08843b5411d853a07ec21d8875018a00e42f68815023a18cc0df86230c3e1d6c220821f08361ae41148ccc8883202c18d84b4837f03d473486f912ba097c35383b0823b07ec3b5822900a204740df443b8ae6198421d410f87620dbc087443b8a9621dc2f385d9178a0a3a205c2a713490ffe153856287cb17fc1f28ed887fb096c04dc2d50ed608a404d43e595d2169458643e18446043a12ec5ed09861b542c485c107fe0a9c4ba418b84ba062a1acc2a71da10d561f784510c2a03d4238432f8e82102a18dc8850cbd0a8e3b58e7b0452300c028429d818a220a0b1c1630c15096619180ec83f70a8406282a71285058e2b5856911a103f64a2884881f3031448840e58c3223bc6c540d5820204a2064c443088d03161dd80c9018a0b4c07280d501db15045ee40e581aa233c35180c907fa186407683e501ca09cc21a885d02e6005407c814081db179c26b84d90d65039640580c908fa18cc1fe803901da1b5414e82c101c903b60b9894a81cb0a8446b40d581920c5c3ca40c98d460b4c30c831b001d01de03b835910e5003e00787c704e609e422b85e90bba095c418833d026a10ba03bc2c1058620fa007c00f04e6096403b84b901aa032413c8175014a11ea06ac14d01fa01cc3d54077801e29844988571113e2b140b88077153a03244e5827902ea029439b8af2819327cc14f882a80ef003c13982570bce17a4197881d03f60a8c1aa8075019a2bec072400f84e6003c03b80d504f20294064814b02c603b446c86350d7a05d42958518847b0a844f2414b82ea21d2076c52f0db50356007814b04e501de0078273029a01dc1f0817501d9003e3c7800f047a11bc14e81630c6a035429e85ed096a1d6c150843b0ecd03562b6856f118d003e3c7823d0bda09cc12b85e90a6618cc374846f097614340b1827911e612d4262866d01aa1d6c313833f0a5e187c0b487390882003c2248545100a0a8411c878b04191ba6139878f0c6617a412b853308de12ec479850d02c61f442f68475104219a400787730dd11e3e139807711b609e4052878e91b7179c12c82570d4e0ec432a83b70bd20d5440e866d06a60e2417f40e59176298449880e50fea017463c48d9854226ca0b1c2a102c51eae45d8a611262039425c805d18ed12e658281911261042605f82530bf6065c25c87e9021218fa36bc6d70abe1eaa469c10d0f4d233e2a58aca917b16ec3a3468f8bf61a3a45bc537116d1c5e228871686ef294c567837715f920c605d80c900391fc61a887088f9b28344fd84371401134648d8a8115c62bac55588bd09a11f26573853115dd1f16245848911cd1ed629b8adc8dd72a1c29b8a988d5b1ed457e45bb8e7612d42f885bb152a1fc42ac416382c60b04356438b8716278a305c8d30ae226ea2b2ca210a6e284228cc5ed08ea1b5437f85c10c02180c20089c08a1b0a842b240778a32150403b450183222192269c1bd17922ee214ec2a105561f120b3c45b02ce143400d8257053910c60c6843109a609e21c5c56d0ace26ea14ec6eb04e6065c3bc40ed84f2029407642639c6629f2076c29d0a6a00e42f686331102187c3ad87610eba1bf439d85010ce61f2436a88310e9e098c1c5860b173e308407647c9921a2e7c3dc47a7957a2bac21b8a948a6b0a8429a40ed899e03b23d2c19b066d1e3e14e803905560a843c7843b0f9232a43e6400f801e0644220c441089210f43d244418f4e110448243378dbe0cda3dac52d160d119e3da88f10ad224b2154c2a908cd231e15587a0917b2a041838a4a9173127c6ad48a596fe15845c948a398361a12102c20508e9227e53084931175224e4498afc913b2adc547843715cd208e4118a4a8f6b15c42b58a5e8573187c3ad86fd0e4e099c3b98ab314aa1ed4545409b81360ae21d6c3130759226e27d84aa8e7f18042ff8aae80cf0c440338dd6834b06941d544398e7e10e422189fe912b15d41ee831f14ad16b63f587fb074a205a2cdc5ad0b350396562882b01ca27ca41dc83b125a159c48f450d81aa21a2197c32f0a19224e50881eb123d223e4bd8af0888b21fc24481370889))) (q (ReplayFast.packedGroup 6 0x48c10c8b650306046a07ec0810dee13840c682570c4605ec0be820f0ed605bc26e8867054e112c21e80fc82fb0204270825702f605bc311818d02fa0a9c225417b88c2126c18f831916ca05ec08d417d89c2095c230808102fa2d94384832517ed05f61ac84e1031a001c02681ab02fa1dac1fd439f910e29d45fd899e8703184c12b87a30fca1ddc21381b90ef5046e490811b07010dbe1b7872081030fbc3518081073e065c0ce861909c210e40b988690c26094c3f386f51d3910e604c8550885b08fc52d43ef92220e7e0ba808084c718541298273032e398441a87e71cfa1c6a0f9c44d07de094c139803b0859042607a825718d632743bb822f0be90206040809985b22e22040c4e10c321544040809903e63984351819d032e04242648263073e0e94216c4b108590e7e35181971cc2094c1a08613106a1f9c38d8e9d046614545e14263873e0426258867a8133026435181f28133020427086190aa2184c0f982531cc2098c0a0846d013202fc47a8043055a04241cfc00706570aac2d6409984a617ec30987e70f9e3a7404c851500860ab42f5426383e639841298619010213842a88613018606ec47a41f39222020627086190aa202041a0845701ea25ca040c0810d46138430c808104c607cc2a8816f061b184c3388007037e096c153851883e71544230818b830e0cac0f9818a84c702040a3c16f001d02060408e61017b02ec0a68e63031a001c270826d017a159c4e440bd9102098c53985ef14061804133861f061a1d6a040c08109c2186405e816f09c22f2c0c6800704da051a0dfc2a70d05051e12d81470ace145c30f875b08d206fa0a3c88104b629cc4338a030eea25d442c8147130d02f612b85510c2611845a08187017a17a40dc823d85b20a3a040c16f09c229440c680810882398405d826d087221d40038a73073e08f221cc875000e098e21c81f1058611cc1314441800e0a9c23d408182de13840a68bcb010209b609d8e7a810305341ac84e101020634003826d029a0d640c6800707f7102c239844110cd0e7e1338601140509b6539886710a60e7c4a2889084d31bf42b386410c72190c23e84cb04d2138c136840484d31bf436187270bde13a42e6826907f61d4223ecab5115a2234546444b800e099c4d24441887a280a1ffceb9102625a21f0c08902de1f1a131c6dd04c50ae652882b8819303244c043bd88ea172c43243a586be0d945ab431b8bae174212dc2a70a35095e00d8cc2847b0ffc52e40898a720222072cb6b16d9022607287c702ea0224150823c81130a8425c80890e460294169818d0f8e05340ba89e1139a277465284f113d9022615084b90f8e0534072817510c626cc31e89cd058618d4044825713e2159c53a83bd0b71095e1ee8b8904662f6a044c4b90f8e05344e6817513c2235c044856f0fa508f64f0885f087a1a4c4eb41ef8bde15bc0ca8e0683231adc0f7418584e609e412b8830811316fc2de860311ae278443180890ade123428040e5830a14e425c80e509760a8429a89e0830b0a844df40e5829a1f1a044c8630592235a037c1850895003e07c806f0d46003c354406f801e03e411e400f801e1a8c03782a712c501be072800f000e1a8c037864309d60a9c155808903220b5412d89a513521f0c37c897f0c0210f41cf861f03a61d8433985a48323003c03786a3054e253400786a3054e2162072c00f0d4601bc23e888880df003c35182a712c613ac00786a306b2148c153806f01ca2df400381910e72244418d859312fd0c6e0038739074a17b418d8965079e0d042868c7e832313ac00780898d462422037c2ab054e148c275800f0d460d6400380e516fa11f40d6806f0c3a0f843d987d30e72254c2c9895480df003c00384eb0d460d6415380e516fa148c03787390bda11d433482ab035a158c2a280730112164c4618849032212a2044c2a7001e001c35184eb01f214cc22080890951158e3cd8b91134901be153800f0d4613ac072800706b203e41c5806f08e62692291c00f0d46158420543e1854e2562007c0f90972003c1f085c50972148c15087c7137e053429ac3a51399148e27582a113c114362518e568717151437b40e589d603e4072838b0d4611f426ec08106b2242448882a716fa001c39c847b053a25fa263c4cb0cd219dc624877281030a9c040447d95fe08ac5c4438b89d6143407280f90c3212e413c84d307c22bd42a8838b08fa2e640e08bb288fb09cc12b85dd0bd211f436a84350f8e053426388308717159c1c544c78a6a0cf42178bbf0a0906b62918a7281cb039427584dd0d460a9c1ac8993000e2df40d6843d000e06b426385ed08ea19a42b1835511862f344bc45638ffa2f3422041ad898e1e740d644dd801e12e20d6c1ad16fa1b52072c4dd01c914f6153898a81cb003c0724533908e0e94422447b932625d41d289628103020423d44eb82ea13aa28ccbe9135221644a88cb10eb506b60d68a7289271e2424987a089d712ec26ec6a31221131e2b7856d117d12ee0ba87c689730a9c275438b85420e2a254c05d191111ee4ca856912b511c63b28792801f1864169800e88df14b45ad432986521eb21f8c63b0951062e26e818a82470fc426340e981d2048a05bce87016d04ae194812a889315a44974185830a2dba07fc5ef01fd04b6161812c873f) (q (ReplayFast.packedGroup 6 0x2ef441d81810ed6272c0b8889910ca13b4265830101a623d43098b0e80df0dbc0ba82bf06e20e7c0ca807106de0afc270806f00e61c4c03282bf06de01c403784e104da272c2f78d4306aa045c26286270c5618b429686750d5a09bc492820b143101ce33a8af480df019415f826d00e2149c03786f70706138445288b7139617bc24684c30b9e22dc27085650f6a285429b8ac080df019415f826d139601c41b784e1034e076c0378917141a01cc57541db89c2350c18185ef022e131423a86270c5618b437f81db107a21c410488b283b7076c4fd890104162a520edc0b10b9a092c3e6406f80ca0afc4e5806f107a21c4459807383c207ac44c81ee80df019415f807309c2350c18189cb0bde123426185cf139617bc2578839126207840ed866f1d7a2254037407380e60e0e29b8aee84df14b445740738606272c2f784e10aca20ec45b848d098a130c31585cf0496029405886eb168224c4257883900de01cc02e8c8680e30afc03289ab06de05bc1c1836f057e019403883e504da22640c9817b88e62c52038c2f506061984038811702f623b43b582d504de07a4171823703de24c20bdc11705ea0c0c4e5847708e605ec45980b1152901c60ca89cb05ea0c0c27081a7113224c42b7807110ca15142658b0e8707019415f89ab07060e7e0b7836e860f0c1c54a4383857e01941c6838300ca0afc59b836f073e23b40c98bfd022e219423985c911661e9c3768a94875f02c424b439f857e01941c18b3711760afc032811704da064c0bd80b115390e0e03282bf166e0dbc1c6889907050e362b38b1687070afc032819317fa17bc0bd886509da02942e483011176065438b8839070328940968ae085eb2f0477a426f8b8e2bcc5628a9d117610dc13742a385ea22620cac2d5054501c65cc819500e202941808717095e20e46a2437180ca26aa1b7c06506b30afc1a3c9ab054a20aa195ce6104a6183c32e8b350959062e0c588f9092220ca07dc8f5045e03ec14840cf84a61a8c73080cf017e016c47a42bf9cbe11ac72f845505b20afa192cd3b03be30aa18cc3f518550afe32e82e304460afa186c30d105a0e0c612430d83a607040ec8c32860b3a5c30a83fc84bf097c4c842fd907232e215fc6c707e50ae62c686f0853712bc41c8dee84db27544a782c710e109a613488cb0582253a134c2c5057e238a133c0b10495098e1f38ebf092d095e5628437153907e65308307153905f63e2848f11f1032609e806280df28ec52589f510f62854521406580ca138403780c902fa15742b7859704a639840b988411d261af418f880682fb0324037806509c205f41298e610d462c6c048818d18862ef4591876b04ae05cc4208e930c66098c03b82ab03f1098e3518b1b0352060437282530c2a1ad435f838d0d6107e621a8173000e23d42ed875f060207e4276425780ca13840be8253019201bc12b84e100ca01bc064817d0d462c6c0d4818116460244730825308b60ab435a85b500a20b6c41b425782e621020fcc799090e203a0c1c5ef0ed90326032806f019215bc73840c982fa1a8c2708065163606a40c08bbd0ed6063403780c9030506b63c6879f0f11034e35a864d03f1032612980070192118c06986930d6a01dc76986330c9a301c276418382fa1a8c270806516362ef43b5818d00de019400381830afe0aac40b87b10fbe1fec160848914e5060e03b82ab102e1e642468a7282fb2444037c17500ca01bc2b0856f125501be0378e6300ca13843518b2316362ef43b58a63031a0534003852b00ee2204539414790b60f6a037c17500ca05f403781ad054e051a025c04b0ff901be032817d09c20194037816f034e003c0d684350632005c10c8183000e22245a080a504da02f43198195832a05ea0d6c16f04320194003888903590866153884a831712244874183853624620bec56f060905ee2f783bc828f264c221897482130a9c1ff40bd932625fc4a886350e71020674e809311e901c62b7861a80df001c037835480cb01c403286a30102001c08480bd0afa108404881ae817b042405e807100ca02040a3817304c5051e129814702e6048e3f38122828f1bdc34b80070d4606342708623057104260ba8070817b01c403286a3032e398401d886880e3019405e86a3032e398401d82530bf602040038619021201c40a38851093e01ac18986ab009e0bf471d81af06e2249c2364147817a05da091c1bb1d39042605e8007065601c60328081017a1a8c0cb818d1cc200ec12985fb000e15fc3bc80c303e60424309869d00e223d2084c62308c6099c21940fd8e622b5205ec08100ca39843518aa10dee02f2072cb6700a101c602181ae80cb24440ba816f00ca19d403280810dee0c34032846100e2062c007407180ca020427080e5047e01c2072c46109360e02038c461070239dc038822b02250196270806508ae04240b7800f0afa0b641b7406582de019404086f701ca08dc07e811b854e26a207ec0070c46096c30f87610ce62e843f7858308150396072800f0afa020437b861909c20ebc10c40e582de001c311806504b6187c3ad872701021bdc0c680e5068e1dcc3118a9b04d226a2072c00701ca0e7a032c29d010203f408d814708c217e42be8b410936061c18f81230bc22d9416e806518d1046e230816f001e15f424d831f0632) (ReplayFast.packedGroup 6 0x268a08ec00f015202d206bc14108da12bc48881ba815315345c140358012003c05487190646038401a829d01ae034a01ac57b034200d44d140d38c2a1ddc3ff801c818f0b7c17080510452106a054c0090152003c063832301c2034a08ac83902130a9c00540e18af613640cc83b081a70c8c18e857b01a60fac1bd865319f60acc34c82db1d11034e2f28be51bf5031e23080a9815202d64888346815303a4007c00f00b602a4059c6a9160902a602d845901032664152881a801f016c35481eb00b6397c21a845f08d616543c8800f07fa034c0408e3508021bf4569402f8c2a097a004c02f02ea0022017c911005d028624984710a76161c1c987d880eb178414a8c68805f00240ba834707920022007c96b054a1fca004c00f001202a44888457005e229c07c400f801201d4059800f0212002403a80b3001e096c003805b01422fa43ad873b0d5207cc10c862303f22df446489a50b021b5414b84cf0ab207a43b5876e81430a9c004400f82de02840d3800f168239e444a40b380122424059848100ea040c00482a7037102ce00480b3054e23342b5811a8167002403a80b302de2222059c007054e25fc5be87388153016c3544075922200260638075001218541ac80f508ae229c0f786d910ed01d615f8af3057e00240f58615022a232c4d380a9047202cc4b083cf00ea23b413489cb016a04744754075934e25841e788cb047202a403a88eb166e02d41828268816b1cf425385310ce6267405a85a280eb258446583230e3216a40ca898500ea038442b894f025e01741f18c8481670afc0598008822b0afc00485f3022a119c0d48359020623b40a289cb098613142a9862b041605bc0c789cb0be6092c12c814f1175096643d826713e9092e54c8a330876222a105c2bf126102d62c080b483530afc004829d068d045615f800903d602ce1a3802f864215e430a80f508ae1b6445383b080130afc00480b3001200bc15f805b03521f2c0f981151235002601782bf06b207bc579821903f216040f98c9b014223ac105800904d20712105c9ab03e6326c17a820a8433152c2c5420b81422cdc56288bb153a10dc1d74209832a07120fcc5730a96198412185ae83e715cc2a583dd19e902862b9854b141602844b786f283df0afc0f5c05b160904563dd8a0b0d76176407d402f805e031e1ac82bf01670a8c08a402f857e2bcc15f8c4f005d02a6465856b134d00be15f835900b62c140548e01005e23ac58b89ab12622b1454e8a61058a10dc1e780b2805f38042a084d50646031c230825913b6390432a85e90e220f8c5cb8373005e3a72054c05b057e0d6458281eb11d62c5c4d5878712621e145628b0f153a3be411c87e30a6210dc1f38b37015107ae0638195107226ac56288bb15c217cc1f6838080cf187c3b0867300cd071658a87f5038a2c3a0f3c2a7131d02f615380bc81830a9c06041db956222ac5098a1515a1071626782ee823b047422888a683771e5c06d82fc837308641ff830b12ad06a64cb82a5103105965748a0f0bfe2eea0a4c4fd0b3e170c2de8744828b09a416288ed0f5d02ce41c8b37051902a61318497163e1cf405480b3079e0baa096c54d0675048e2b58b2117dd02ae0558a9a82170c940ec81d31899039618c83f503cd034e4c482a5102102ae43f8a35038a2a0a040c00b0e2a22ac05580719156284c5728ad102922ac2037c1bb0101016e02d806f00e2033e30a82530cc60acc11e407180b601bc331807080e7163403940818c260202039ca4d1b4d016e037805b01a6033c03940d38cc20aca067c2530c2a08f2039c06f00b61984038ce6100cb0acc16c869880b701bc15f80650bde138402d8e63029a2a841c68071116e2bd430986710f6a20e4068812d0ac901c6032806f00b6398c15f80710c2619c40a680d11072398c2f78381117501c615f806f00b6398c032814d022e398405286a3031a2c6c0398b3700e2034c3b582d504520392038c5ef00e101ce08b818d0bde13845de876b139605c4038c86508ea172426586ff151e2274200405b80de398415f806509c201c41c6805b0a4e2bd43838073068206ec49f40739cc21c1c30980bf0afe1a8c12985fb08da050447a80cf0086203415682f280b701bc730807100ca0afc59b857f16361a8c12985fb021601cc0a2805b0e0e048c0cb81650c9210b2091c10b00de138430a82d90d7d016e30a806f1cc202fc2bf86a304a60afc2fd806509c2154402d8197101a16345268c150fd2213c6e3863f03f1016e03786a316360afc03284e100b634a409141459cc20294351818d10ca17240a281a8821701bc7308071017e15fc15f86a304a60194270846d028206e430988f5095e20e40218c551056042c5248d12837315fc0a0846d0aa20a6a091ca25058224c2039c57f022901c615f806f04a60194270807115ea048c2708af50c2622dc2938e611636094c061867101c21ed42b2812f00e623d4257883903722e3c6fd842280e7136c73081f3068218ba038c06f057e0194038807300de398458d80710a8e39ec069418183022892039c11700e506a63718a9c80e30afc0378e610d460194038819703e60ff4069889900e5034e15f806501a6060616188ba81a70afc0328a2480e71a8c0c6817a80e301bc73080c3057e1a8c0c68b1b04a6019427081a900b6)))) (q (q (ReplayFast.packedGroup 6 0x398405f80fb0c1e175c2bf85fb093211b42c68a4d02221fd46c340139cc6094c73080bf01f6183c0f5400f8056002402980130346094c00785730cc2152c3d282b301761a64256831b05b61a6a007c0410012008c31180070bda018c015805300260634052804500a2052c0ba800f0c6601545548147011a10ec0f8400f84a6003a02ac80b00ee187c3b086730daa0fc405540518c46001c02280710c661dfc34b80548083008c00380630056002402980130346066c02280cd10d201c4311863308c6202c30f855700aa1d6c3b0873b0ce60aac050402380c600ac00480530026010402280670faa01942338081086a008c32884f309ee0acc34c82d502e201a40ba8eeb106a2d92011c0650102018c0048013008a0104033802b00a6068c0cd82530046021405d87dd02ea01d4007c2d5001e0464028407582e201d2042cb37149a011423387d50b3a01c42ad859b07be05c429388bd17dd008e032808100ce00ac00480530026066c02083171062008c0a0406580561984032408180c601040338009002602040154069949a16340228068810301141298085010205c2042c04508ce1f540528b3710862a72040c2d5001e1a6203ac7d508ce293459b85bb0e8e2bcc58b893103f62982034c4af107201a2033c00900260114020802b019a01c40b8806680e3094c04d40678012004c029819b0056010403181a310d23b5406187a5008a119c25788390b1a01c2031c02b0012014c00981a3014a0104022806300ce01d405d83090f4a001c0ca852b0c66220431185ed0c3e1d6c3ae86fd0e1a1ee43a740758af2068c0228253095a16742a385d7135e188c00384211cf6050430f86330ec201543398641100211145f7818a80cf018c009802b0012014c0d18041008a019c05d83090f4a045c2578839032a05c42c68c4f00e32934034cc110411019e0d18253095a16742a385d7135e15e402284211cf611b40a08117030216346278a4d181a0712031c013064215e4015800900a6068c0cd8045019a0ca4095849b06ca3b041da405585561b5c0d686d480a71a8c00440478cce0832022c19f0d45010600980090056183c129812d095900ae73080088027004c0ba802a806b22a45088acf06ee224c0978d2080570024009814d13be3984052805b0056026457a8b050e7e098430f875b0dfa2b945588685151100ae02d89df055239840a680a50d46063458d8bbd0ed61f6c58280070e7e098430f886b0eb61bf41e18c21173e2a7a009c0091cc2004c011c66300c9008615587f280270024730805b06560ff40528b050eb201c2004c00902ea004a004c00902de004e05a80a900b602cc02d8e5f08d60202007c229045e0ada004c009001e004c2a586f6802700840098009001e15ec01180f5018e10b2011c013001e31cc05a40218026003c2fb800906420384034817701ea115c46a825d008d006e26b80d28027006c01a800f002614fc26a8613001215ec2fb854117be2d0c34a8447032a12bc25080d7027a008437081af055e001c41c402181e201d4031401b801e3804009c009001e15ec00d806704560024009800f062e15ec00d808b023a135c03383b1041e39dc172812d020600d40fe805b00a2047c713858d07c612bc08a83890042096c52680231b8a37ac1cd8c9280370e3c004800f0af6004c18b84d707620f7c00c801b002a1f7401a80df05ca0474096810300b60154015822b041e08440288113023e389c1da84af00460f2c311825b008100ae00780090af600d408e8103025a004c00d8019002a0b9418b80df09ae0f7c1d88055109a00d402d8009023a003c096801305ca0c5c06f838f0af6135c1d881030036006400a83df00aa1dac09c802b04b6188c25787dd023e389c0428653085900ae257858d149a20e40298dc5197e34b46c48d7d0056023c0228179061d01561c787dd00aa016c114822f0086088c3b581130966008c311825b010a0d9405e8109097902f62c680bd03cd02160d283cb0081008e2c68a4d107236946e28c59010a0092009c009001e04740118035025a015400980c90af608ac16d841a802704b4475857b0026066449480e101f22f842938b3703ee1ae41368a4d135a087c25a82370e8e168458b40c98af6022c02880f1003a1a9c0d0810e811708a4033c23f0835008e01a811d001e04b4004857b06420384011822f00d2007411582df01e22f1c16a80c91dd6191418d80f1178e0b54064858d05b6101c74483a9106e096c46940238012003c19080e1006a0474096805511d615ec08781a10eee00743f680f107be0a4402885270bfa06c41598229044608c402186530ed60d14259802306da0f2c020825b10f21e9c44e8a4d04da157c0a4404180aa010430f87610ec619cc2e984c10a7a0a9c4d2831103cd010641c82b8804703c402882290a4e022c190812d020609ec21a8365024a008c08d8b168047010402a802300ce21fc526861f0ec6174c36780bd90ce05140b240679b6e37ac6888dd31b3a05b420e83c50476001202ac1bf022d008e0118867028a02f4579402387a20f3401180551c9e03ac03387ee81d729345628cf9083a36ba02ac4bd149a36f2011c0eb02da0b4477b802300aa1e0c3c081890f0d03ae25e8a4d1a3203ac6c4410f8af6043a0a2c55f0b2222844d280b114f901a62bd81a100d2) (q (ReplayFast.packedGroup 6 0x2cc400481bd0a09007612783d701f22e2c52680090056072c118801c8057002411382230385007600e802b18b607546a3402b83c6075c617401d9b4e31440ee8d3e8013007400483d701f22e2c2fb8007005e0edc0768b790bca177c2f385d909ae28e41398387005a16345878007005500be1b0834b064e00cc747842b02ea12c200ec009119e0c9c1b0887706963a3c5ca4009803a15cc00480310dbe19e41ae8cf4803b007418b83210122002402186111716015470a804b08ae0d741a5800d0c9e00c40218b0f149a3a3c4538b7102ea141c035802e8097010c308858c803b010c308858d012200240188069003a05d41f1401d8bee2e2c01880430c22024400480690dbe1a541ef802d08ae0dac19e83851c2a007430a804b097200ae5268072803b192c018801d070a38bc212802b00971fbc587402b806200740bf802d008600ac526829300e500be0408de2805700c400e817f00860a4c25c4009805600bc1918321008618445c5809106c20d2c1ae83f70032005c02180f316d2002405c88310d722dc42c6804b0a0e12e4526808102ea01aa025cb0f00b205d4025405980720894037887c809716340ab804b00b100260188043001101ae3e4806b01060f3c1ca8c8f13dd00262c6801901e60d2c5e783f706c2293c2ee80a3070e17f42518b6906ba01d40ba816f02a601e428384b9149a02043e4806b0012020e6ba85091ba500261e7839500120f52040cd7f1a3637b464a8283072a26f203cc26b161e14f401c84bd00970a9c025402f80560d7400c8017006216dc0198aa50d7500ae04880f3002e115c021802f0c2200c45c580750d9a2e541a884b9006201d435d86f70b1a0064021802f161e293401586c5070a01ce0398531165d01ce6bf8dc7192a378c0d98397137900ae03a86bb0dee29342c68215005601cc0e38d7e8057078401540758032005c552406b8a62297a030c5310245015e1dc8ba7083a19fc34f401f87720e6c00f404f81b6036401d82d2803f020c3408060801b001c25c400997c6269a001c5df0af61d54326806b071e15ec0fe80030452002410784f5042208ac11686ab076a0dd471d83cb06ce0bb47578241165a08d40f682cf078e00a4006801e8013178c2ef85d70bc20c8403a40038bbe271c035857b000608743be813118ba0412001c64d0bbe175c035857b09ea000c10d86ab076a089c71d8367059e0a141118b2d040e08940ff8525036a142c1588eba800713d4035838f03fa002474083671c2e000c1208b2d040e0a1c1578233045e0ba41e0874b03fe1bbc2aa8190801301ac776800916ba0b8a004c57b00d63bb42c085b3001208bc0218b2d040e08d40da828905621a2a004c5810c9a13d42bd83ab1c760dd40358eed033e149c2ef89c70bae17841c78525016e015c027813f06d200242a6842f10fe29343118175026e220422180c10979015e2c085d70bbe14947578e8700ae18dc596823505120bb40ff80790b321b4c2858a1680f32b5c144406b80d6127c040832d010a068427a863f02de08fc5a981f500f20584046801905f6022a046c085010213d445c408b874a0372042c49f00d60e9c2bd85f70c621a82040c06b0af6268c040823f16a502060b78091041e08a43844077800e0a7c4eb40758bee0ec432585ea80e33bac13c406f86860ce2034c6df17e5019e0338b0b0606232a033cb0b123d019617a8bc110ad018e2b58bee80b7067c06240558342066400e4053839e079461a4051853e26fa022c65118dd010619f8168804718a455840218ace081200dc2c90245004e29684cb0a21003e09d868680130da459d40078012001c00780130d46094c30a86cb0c923984209827b05663bac017828f03fe081c70a8b5d05ca0cf414283c7066a3ac434440138012003c00386a31636066c00d8250801f001c30a800904a61a8c7308aa1019e08f411482b304462c8c328817702b6086a003c009000e398400780bb0d46184c00985411c2a0cfc281401380123984007814d1cc602940038f0700b605d4582859504c2065454480131c6a1002009c6fb0e1e076c572400f80123984003825300dd001e0228013000e00240078e630d46094c73080bf01f6183c2fe85d7014a00ec2bf85fb00b619843d282b30d320b540288021048a15dc0af8e888043008401186bd02e60b340204051893e0f62022c009001e398c35182531cc202fc07d8013000e183c2fe85d90bae176c052803b0afe008c30f87610ce601443ca80450336014c405817300aa05f4083844517dd015630f87610ce61d6c37e80ab18420aac4044053817e1a9c30f87610ce61d6c37e80a5093e1cac2bc848508da013c0d283cb069e0bfc1ba886f173e243438684890e9a11145f78ac880a3004c004800f1cc6094c73080bf01f617f4003857f0c1e008c30f875b0dfa029402d802102e60c54386404187e21b5415587a88057073c6ae40138012003c73182531cc202fc07d860f00b6004c1dd8b048027003c0048e630afe1a8c1298e61017e03ec30780230076016c00987a51609008e0b98140802700240078e630afe3984351803b04a602fc07d860f0026066c01187dd0ca2163452682b31dd605cc2368d79039a315a011c6a30026398c1298e61017e03ec30780230ca213cc1598eeb0b1a29344178c5a8047398c351807104a6) (ReplayFast.packedGroup 6 0x182039c00713ba01cc570829f00a2203a039c00705422772038c213177900fe09e813b002200fa032c0650da205c2031cb85161d0186532834c80af001423587c280a311ac0024043853e01e201fc71f081e0aea011c8cb00c2022a010c03f00620db2009c0cb1589002e0218070800b197470e854f00ae197470e87351cbe01cc010844f0a9a0634031800502e605d40b3807d0ee21cb42c4800b13ae218c3eb8b451399002e0c680a8800b0084227818d0cba38742a68e5f00e6015c0028ae513c21dc439284fb0f7a2bb2002c65d1c3a00842a68e5f00161cd40028ab100fa0534544802301450016010844f031a197472885dd04ea2ffc72f84d300e6015c0058e1d0a4e17f42ed873509961dc4392872d0e4e13ec2c485d30e8e01440d9829f0f7a143c0098585000a01dc5b08a970d0a2afa03bc7eb147a05343428a34800b0f3c2458081046e08ec77585b5184612fc050841502d60012028c5d30b12275c34289cd029a061c3eb8051087e308a031c65d1c3a1534039805717fe397c03b89e511ae00b4031407780ee008432e8e510bba09d42278e1d0a9a06345ff8e5f09a601cc02b85fd0e6a029c77585b5011a05340558ab115ca2a2421b88368157134c3b8872509f620dc3de81b30026028420c8abe811b01f43b8872509f60232053c0210cba113c70e854d031a397c0398057014e02a603e87710e4a13ec3de829f1049029e72f865d0042113c72885dd04ea01dc053826b17fe1cd470e854d0966191c01d8bbd031a134c29382db056e2824335802308e62632053c02100ee0534430817680ef008432e8e510bba113c70e854d031a397c03980570bb605cc0ba8841030e01f43b8872f0c4e01dc1718237014e0a7c3d8879908a61faa053c8d710c6114c4df407780e6015c010844f031a397c5ff865d1c3a15340ba807d0ee21cbc313872509f639442ed81730bba21040c380910e6a1c2c2fe82db011a235c4318077137d023626981b3053e20dc00988090832028203ec9e5053e206a010c02100fa397c4a1407d80ae008432e80731c3a15344cc85271ca217f403e8583134901f62b3846f098e1ccc3a487270b42074c3b840739cbe01cc4f8829f105101ce03980570016197470e8527014e113c0a6808d0a9a0634265807d13922a6c45184e6814f00844d4408d8cba38742a68b0280fb05d457840738cba1cd45614021853200847258e5f13e1008614c865d1c3a153472f89e500ae132c01083010cba387429384e50e6a397c4eb826500160d8c1ad82b300e6278403c80a680e71c9c3a3872d0b12163c34289cd063e26fc0398391010100862f980570016197472885db0e6a397c14c89d7011a2794265819316521cb42c480a900fa278434289cd06f212742088863058e0082054c1730ebe1c0c4e68bd5014f05d43eb407d88fe0de4135405780ae2ffc72f829913d501de11c845280af2ffc4cf865d1ca2177413a805717fe397c4f58a91019a0a7c40f40578cba2ffc39a8ab900ae19745ff8e1d0a4e002c2a6844f031a01dc57c8ae902e622c4248807d0e5a16243828175103d01f65ce8b0880ef10dc34286fd0e3a03f202bcbff133d002e32e8e510bba2ffc0528275001601dc4cf400b80ae01f432e8e510bba029413a80a71cbe197472885db014a0acc22e8735095e0dec03e85dd04ea387414c829f00161f0c2a6836301aa2f2c07240a7853225d202bc05700ef0a6403e405780fa197472885dd014a09d402b885902de01da02bc65d1c3a153432e8e510bba029413a80a907f2050c0e880a7015a01f413581b30e6a25fc4c9843707ce17c42fe8bff1c3a397c4cc84cb015e0d8c1b3835701560acc5d58d631ae235a4669805704fa2dea057c0d5002e2f2c0de8d3103b230f2055c1431c4d02a632e8e510bba029413a83f902e605d40e8407d8cba38742a7865d1ca2177405282751cbe250c2f9873513ae176c4f8807d10c602c416389cd08ba1a4476989e1137e01cc20880a90ad2395a03ec65d1ca2177405282751cbe250c2ed807d02de02bc4e640a9894a2772051c4370912396a050c0a1038e073460f40a1983a077c668409b89960f9c21880fe812b025476f8151009d02661f3877101fe1cb4123858912cd023e0478c47039a3542047c1c709f1018e2948bcd169e018a046c54d0819022e08d89a6810b120c20f40838ad207ea040c5690b4900a60d187a4803f00a400f405380a6314c0e68d60800719240014077853e1f0a034c31716850166255870f15c22b1453083bf1629015602a8817053e007602a800713c2020400e8059000e01ac4f28b4d169610340e48e5513d6177422f818d00ee09d44e680a50d0a1c0427f8771179a27c437b88d6803b001c0418068801300740cd80090d4e148470a40838102125402c8b4d169603a45c581c90bba17640d1819b04ea02946188083066e1ca405f8301000e26fc03b88d7139a218c1f38402810702940038163137e01dc4f888d713d627342988685112e07ea040c05900f3001c152894280e726fc1e789f080b3001c3eb405580b2015432d882a80d7001c034c9f300b3001c3e34055800e1f1c32d829f0097001c4f94033978a1c22017c549169617644d7402d93e227ac2c189ec80573bac186401d803a233c43b8573064e00ac19780f70dbd00ae00e887709b2))) (q (q (ReplayFast.packedGroup 6 0xc00081271dd6007c4d54011803a0034150829f003220ac00180010022049c7758029003f09d41ab8416803b0034150829f003220ac0ba801c8023000c00680a105060a04008401d80060034150801e80333954045800100ae001421a865d001a0a7c78380510a9a117c232802d04d600263ef800d049a18d400d800d053e20a4006829f10da202440f881b0ff6182404d40038006002472a8c170009005e50d839d032e2a92008cc3503be353a004c0a30006000400480110036154400682a1053e20ac08c8007001a0a8414f882b020217540ba82791c2a115c19e807680230034150829f1056046400080a300220034150829f105605d413585410a4e1c8c13c818d160a28940b788bb058605ea008c00d05420a7c0a6882a8013028c00682a1053e20ac2ee811904e9000e04e800d053e022c049800304ee0202001c093013e027400c8011002e0004006829f01161abc00482750f8606ac079801d09de17ac0018932803b001c00e85410c2d007631080048013024c2d54001801a0a840038001039e071c0e081b304fe0074013800900de014c6c680311a4a02440288227161e357c01582750069009e5a482251a8100760068001050607040e782a1053e022c003801d0a0a333c69282790f86048400289aa803b0034000827f0366073c1508007014606740cb800900de014c692801d012209d45878041154900260038009044a01ec3844009801a00040e78283038e0b6c6774001801a0a7c04580070012012400081e5167a1c245d8802f00de04d41108ca1006607f410b82150d42323403f80271a3e055401f40338012079400d80490e1208846a5800d005e01bc150829f0116089c41780330f86047c20687f7149a357c15b40338012079402487090036089c417800d005e01bc0038135054200cc13a40358d760402019c2270bba357c5a58a4c805f002402483d28013028c0048c41001a0a8414f801d1056013400d8eeb1d1e09d403785dd0bce08cc28e8a4d1afd00ae22b8a3f0682324433e4009801200ac014802b001a0a8400d8b17001a0a8414f802b105601342988b0f0a5e017a015c08d003b072402880908013003400383d300a60a0460e80091696183404680510e15002600682a1053e20ac1e980530e12006c014807d003a115c015800915e900ae1a082270a3d00760068281183a001c080401b803600742a182030a9e1b0400384d3039202441e9401b8cc20acc00d86c0803f12bc019401b805e195400682a1003a3b344e5800700360a7c415807d029a05bc165803502e2007c0718101044a08ac119802b023201ec5da82490dca09d41ee8b0f048e354c0d98607070e0a2c08686c9152a2bdc459401f85b6007400682a1053e20ac00f8185005e011c00d816f006a1a945de8655029a1a6c1cc8eeb176a0f741d0835b14c2043401c808e808f195463582db0466102434d401f803a0034150829f105605bc01a802f02ea053400a801f00da12841ee83ac806b0914119822b008d007e766801d00360034150829f105605bc15a802f02ea05342c782f705e201cc25884a1179e0f741d488391672007c5878545071605a4373401f836635ac6b28d1d1ae62894097801e805f090c017403390722822017c01d001a0a8476689cb000e0a7c415801b0cc205bc0a6807d05c60ad4119822b045e00bc015818d008e1b946a18ec1009616c42d985270a8a15d40198b8d161e0cc4009810101a22984073803504fa060a025c01d0cc20034150829f105605bc171822f005608cc11580471d8200bc2fd81750962012c01985a71072147c031404b8cae16bc1b38200808f15dc5ed83dd083500ae01582788067115c0ba84b1191601e2017c01d0cc20b8c00682a1053e20ac117822b0466006c0a6802f04920cf458781b300660d5c1a78349011e07fc2d983d9171a04345308039860e2c12017c66105c608bc119802f0a8a00ce3f885b0805f006c00e800d05420a7c4158175000e198417184b3045e2c3c1a286170366005417c88391ab22ebc0e9837f0d1e34ca016c0a705c5007600e800d01160a842a789aa803b00742a18029801a0a8404589aa803b003414f808b0f86006c150868d132e2c3c33086f70a5a06cc0d38067056634d200dc573001a0a8414f808b0cc2006c41587c3005e152403087570776015401480910bba09d401980a5017e08dc3cc80050eae1764394830108be1f8421a818d0f621fec3f584050266114a00dc00d0542022c02889ab0a9615cc03e80290f6d003600680990096006c01680c50346152c0148075003900b604c804b000e0f844f2401b800e006c035816f10c5006e035809900960034003814d01520224062805b031a00e400d8163137e27c446b89e10106017411c82c9008d006e01c826b0bda380420889f111ae00b400d40898132001c025814301122792054c17500d701ac04cc0070132014400e854f13e102662c780071e0e00b4003800508ca014472a8f0708be00742a6800d13d6275c30289e50ace27343eb826b0a4e131c3a485a103a6104404c40a784421b42051c08b0087010c040c0810f8500360458007011a00344a0408d8116015e021805681170a9c0458299054a001c02887d681170a64025408180a200344d5407d802201d203cc2750bba17a40ba8077896210a2030c6590a92) (ReplayFast.packedGroup 5 0x2e1c1e584a30e7a395c11c89188023149c173826b139610d41b28457008a20e4411844909a1003e051800d05420a7c003800109a63c1c415800904f20634002814d02ea09ac1148003045e20540b7800b002a01a419f86a50a5e106c10d831300e62c543fc8b0506ea0e8c5ce836d0e4a2a7422b870f07d220e423c4009800a17742f4800d05420a7c05180070002134c783882b02ea000c0db800b04e220c40928135067e10bc25988390215001605180070002134c0db800d05420a7c783882b0452000c1178815029a05bc368801b04ea02944188069114a004a001c2230003022c021800305b600740068007001e0064385800105420a7c415800506d203bc22f86210a9a00442fd830d033a00243918255012a0af403884df0e8605740274009801a0a8414f80191056001422f846504d610d4000854d001e0044004401d801a0a8414f80191056001422f846504d600042a68369086a003c008801d061a00243918255007602545de82bc803b0b6c0014019801e001c00880030002006c00682a100a201f42a88b0f02020eec0d9817515e600742518b17003e0d4c16d8018803f0034150801b00a20004007814d00222c3c2a883bb000605d45798b17126208e454e8ac5086e06cc16d8d56803b00341508001001e00440288b0f003a06cc25b801f06d2008c25980e4804700340038003001e01f408080010022006c028855105422c3c0d9816f003a12dc00f836901de0d941af814d09c217ec14f84f31c2a0b942578c3f1aca35cc0ef80871ab2009416e838f0941007e2578d76803b0534028817504ae2bca007c00d05420a7c72a882b00fa007412a8159001d00760008003001a0a8472a8011161e06cc00d8551077608cc1158a4d0fea3532009c073153a22ec0428a2480230034150829f1e0e20ac0ba800d05423c1c003801b002200042a0829f1056007c0b78b15029a034400988a513960b9c2938b05099a0074052827504f2091c0c68ec2803b006c00682a10039007e0018233001a0a8414f8f071056115c1a08ad902ea12c4604401d914a2a745798ac5117628941f3843706f90066562893104721da2008c2d700070034150829f003220ac0b78011003a0034150829f003220ac0018b630036022c0ba801f01de009c2f485dd08ae22643128129082e089c587823f0442025c19e81b300ca335459b8a4d030a2edc0114027803600341508019053e20ac0ba8011003a00042938899004e0ccc1a08b0f047e088411381b30c0e019415b89cb149a313c5db889b0a25009e00682a1053e0064415801d08ae05d400184b10855007e045800d0542006414f882b003a)) (q (ReplayFast.packedGroup 2 0x5bc03e814d139609ac0048279001e2a9400b8e15007a00dc41d817105ce00141a0883907660162002c00d0542028c003800109a63c1c14f882b001209e403e800f1c2a006c00b883b000608bc17182290da2272c0a682e702ea09ac0b78171162e06dc5528037007a00142f4800b02d2149c00880d50042) (ReplayFast.packedGroup 1 0x7001a0a7c150801b000208a4051800309a63c1c11781b710561b44089881502ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24606 : (runProg 6 (evenMask 217) (s24606,get4 s24606 0) p24606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h87 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4871,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z5557,Z1079,Z1079⟩,⟨Z2159,Z6668,Z2159,Z2159⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R Z5013 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),Z5772,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2351 62),Z6914,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3380⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5275,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨Z2612,Z7273,Z2612,Z2612⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R Z5390 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨Z2825,Z7671,Z2825,Z2825⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4898 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5584,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,Z3105⟩,⟨⟨(R u65 Z430 65),(R Z5038 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5794 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R Z2396 u109 109),Z7105,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3443⟩,⟨⟨Z581,(R (R Z5302 u63 63) u127 127),Z581,Z581⟩,⟨(R u100 Z1750 100),Z5964,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2663,Z7337,Z2663,Z2663⟩,Z3762⟩,⟨⟨Z909,(R Z5412 u117 117),Z909,Z909⟩,⟨Z1952,Z6414,Z1952,Z1952⟩,⟨(R Z2900 u64 64),Z7728,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4773⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1212 87),(R (R Z5728 u109 109) u117 117),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2252,Z6816,Z2252,Z2252⟩,(R u62 Z3191 62)⟩,⟨⟨Z473,Z5198,Z473,Z473⟩,⟨(R u62 Z1509 62),Z5814,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7177,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5325,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1799 100),Z6048,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2695 100),Z7537,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3823⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5464,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1992 7),Z6468,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7809,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4797⟩⟩,⟨⟨⟨Z269,Z4959,Z269,Z269⟩,⟨(R u121 Z1279 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2283 100),Z6888,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z492,Z5232,Z492,Z492⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2560,Z7237,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R Z703 u94 94),Z5371,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1859 100),Z6172,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2777 62),Z7603,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R (R Z5493 u63 63) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u100 Z2073 100),Z6580,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2959 121),Z7841,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4875 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,(R Z5564 u109 109),Z1098,Z1098⟩,⟨Z2183,Z6688,Z2183,Z2183⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),Z5018,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,(R (R Z5778 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u62 Z2360 62),Z6957,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3386⟩,⟨⟨Z550,(R (R Z5284 u63 63) u127 127),Z550,Z550⟩,⟨Z1730,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1730,Z1730⟩,⟨Z2623,Z7281,Z2623,Z2623⟩,Z3718⟩,⟨⟨(R u65 Z856 65),Z5397,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6272,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R Z2850 u23 23) u63 63),Z7686,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4902 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5709 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2236,Z6802,Z2236,Z2236⟩,(R Z3120 u92 92)⟩,⟨⟨Z450,Z5045,Z450,Z450⟩,⟨(R u28 Z1410 28),Z5799,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2426 u63 63),Z7127,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3456⟩,⟨⟨(R Z596 u92 92),(R Z5308 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1755,Z5988,Z1755,Z1755⟩,⟨Z2667,Z7387,Z2667,Z2667⟩,Z3778⟩,⟨⟨(R Z913 u84 84),(R (R Z5416 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,Z6432,Z1959,Z1959⟩,⟨Z2921,Z7771,Z2921,Z2921⟩,Z4778⟩⟩,⟨⟨⟨Z141,Z4943,Z141,Z141⟩,⟨(R u57 Z1239 57),Z5735,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z6833,Z2261,Z2261⟩,(R u126 Z3195 126)⟩,⟨⟨Z480,(R Z5204 u117 117),Z480,Z480⟩,⟨(R u62 Z1520 62),(R Z5820 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2507,Z7185,Z2507,Z2507⟩,Z3574⟩,⟨⟨(R Z675 u16 16),Z5335,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1847 100),Z6068,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2703,Z7567,Z2703,Z2703⟩,Z3828⟩,⟨⟨(R u20 Z976 20),Z5470,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1997 7),Z6484,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7821,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4803⟩⟩,⟨⟨⟨Z292,Z4973,Z292,Z292⟩,⟨(R u28 Z1291 28),Z5758,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2287,Z6894,Z2287,Z2287⟩,Z3319⟩,⟨⟨Z515,Z5261,Z515,Z515⟩,⟨(R u1 Z1666 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,Z7243,Z2584,Z2584⟩,Z3651⟩,⟨⟨(R u7 Z722 7),Z5375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1864 100),Z6192,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2786 62),Z7614,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3873⟩,⟨⟨Z1023,Z5500,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6596,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7845,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5575,Z1108,Z1108⟩,⟨Z2188,Z6705,Z2188,Z2188⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5028 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),(R (R Z5782 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2367 62),Z7031,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3415⟩,⟨⟨(R u28 Z560 28),(R Z5290 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1736 u36 36),(R Z5869 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2637,Z7286,Z2637,Z2637⟩,Z3735⟩,⟨⟨(R u20 Z877 20),Z5401,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,Z6292,Z1925,Z1925⟩,⟨Z2881,Z7714,Z2881,Z2881⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5714,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2240,Z6806,Z2240,Z2240⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z459,(R (R Z5050 u63 63) u127 127),Z459,Z459⟩,⟨Z1461,(R (R Z5806 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z7158,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3512⟩,⟨⟨Z615,(R (R Z5312 u63 63) u127 127),Z615,Z615⟩,⟨Z1763,Z6008,Z1763,Z1763⟩,⟨(R u20 Z2673 20),Z7497,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3784⟩,⟨⟨Z917,(R Z5427 u117 117),Z917,Z917⟩,⟨Z1974,Z6442,Z1974,Z1974⟩,⟨Z2927,Z7785,Z2927,Z2927⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1251 57),Z5740,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2272,Z6838,Z2272,Z2272⟩,(R u126 Z3201 126)⟩,⟨⟨Z484,Z5211,Z484,Z484⟩,⟨(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z1578 u23 23) u32 32) u63 63)⟩,⟨(R u57 Z2521 57),Z7216,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3611⟩,⟨⟨(R u80 Z679 80),(R (R Z5339 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1851 100),Z6100,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2714 u84 84),Z7580,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3835⟩,⟨⟨(R u20 Z980 20),Z5476,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2050,Z6508,Z2050,Z2050⟩,⟨(R u121 Z2949 121),Z7825,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4807⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4977,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1322,(R Z5762 u109 109),Z1322,Z1322⟩,⟨Z2299,Z6898,Z2299,Z2299⟩,Z3328⟩,⟨⟨Z522,Z5266,Z522,Z522⟩,⟨(R u65 Z1692 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z7260,Z2596,Z2596⟩,Z3677⟩,⟨⟨(R u80 Z797 80),Z5379,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1868 100),Z6212,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2792 62),Z7623,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3877⟩,⟨⟨(R Z1049 u23 23),(R (R Z5507 u63 63) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2117 121),Z6628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7850,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),Z5579,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z6731,Z2198,Z2198⟩,Z3071⟩,⟨⟨(R u65 Z422 65),(R Z5034 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5786,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u126 Z2390 126),Z7048,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R u80 Z573 80),(R (R Z5297 u63 63) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1743,Z5890,Z1743,Z1743⟩,⟨Z2646,Z7291,Z2646,Z2646⟩,Z3754⟩,⟨⟨Z897,(R (R Z5407 u63 63) u127 127),Z897,Z897⟩,⟨Z1936,Z6395,Z1936,Z1936⟩,⟨Z2888,Z7721,Z2888,Z2888⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4933 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1195 20),(R Z5721 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2245,Z6812,Z2245,Z2245⟩,(R u62 Z3181 62)⟩,⟨⟨Z467,(R (R Z5055 u63 63) u127 127),Z467,Z467⟩,⟨(R Z1496 u94 94),(R (R Z5810 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,Z7167,Z2459,Z2459⟩,Z3528⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5321,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1790 u36 36),Z6024,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u20 Z2681 20),Z7518,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3801⟩,⟨⟨Z958,(R Z5460 u117 117),Z958,Z958⟩,⟨(R u7 Z1984 7),Z6448,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z7792,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4792⟩⟩,⟨⟨⟨Z247,(R (R Z4951 u63 63) u127 127),Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z5747 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2278,Z6882,Z2278,Z2278⟩,(R u126 Z3301 126)⟩,⟨⟨Z488,Z5225,Z488,Z488⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z5833 u109 109) u117 117),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u121 Z2542 121),Z7227,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z685,Z5366,Z685,Z685⟩,⟨(R u100 Z1855 100),Z6124,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2741,Z7585,Z2741,Z2741⟩,Z3858⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R (R Z5484 u109 109) u117 117),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z2055 u36 36),Z6524,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z7831,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4815⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5009,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5768,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2316,Z6905,Z2316,Z2316⟩,Z3352⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5270,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z7264,Z2607,Z2607⟩,Z3696⟩,⟨⟨(R u1 Z823 1),Z5385,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z7629,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R u87 Z1060 87),Z5544,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2136,Z6652,Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126),Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4872 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,(R (R Z5558 u63 63) u127 127),Z1081,Z1081⟩,⟨Z2161,Z6672,Z2161,Z2161⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),Z5014,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R (R Z5773 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2354 62),Z6916,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3382⟩,⟨⟨Z546,(R (R Z5276 u63 63) u127 127),Z546,Z546⟩,⟨Z1717,(R (R Z5861 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2613,Z7274,Z2613,Z2613⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R (R Z5393 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6260,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2826,Z7676,Z2826,Z2826⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4899 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5585 u63 63) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2220,Z6760,Z2220,Z2220⟩,Z3114⟩,⟨⟨Z436,Z5039,Z436,Z436⟩,⟨(R u28 Z1404 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2401,Z7116,Z2401,Z2401⟩,Z3445⟩,⟨⟨(R u80 Z583 80),Z5304,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u100 Z1752 100),Z5968,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2664,Z7342,Z2664,Z2664⟩,Z3763⟩,⟨⟨Z910,(R Z5413 u117 117),Z910,Z910⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨(R Z2902 u64 64),Z7729,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5730 u109 109),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2254,Z6817,Z2254,Z2254⟩,(R u62 Z3192 62)⟩,⟨⟨Z476,Z5199,Z476,Z476⟩,⟨(R u62 Z1510 62),(R (R Z5815 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u80 Z2487 80),Z7179,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3564⟩,⟨⟨Z652,(R (R Z5326 u63 63) u127 127),Z652,Z652⟩,⟨Z1805,Z6052,Z1805,Z1805⟩,⟨Z2697,Z7561,Z2697,Z2697⟩,Z3824⟩,⟨⟨(R u20 Z973 20),(R Z5465 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1993 7),Z6472,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z7811,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z4965 u63 63) u127 127),Z270,Z270⟩,⟨(R u121 Z1280 121),Z5754,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2284,Z6890,Z2284,Z2284⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z493,Z5233,Z493,Z493⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5841,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2579,Z7239,Z2579,Z2579⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5372 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1860 100),Z6182,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2780 62),Z7608,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩,⟨⟨(R u20 Z989 20),Z5496,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6584,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2960 121),Z7842,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4851 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4879 u109 109) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1101,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1101,Z1101⟩,⟨Z2185,Z6695,Z2185,Z2185⟩,(R u121 Z3046 121)⟩,⟨⟨Z387,Z5019,Z387,Z387⟩,⟨Z1367,(R Z5779 u117 117),Z1367,Z1367⟩,⟨(R u62 Z2362 62),Z6968,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3388⟩,⟨⟨(R u28 Z554 28),(R Z5285 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1732,Z5866,Z1732,Z1732⟩,⟨Z2632,Z7283,Z2632,Z2632⟩,Z3719⟩,⟨⟨Z859,Z5398,Z859,Z859⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6276,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u87 Z2858 87),Z7702,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4736⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4903 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5710,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2237,Z6803,Z2237,Z2237⟩,(R Z3121 u92 92)⟩,⟨⟨Z452,(R (R Z5046 u63 63) u127 127),Z452,Z452⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5800,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R Z2427 u63 63),Z7140,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3458⟩,⟨⟨Z599,(R (R (R Z5309 u63 63) u117 117) u127 127),Z599,Z599⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,⟨Z2668,Z7392,Z2668,Z2668⟩,Z3780⟩,⟨⟨(R Z914 u84 84),(R (R Z5417 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1971,Z6435,Z1971,Z1971⟩,⟨Z2923,Z7777,Z2923,Z2923⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4944 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1242 57),Z5736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,Z6835,Z2269,Z2269⟩,(R u126 Z3197 126)⟩,⟨⟨Z481,Z5206,Z481,Z481⟩,⟨Z1553,(R Z5821 u109 109),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7187,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨(R Z676 u16 16),(R Z5336 u117 117),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u100 Z1848 100),Z6076,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2704 100),Z7576,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3829⟩,⟨⟨(R u20 Z977 20),Z5471,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2030,Z6492,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7822,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4804⟩⟩,⟨⟨⟨Z293,Z4974,Z293,Z293⟩,⟨(R u28 Z1300 28),Z5759,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2288 100),Z6895,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3322⟩,⟨⟨Z517,Z5262,Z517,Z517⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z7244,Z2585,Z2585⟩,Z3661⟩,⟨⟨(R u7 Z723 7),Z5376,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1865 100),Z6198,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2787 62),Z7615,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3874⟩,⟨⟨Z1032,(R (R Z5502 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u57 Z2093 57),Z6600,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2964 121),Z7847,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4885 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R Z5576 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z415 65),(R Z5029 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),(R Z5783 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2368 62),Z7035,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3417⟩,⟨⟨Z561,(R (R (R Z5291 u63 63) u109 109) u127 127),Z561,Z561⟩,⟨(R u100 Z1739 100),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2638,Z7287,Z2638,Z2638⟩,Z3737⟩,⟨⟨(R u20 Z879 20),(R (R Z5402 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1926,Z6352,Z1926,Z1926⟩,⟨Z2882,Z7715,Z2882,Z2882⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4930,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5715,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z460,(R Z5052 u117 117),Z460,Z460⟩,⟨Z1472,(R Z5807 u117 117),Z1472,Z1472⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7164,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3519⟩,⟨⟨Z620,Z5316,Z620,Z620⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u20 Z2675 20),Z7498,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3786⟩,⟨⟨(R u20 Z926 20),(R (R Z5430 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1975,Z6443,Z1975,Z1975⟩,⟨Z2928,Z7788,Z2928,Z2928⟩,Z4788⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z5741,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2273 100),Z6854,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3202 126)⟩,⟨⟨Z485,Z5219,Z485,Z485⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5828 u109 109) u117 117),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u57 Z2522 57),Z7223,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩,⟨⟨(R u80 Z680 80),Z5363,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1852 100),Z6104,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2723,Z7581,Z2723,Z2723⟩,Z3837⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z5478,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z2052 u36 36),Z6512,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),Z7826,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4810⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4978 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5764 u109 109) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2304,Z6899,Z2304,Z2304⟩,Z3335⟩,⟨⟨Z523,(R (R Z5267 u63 63) u127 127),Z523,Z523⟩,⟨(R u65 Z1694 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z7261,Z2599,Z2599⟩,Z3689⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5380,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1870 100),Z6216,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2809 126),Z7624,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3878⟩,⟨⟨(R u87 Z1050 87),(R (R Z5508 u63 63) u127 127),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u121 Z2119 121),Z6632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7851,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4893 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R (R Z5580 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2206,Z6744,Z2206,Z2206⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1397 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2391 126),Z7049,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨Z574,(R Z5299 u117 117),Z574,Z574⟩,⟨Z1744,Z5906,Z1744,Z1744⟩,⟨Z2660,Z7292,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z899,Z5409,Z899,Z899⟩,⟨Z1937,Z6400,Z1937,Z1937⟩,⟨Z2894,Z7723,Z2894,Z2894⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4934,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1201 20),Z5723,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2246,Z6813,Z2246,Z2246⟩,(R u62 Z3182 62)⟩,⟨⟨Z469,(R (R Z5056 u63 63) u127 127),Z469,Z469⟩,⟨(R Z1497 u94 94),(R Z5811 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2475 u64 64),Z7168,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3531⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5322,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1791,Z6028,Z1791,Z1791⟩,⟨(R u20 Z2684 20),Z7519,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3803⟩,⟨⟨(R u87 Z961 87),Z5461,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1986 7),Z6452,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),Z7793,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4793⟩⟩,⟨⟨⟨Z259,Z4952,Z259,Z259⟩,⟨(R u121 Z1274 121),(R Z5748 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2279 100),Z6883,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3302 126)⟩,⟨⟨Z489,Z5229,Z489,Z489⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 Z2547 121),Z7233,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u80 Z689 80),Z5367,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1856 100),Z6128,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2744,Z7586,Z2744,Z2744⟩,Z3859⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R Z5486 u109 109),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u100 Z2067 100),Z6528,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),Z7832,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4820⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5769,Z1341,Z1341⟩,⟨Z2318,Z6909,Z2318,Z2318⟩,Z3353⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5271,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5857 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z7266,Z2608,Z2608⟩,Z3707⟩,⟨⟨(R u65 Z840 65),(R Z5386 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6240,Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z7630,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5549,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4867 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5562 u109 109) u117 117),Z1082,Z1082⟩,⟨Z2162,Z6676,Z2162,Z2162⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z340 7),Z5015,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z5775 u117 117),Z1352,Z1352⟩,⟨(R u62 Z2356 62),Z6927,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3384⟩,⟨⟨Z548,Z5278,Z548,Z548⟩,⟨Z1720,(R (R Z5862 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2619,Z7277,Z2619,Z2619⟩,Z3715⟩,⟨⟨(R u65 Z851 65),(R Z5395 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6264,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2831,Z7683,Z2831,Z2831⟩,(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5586 u63 63) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,Z3118⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5796,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2402,Z7123,Z2402,Z2402⟩,Z3452⟩,⟨⟨(R u80 Z585 80),Z5305,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u100 Z1753 100),Z5980,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,Z7367,Z2665,Z2665⟩,Z3775⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1956,Z6424,Z1956,Z1956⟩,⟨(R Z2904 u64 64),Z7731,(R Z2904 u64 64),(R Z2904 u64 64)⟩,Z4775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1223 96),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2255,Z6818,Z2255,Z2255⟩,(R u62 Z3193 62)⟩,⟨⟨Z478,Z5201,Z478,Z478⟩,⟨(R u62 Z1518 62),(R (R Z5816 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u80 Z2489 80),Z7183,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3566⟩,⟨⟨Z657,Z5331,Z657,Z657⟩,⟨(R (R Z1817 u67 67) u103 103),Z6056,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u100 Z2698 100),Z7564,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3826⟩,⟨⟨(R u20 Z974 20),Z5466,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1995 7),Z6476,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7816,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4799⟩⟩,⟨⟨⟨Z271,Z4969,Z271,Z271⟩,⟨Z1288,Z5755,Z1288,Z1288⟩,⟨(R u100 Z2285 100),Z6892,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3317⟩,⟨⟨Z503,(R (R Z5234 u63 63) u127 127),Z503,Z503⟩,⟨Z1659,(R (R Z5842 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2581,Z7240,Z2581,Z2581⟩,Z3647⟩,⟨⟨(R u7 Z719 7),Z5373,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1861 100),Z6184,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 Z2781 62),Z7609,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R (R Z5498 u63 63) u127 127),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7843,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4881 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1102,Z5570,Z1102,Z1102⟩,⟨Z2186,Z6697,Z2186,Z2186⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5020 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),Z5780,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2364 62),Z6969,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3390⟩,⟨⟨Z555,(R (R Z5288 u109 109) u117 117),Z555,Z555⟩,⟨(R Z1734 u36 36),(R (R Z5867 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2634,Z7284,Z2634,Z2634⟩,Z3722⟩,⟨⟨Z864,(R Z5399 u117 117),Z864,Z864⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6280,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7703,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4921,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5711,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2238,Z6804,Z2238,Z2238⟩,(R Z3123 u92 92)⟩,⟨⟨Z453,Z5048,Z453,Z453⟩,⟨Z1450,(R (R Z5801 u63 63) u127 127),Z1450,Z1450⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z7143,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3503⟩,⟨⟨Z606,Z5310,Z606,Z606⟩,⟨Z1757,Z6000,Z1757,Z1757⟩,⟨(R u20 Z2670 20),Z7396,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3782⟩,⟨⟨Z915,(R Z5423 u109 109),Z915,Z915⟩,⟨Z1972,Z6436,Z1972,Z1972⟩,⟨Z2925,Z7780,Z2925,Z2925⟩,Z4781⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4945,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u57 Z1248 57),(R (R Z5737 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2270 100),Z6836,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3198 126)⟩,⟨⟨Z482,(R (R Z5207 u63 63) u127 127),Z482,Z482⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u57 Z2512 57),Z7212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3606⟩,⟨⟨Z677,Z5337,Z677,Z677⟩,⟨(R u100 Z1849 100),Z6084,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2706 100),Z7577,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3830⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R (R Z5472 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2038,Z6500,Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z7823,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4975 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1302 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2291,Z6896,Z2291,Z2291⟩,Z3323⟩,⟨⟨Z518,(R Z5264 u117 117),Z518,Z518⟩,⟨(R u1 Z1674 1),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2586,Z7245,Z2586,Z2586⟩,Z3663⟩,⟨⟨(R u7 Z725 7),Z5377,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1866 100),Z6200,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2789 62),Z7621,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3875⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2095 57),Z6604,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7848,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5577 u117 117),Z1114,Z1114⟩,⟨Z2194,Z6712,Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),(R Z5030 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u92 92),(R Z5784 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2386 126),Z7036,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨(R u28 Z562 28),Z5292,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1740 100),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2643,Z7288,Z2643,Z2643⟩,Z3738⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨Z1928,Z6356,Z1928,Z1928⟩,⟨Z2884,Z7716,Z2884,Z2884⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4931,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),(R (R Z5716 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2242,Z6809,Z2242,Z2242⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z461,(R (R (R Z5053 u63 63) u117 117) u127 127),Z461,Z461⟩,⟨Z1485,Z5808,Z1485,Z1485⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z7165,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3522⟩,⟨⟨Z625,Z5317,Z625,Z625⟩,⟨(R Z1787 u36 36),Z6016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z7499,Z2677,Z2677⟩,Z3787⟩,⟨⟨(R Z943 u23 23),Z5454,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1976,Z6444,Z1976,Z1976⟩,⟨Z2929,Z7789,Z2929,Z2929⟩,Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4949,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5743 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2276 100),Z6878,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z486,Z5220,Z486,Z486⟩,⟨(R u96 Z1580 96),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2535 121),Z7224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u80 Z682 80),Z5364,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1853 100),Z6108,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2735,Z7582,Z2735,Z2735⟩,Z3840⟩,⟨⟨(R u20 Z982 20),Z5479,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2053 u36 36),Z6516,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),Z7829,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4811⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5002,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5766 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2308,Z6900,Z2308,Z2308⟩,Z3337⟩,⟨⟨Z529,Z5268,Z529,Z529⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z7262,Z2602,Z2602⟩,Z3691⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z5381 u63 63) u127 127),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7626,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3879⟩,⟨⟨(R u87 Z1051 87),Z5540,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 Z2123 121),Z6636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7852,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4895,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1127 u94 94),(R Z5581 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z427 65),Z5036,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),(R (R Z5788 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2393 126),Z7050,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R u80 Z577 80),Z5300,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1746,Z5930,Z1746,Z1746⟩,⟨Z2661,Z7329,Z2661,Z2661⟩,Z3759⟩,⟨⟨Z907,Z5410,Z907,Z907⟩,⟨Z1949,Z6404,Z1949,Z1949⟩,⟨Z2897,Z7726,Z2897,Z2897⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5724 u63 63) u127 127),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2248,Z6814,Z2248,Z2248⟩,(R u62 Z3183 62)⟩,⟨⟨Z470,Z5194,Z470,Z470⟩,⟨(R Z1498 u94 94),(R Z5812 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7169,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3534⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5323 u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1793 100),Z6036,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2693,Z7520,Z2693,Z2693⟩,Z3805⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5462,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z6460,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z7795,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨Z267,Z4955,Z267,Z267⟩,⟨(R u121 Z1276 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6884,Z2280,Z2280⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z490,Z5230,Z490,Z490⟩,⟨(R u96 Z1641 96),(R Z5835 u109 109),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 Z2548 121),Z7234,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3639⟩,⟨⟨(R u80 Z691 80),(R Z5369 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1857 100),Z6148,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2772,Z7587,Z2772,Z2772⟩,Z3860⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z2068 100),Z6532,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2957 121),Z7835,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5011 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1344 28),(R Z5770 u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2320,Z6911,Z2320,Z2320⟩,Z3372⟩,⟨⟨(R Z543 u67 67),(R Z5273 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1704 65),(R Z5858 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z7267,Z2610,Z2610⟩,Z3708⟩,⟨⟨(R u65 Z843 65),Z5388,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6244,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z7631,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4313⟩,⟨⟨Z1076,(R (R Z5550 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2151,Z6660,Z2151,Z2151⟩,Z3018,Z4869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R Z5563 u109 109),Z1088,Z1088⟩,⟨Z2175,Z6680,Z2175,Z2175⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z341 7),Z5016,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨(R u62 Z2358 62),Z6956,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3385⟩,⟨⟨(R u28 Z549 28),Z5283,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1729,(R Z5864 u117 117),Z1729,Z1729⟩,⟨Z2620,Z7278,Z2620,Z2620⟩,Z3716⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6268,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2849 u23 23) u63 63),Z7684,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4901,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5708,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2233,Z6795,Z2233,Z2233⟩,(R Z3119 u92 92)⟩,⟨⟨Z447,(R (R Z5041 u63 63) u127 127),Z447,Z447⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5798 u117 117),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2425 u63 63),Z7126,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3454⟩,⟨⟨(R u80 Z590 80),(R Z5307 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u100 Z1754 100),Z5984,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2666,Z7379,Z2666,Z2666⟩,Z3776⟩,⟨⟨(R Z912 u84 84),Z5415,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨Z2916,Z7732,Z2916,Z2916⟩,Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨Z2258,Z6831,Z2258,Z2258⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z479,Z5203,Z479,Z479⟩,⟨(R u62 Z1519 62),(R Z5817 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2501,Z7184,Z2501,Z2501⟩,Z3570⟩,⟨⟨Z658,Z5333,Z658,Z658⟩,⟨(R u100 Z1846 100),Z6060,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2700 100),Z7566,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3827⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R Z5469 u117 117),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u7 Z1996 7),Z6480,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7817,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4802⟩⟩,⟨⟨⟨Z291,Z4972,Z291,Z291⟩,⟨(R u28 Z1289 28),(R Z5757 u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2286 100),Z6893,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3318⟩,⟨⟨Z514,Z5258,Z514,Z514⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z7241,Z2582,Z2582⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R Z5374 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1863 100),Z6188,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2783 62),Z7612,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3868⟩,⟨⟨(R u20 Z993 20),(R Z5499 u117 117),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u57 Z2086 57),Z6592,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7844,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4855 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5571 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2187,Z6700,Z2187,Z2187⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z392 1),Z5022,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),Z5781,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2365 62),Z6970,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3412⟩,⟨⟨(R u28 Z556 28),(R Z5289 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1735 u36 36),(R (R Z5868 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,Z7285,Z2635,Z2635⟩,Z3733⟩,⟨⟨(R u20 Z875 20),Z5400,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨Z2878,Z7709,Z2878,Z2878⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4922,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5713 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2239,Z6805,Z2239,Z2239⟩,Z3124⟩,⟨⟨Z456,Z5049,Z456,Z456⟩,⟨Z1459,Z5802,Z1459,Z1459⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7156,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3505⟩,⟨⟨Z609,(R (R Z5311 u63 63) u127 127),Z609,Z609⟩,⟨Z1758,Z6004,Z1758,Z1758⟩,⟨Z2671,Z7490,Z2671,Z2671⟩,Z3783⟩,⟨⟨(R Z916 u84 84),Z5426,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨Z2926,Z7781,Z2926,Z2926⟩,Z4782⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4946,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1250 57),(R Z5739 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2271,Z6837,Z2271,Z2271⟩,(R u126 Z3200 126)⟩,⟨⟨Z483,Z5208,Z483,Z483⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),(R Z5826 u109 109),(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨(R u57 Z2518 57),Z7213,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R Z678 u16 16),Z5338,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u100 Z1850 100),Z6092,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2709 100),Z7579,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3833⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z5474,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2044,Z6504,Z2044,Z2044⟩,⟨(R u57 Z2948 57),Z7824,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4806⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4976,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1313,(R Z5761 u109 109),Z1313,Z1313⟩,⟨Z2297,Z6897,Z2297,Z2297⟩,Z3326⟩,⟨⟨Z519,Z5265,Z519,Z519⟩,⟨(R u1 Z1675 1),Z5850,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,Z7246,Z2590,Z2590⟩,Z3668⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5378 u117 117),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u100 Z1867 100),Z6208,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2790 62),Z7622,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨(R Z1046 u23 23),Z5506,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2112 121),Z6608,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7849,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4860 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4888 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5578,Z1115,Z1115⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z5032 u109 109) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z7042,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨(R u28 Z566 28),Z5296,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1741 100),(R (R Z5872 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2645,Z7289,Z2645,Z2645⟩,Z3739⟩,⟨⟨Z895,Z5406,Z895,Z895⟩,⟨Z1931,Z6360,Z1931,Z1931⟩,⟨Z2885,Z7717,Z2885,Z2885⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5718,Z1182,Z1182⟩,⟨Z2243,Z6810,Z2243,Z2243⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z462,Z5054,Z462,Z462⟩,⟨(R Z1495 u94 94),Z5809,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z7166,Z2454,Z2454⟩,Z3524⟩,⟨⟨Z631,Z5318,Z631,Z631⟩,⟨(R Z1788 u36 36),Z6020,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u20 Z2679 20),Z7500,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3789⟩,⟨⟨(R u87 Z956 87),Z5457,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1981 7),Z6445,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2930,Z7790,Z2930,Z2930⟩,(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4950,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2277 100),Z6880,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z487,(R (R Z5221 u63 63) u127 127),Z487,Z487⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5832 u109 109) u117 117),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u121 Z2541 121),Z7225,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨Z683,(R Z5365 u109 109),Z683,Z683⟩,⟨(R u100 Z1854 100),Z6120,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2740,Z7584,Z2740,Z2740⟩,Z3854⟩,⟨⟨(R u20 Z983 20),(R (R Z5480 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2054,Z6520,Z2054,Z2054⟩,⟨(R u121 Z2954 121),Z7830,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5005,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1339 u94 94),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z6903,Z2310,Z2310⟩,Z3351⟩,⟨⟨Z535,(R Z5269 u109 109),Z535,Z535⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z7263,Z2605,Z2605⟩,Z3694⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),Z5383,(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1879,Z6224,Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z7627,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩,⟨⟨Z1054,Z5542,Z1054,Z1054⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2996 121) 126),Z4865⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4897 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1128 u94 94),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,Z6753,Z2210,Z2210⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5037,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5790 u109 109),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u126 Z2394 126),Z7052,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R u80 Z579 80),Z5301,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u100 Z1749 100),Z5956,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2662,Z7330,Z2662,Z2662⟩,Z3760⟩,⟨⟨Z908,(R (R Z5411 u63 63) u127 127),Z908,Z908⟩,⟨Z1951,Z6408,Z1951,Z1951⟩,⟨(R Z2899 u64 64),Z7727,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4936 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5725 u109 109),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2249,Z6815,Z2249,Z2249⟩,(R u62 Z3190 62)⟩,⟨⟨Z472,Z5197,Z472,Z472⟩,⟨(R u62 Z1507 62),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7171,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3545⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5324,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1794 100),Z6040,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2694,Z7521,Z2694,Z2694⟩,Z3806⟩,⟨⟨(R u20 Z971 20),(R (R Z5463 u63 63) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1990 7),Z6464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7796,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4796⟩⟩,⟨⟨⟨Z268,Z4956,Z268,Z268⟩,⟨(R u121 Z1277 121),Z5750,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2282 100),Z6887,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3304 126)⟩,⟨⟨Z491,(R Z5231 u117 117),Z491,Z491⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R Z2556 u117 117),Z7236,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3642⟩,⟨⟨(R u80 Z693 80),Z5370,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1858 100),Z6168,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2774 62),Z7602,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3861⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z5490 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2070,Z6576,Z2070,Z2070⟩,⟨(R u121 Z2958 121),Z7837,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5012,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),Z5771,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2348,Z6912,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5274,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1706,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨Z2611,Z7271,Z2611,Z2611⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R (R Z5389 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R Z2821 u117 117),Z7632,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4603⟩,⟨⟨Z1077,Z5552,Z1077,Z1077⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,(R u57 Z3020 57),Z4870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24606 ok24606)
